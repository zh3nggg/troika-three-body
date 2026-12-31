import numpy as np, numba as nb, time, sys
sys.path.insert(0,'.')
from nbody import A,B,rhs,init,Etot,kep
from meln import params
from meln2 import harm, lead
@nb.njit
def Eind(y,d,m0,m1):   # inner Kepler energy relative
    return 0.5*(y[4]**2+y[5]**2)-(m0+m1)/np.sqrt(y[0]**2+y[1]**2)
@nb.njit
def integ_avg(y0,m0,m1,m2,h,nwin,ntot,A,B,E0):
    """integrate ntot steps; Hann-window averages of E_in over first and last nwin steps"""
    y=y0.copy(); K=np.zeros((12,8)); yt=np.zeros(8); comp=np.zeros(8)
    s1=0.0;s2=0.0;W=0.0
    for n in range(ntot+1):
        if n<=nwin:
            w=np.sin(np.pi*n/nwin)**2; w=w*w; s1+=w*(Eind(y,0,m0,m1)-E0); W+=w
        if n>=ntot-nwin:
            w=np.sin(np.pi*(n-ntot+nwin)/nwin)**2; w=w*w; s2+=w*(Eind(y,0,m0,m1)-E0)
        if n==ntot: break
        for i in range(12):
            for k in range(8):
                s=0.0
                for j in range(i): s+=A[i,j]*K[j,k]
                yt[k]=y[k]+h*s
            rhs(yt,m0,m1,m2,K[i])
        for k in range(8):
            s=0.0
            for i in range(12): s+=B[i]*K[i,k]
            inc=h*s-comp[k]; t=y[k]+inc; comp[k]=(t-y[k])-inc; y[k]=t
    return s1/W,s2/W,y
@nb.njit(parallel=True)
def scan(rp,R0,a,e,g,m0,m1,m2,nph,h,nwin,ntot,A,B):
    d=np.zeros(nph); err=np.zeros(nph); rf=np.zeros(nph)
    for i in nb.prange(nph):
        y0=init(rp,R0,a,e,g,2*np.pi*i/nph,m0,m1,m2)
        s1,s2,y=integ_avg(y0,m0,m1,m2,h,nwin,ntot,A,B,-(m0+m1)/(2*a))
        d[i]=s2-s1; err[i]=Etot(y,m0,m1,m2)-Etot(y0,m0,m1,m2); rf[i]=np.hypot(y[2],y[3])
    return d,err,rf
if __name__=='__main__':
    nb.set_num_threads(8)
    masses=[float(x) for x in sys.argv[1].split(',')]; R0=float(sys.argv[2]); spp=int(sys.argv[3])
    rps=[float(x) for x in sys.argv[4].split(',')]; es=[float(x) for x in sys.argv[5].split(',')]
    m0,m1,m2=masses; p=params(m0,m1,m2); a=1.0; M=m0+m1+m2
    nph=16; P=2*np.pi/np.sqrt((m0+m1)/a**3); h=P/spp; nwin=8*spp
    mu1=p['mu1']; mu2=p['mu2']; L0=np.sqrt(mu1*m0*m1*a); Esc=mu2*m2**2*(m0+m1)**2
    t0=time.time(); g=0.7
    for rp in rps:
        D0=np.sqrt(R0/rp-1); T=2*np.sqrt(2*rp**3/M)*(D0+D0**3/3); ntot=int(T/h)
        G0=np.sqrt(2*mu2*m2*(m0+m1)*rp); w=p['nu']*G0**3/L0**3
        for e in es:
            d,err,rf=scan(rp,R0,a,e,g,m0,m1,m2,nph,h,nwin,ntot,A,B)
            c=np.fft.fft(mu1*d)/nph
            eta=np.sqrt(L0*(1-np.sqrt(1-e*e)))*np.exp(1j*g)
            v,_,_=harm(p,L0,G0,eta,1)
            pr=1j*v*np.exp(-w/3)*p['nu']/L0**3*Esc
            f=1/e if e else float('nan')
            print(f'rp={rp:4.1f} G0={G0:5.2f} w/3={w/3:6.2f} e={e:5.3f} mean={c[0].real:+.2e} amp1={2*abs(c[1]):.4e} amp1/e={2*abs(c[1])*f:.5e} meln={2*abs(pr):.4e} ratio={2*abs(c[1])/(2*abs(pr)) if abs(pr)>0 else float("nan"):.4f} dph={np.angle(c[1]/pr) if abs(pr)>0 else float("nan"):+.3f} amp2={2*abs(c[2]):.2e} Eerr={np.max(np.abs(err)):.0e} t={time.time()-t0:.0f}s',flush=True)
