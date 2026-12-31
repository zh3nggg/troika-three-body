"""Rotation of the scattering map (equal masses): 3-body integration vs d/dI of the averaged Melnikov potential L^[0]; and L^[0] vs Prop. 4.2"""
import numpy as np, numba as nb, sys, time
sys.path.insert(0,'.')
from nbody import A,B,rhs,init
from meln import params
from meln2 import harm
nb.set_num_threads(8)
@nb.njit
def lap(x,y,vx,vy,GM):
    r=np.hypot(x,y); h=x*vy-y*vx
    return vy*h/GM-x/r, -vx*h/GM-y/r
@nb.njit
def run(y0,m0,m1,m2,h,nwin,ntot,A,B):
    y=y0.copy(); K=np.zeros((12,8)); yt=np.zeros(8); comp=np.zeros(8); out=np.zeros(8); W=0.0; M01=m0+m1; M=M01+m2
    for n in range(ntot+1):
        for (lo,off) in ((0,0),(ntot-nwin,4)):
            if n>=lo and n<=lo+nwin:
                w=np.sin(np.pi*(n-lo)/nwin)**2; w=w*w
                a1,a2=lap(y[0],y[1],y[4],y[5],M01); b1,b2=lap(y[2],y[3],y[6],y[7],M)
                out[off]+=w*a1; out[off+1]+=w*a2; out[off+2]+=w*b1; out[off+3]+=w*b2
                if off==0: W+=w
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
    return out/W
@nb.njit(parallel=True)
def scan(rp,R0,e,g,nph,m0,m1,m2,h,nwin,ntot,A,B):
    o=np.zeros((nph,8))
    for i in nb.prange(nph):
        o[i]=run(init(rp,R0,1.0,e,g,2*np.pi*i/nph,m0,m1,m2),m0,m1,m2,h,nwin,ntot,A,B)
    return o
p=params(1.,1.,1.); m0=m1=m2=1.0; L0=np.sqrt(p['mu1']); M=3.0
def Lav(I,Th): return harm(p,L0,Th+I,np.sqrt(I),0,nS=64,nx=4001)[0].real
print('L^[0] / [paper bracket nut*pi*L0^4*G0^-3*N2/8*(1+3I/L0-1.5 I^2/L0^2)]:')
for G in (5.,10.,40.):
    for I in (1e-8,0.02):
        v=harm(p,L0,G,np.sqrt(I),0,nS=64,nx=4001)[0].real
        print('  G0=%g I=%g ratio=%.6f'%(G,I,v/(p['nut']*np.pi*L0**4*G**-3*p['N2']/8*(1+3*I/L0-1.5*I*I/L0**2))))
spp=100; P=2*np.pi/np.sqrt(2); h=P/spp; nwin=8*spp; R0=600.
t0=time.time()
for rp in (6.,10.,16.,25.):
    D0=np.sqrt(R0/rp-1); T=2*np.sqrt(2*rp**3/M)*(D0+D0**3/3); ntot=int(T/h)
    G0=np.sqrt(2*p['mu2']*2*rp)
    base=None
    for e in (0.02,0.1,0.2,0.3,0.4):
        o=scan(rp,R0,e,0.7,8,m0,m1,m2,h,nwin,ntot,A,B)
        gi=np.angle((o[:,4]+1j*o[:,5])/(o[:,0]+1j*o[:,1])); go=np.angle((o[:,6]+1j*o[:,7])/(o[:,2]+1j*o[:,3]))
        rot=(gi-go).mean()
        de=(np.hypot(o[:,4],o[:,5])-np.hypot(o[:,0],o[:,1])).mean()
        I=L0*(1-np.sqrt(1-e*e)); Th=G0-I; d=1e-4
        pred=(Lav(I+d,Th)-Lav(I-d,Th))/(2*d)
        lead=4*p['nut']*np.pi*L0**4*G0**-3*(3*p['N2']/(8*L0)-2*3*p['N2']/(16*L0**2)*I)
        if base is None: base=(rot,pred,I)
        tw=(rot-base[0])/(I-base[2]) if e>0.05 else np.nan; twp=(pred-base[1])/(I-base[2]) if e>0.05 else np.nan
        twl=-2*4*p['nut']*np.pi*L0**4*G0**-3*3*p['N2']/(16*L0**2)
        print(f'rp={rp:5.1f} G0={G0:5.2f} e={e:4.2f} rotation(3body)={rot:.6e} dL0/dI={pred:.6e} ratio={rot/pred:.4f} | twist 3body={tw:.4e} quad={twp:.4e} leading 4*2*A2-term={twl:.4e} | <de>={de:.1e} t={time.time()-t0:.0f}s',flush=True)
