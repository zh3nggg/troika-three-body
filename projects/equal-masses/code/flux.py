"""Equal masses: compute the true scattering map S_1 (on heteroclinic orbits, i.e. at the up-crossing zero of the energy transfer)
 on a circle |eta|=const around the annulus; check (i) exactly 2 zeros for each arg eta0, (ii) winding of gamma_j, (iii) zero flux, (iv) odd symmetry."""
import numpy as np, numba as nb, sys, time
sys.path.insert(0,'.')
from nbody import A,B,rhs,init
from meln import params
nb.set_num_threads(8)
@nb.njit
def lap(x,y,vx,vy,GM):
    r=np.hypot(x,y); h=x*vy-y*vx
    return vy*h/GM-x/r, -vx*h/GM-y/r
@nb.njit
def run(y0,m0,m1,m2,h,nwin,ntot,A,B):
    y=y0.copy(); K=np.zeros((12,8)); yt=np.zeros(8); comp=np.zeros(8); out=np.zeros(10); W=0.0; M01=m0+m1; M=M01+m2
    for n in range(ntot+1):
        for (lo,off) in ((0,0),(ntot-nwin,5)):
            if n>=lo and n<=lo+nwin:
                w=np.sin(np.pi*(n-lo)/nwin)**2; w=w*w
                a1,a2=lap(y[0],y[1],y[4],y[5],M01); b1,b2=lap(y[2],y[3],y[6],y[7],M)
                E=0.5*(y[4]**2+y[5]**2)-M01/np.hypot(y[0],y[1])+M01/2
                out[off]+=w*a1; out[off+1]+=w*a2; out[off+2]+=w*b1; out[off+3]+=w*b2; out[off+4]+=w*E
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
def scan(rp,R0,e,gs,lams,m0,m1,m2,h,nwin,ntot,A,B):
    ng=len(gs); nl=len(lams); o=np.zeros((ng*nl,10))
    for k in nb.prange(ng*nl):
        o[k]=run(init(rp,R0,1.0,e,gs[k//nl],lams[k%nl],m0,m1,m2),m0,m1,m2,h,nwin,ntot,A,B)
    return o
p=params(1.,1.,1.); m0=m1=m2=1.0; L0=np.sqrt(p['mu1']); M=3.0
spp=100; P=2*np.pi/np.sqrt(2); h=P/spp; nwin=8*spp; R0=300.
nl=16; ng=24; lams=2*np.pi*np.arange(nl)/nl; gs=2*np.pi*np.arange(ng)/ng
t0=time.time()
def trig(c,x):  # c = fft/n
    n=len(c); k=np.fft.fftfreq(n,1/n); 
    return (c*np.exp(1j*k*x)).sum()
for rp,e in ((5.,0.05),(6.,0.05),(7.,0.05),(7.,0.2)):
    D0=np.sqrt(R0/rp-1); T=2*np.sqrt(2*rp**3/M)*(D0+D0**3/3); ntot=int(T/h)
    o=scan(rp,R0,e,gs,lams,m0,m1,m2,h,nwin,ntot,A,B).reshape(ng,nl,10)
    dE=o[:,:,9]-o[:,:,4]
    zi=(o[:,:,0]+1j*o[:,:,1])/(o[:,:,2]+1j*o[:,:,3]); zi/=1.0      # inner Laplace vector relative to outer pericentre direction (both unit |e_out|=1)
    zf=(o[:,:,5]+1j*o[:,:,6])/(o[:,:,7]+1j*o[:,:,8])
    rat=zf/zi
    xs=np.linspace(0,2*np.pi,2001)
    res=[];nz=[];gam=[]
    for i in range(ng):
        c=np.fft.fft(dE[i])/nl; f=np.array([trig(c,x).real for x in xs])
        s=np.where(np.sign(f[:-1])!=np.sign(f[1:]))[0]; nz.append(len(s))
        up=[j for j in s if f[j+1]>f[j]][0]; x0=xs[up]-f[up]*(xs[1]-xs[0])/(f[up+1]-f[up])
        gam.append(x0); cr=np.fft.fft(rat[i])/nl; res.append(trig(cr,x0))
    res=np.array(res); gam=np.unwrap(np.array(gam))
    z0=e*np.exp(1j*gs); z1=z0*res
    I=lambda z: L0*(1-np.sqrt(1-abs(z)**2))
    ph=np.unwrap(np.angle(z1)); 
    # area = closed integral I dphi (spectral)
    k=np.fft.fftfreq(ng,1/ng); dph=1+np.fft.ifft(1j*k*np.fft.fft(ph-gs)).real
    area=(I(z1)*dph).mean(); a0=I(e)
    half=ng//2
    print(f'rp={rp} e={e}: zeros per eta0-direction={set(nz)}  winding of gamma_1 (slope d gamma/d g)={np.polyfit(gs,gam,1)[0]:+.3f}  max|dI|/I={np.max(np.abs(I(z1)-a0))/a0:.2e}  flux (area change)/area={(area-a0)/a0:+.2e}  oddness |S(-z)+S(z)|/|z|={np.max(np.abs(z1[:half]+z1[half:]))/e:.1e}  rot={np.angle(res).mean():.5f}  t={time.time()-t0:.0f}s',flush=True)
