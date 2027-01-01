"""DF(c) as identity + compact: A = -(2/3)(1-D^2) DF(c) M, M = multiplication by c^{5/2+1/4}. Uses formula (1) of the note; one inward integration.
Reports the smallest singular value (over the largest) and the sign of det of the (2K+1)-harmonic section, for growing K."""
import numpy as np
from hearlib import ecc
T=2*np.pi*np.arange(8192)/8192
def A(c,K,n,N=3000,Z=200.,chk=False):
    X=np.linspace(np.arcsinh(Z),0,N+1); h=X[1]-X[0]; cb=c(T).mean(); k=np.arange(1,K+1)
    def rhs(x,y):
        z=np.sinh(x); d=np.cosh(x); t,v,e,w=y; C=c(t); q=(z*z+C)**-.5; return np.array([d/v,-d*z*q**3/v,d*w/v,d*(2*z*z-C)*q**5*e/v])
    def path(s,keep):
        y=np.array([s,np.sqrt(2)*(Z*Z+cb)**-.25+0*s,Z**-.5+0*s,-(1/3)*(3/2**.5)*Z**-2.+0*s]); out=[y]
        for x in X[:-1]:
            a=rhs(x,y);b=rhs(x+h/2,y+h/2*a);g=rhs(x+h/2,y+h/2*b);e=rhs(x+h,y+h*g); y=y+h/6*(a+2*b+2*g+e)
            if keep: out.append(y)
        return np.array(out) if keep else y
    want=2*np.pi*np.arange(n)/n; s=2*np.pi*np.arange(4*n)/(4*n); t0=path(s,False)[0]; sh=np.interp(want,np.r_[t0-2*np.pi,t0,t0+2*np.pi],np.r_[s-2*np.pi,s,s+2*np.pi],period=None) if t0.min()>-7 else np.interp(want,np.concatenate([t0+2*np.pi*j for j in range(-3,int(-t0.min()/6.28)+4)]),np.concatenate([s+2*np.pi*j for j in range(-3,int(-t0.min()/6.28)+4)]))
    Y=path(sh,True); off=(Y[-1,0]-want+np.pi)%(2*np.pi)-np.pi
    z=np.sinh(X)[:,None]; t,v,e=Y[:,0],Y[:,1],Y[:,2]; C=c(t); w=1.5*z*(z*z+C)**-2.5*e/e[-1]*np.cosh(X)[:,None]/v*C**2.75; q=np.ones(N+1); q[1:-1:2]=4; q[2:-1:2]=2; w*=(q*abs(h)/3)[:,None]
    G=np.empty((n,2*K+1)); G[:,0]=w.sum(0)
    for j in k: G[:,2*j-1]=(w*np.cos(j*t)).sum(0); G[:,2*j]=(w*np.sin(j*t)).sum(0)
    F=np.fft.rfft(G,axis=0)/n; R=np.empty((2*K+1,2*K+1)); R[0]=F[0].real
    for j in k: R[2*j-1]=2*F[j].real*(1+j*j); R[2*j]=-2*F[j].imag*(1+j*j)
    s=np.linalg.svd(R,compute_uv=False); g=np.linalg.slogdet(R)[0]; return s[-1]/s[0],g,abs(off).max()
if __name__=="__main__":
    print("c=1:",A(lambda t:1+0*t,10,64))
    for e in(.6,.9,.97):
        for l in(1.,10.):
            f=ecc(e); print(f"Kepler e={e} scale {l}:",["K=%d n=%d: %.1e %+d"%(K,n,*A(lambda t:l*f(t),K,n)[:2]) for K,n in((7,64),(20,160),(40,320))],flush=True)
