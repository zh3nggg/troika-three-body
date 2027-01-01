"""Is N_phi = -mean( phi(c)' V^2/2 ) of one sign for all nonconstant c?  phi = -c^{-1/2}, log c, c, -c^{-3/2}. Random laws, then descent on the normalised value."""
import numpy as np, sys
from multiprocessing import Pool
from scipy.optimize import minimize
K=5
def V2(a,lam,n=96,N=700,Z=400.):
    k=np.arange(1,K+1); lc=lambda t:a[0::2]@np.cos(np.multiply.outer(k,t))+a[1::2]@np.sin(np.multiply.outer(k,t))
    c=lambda t:lam*np.exp(lc(t)); X=np.linspace(np.arcsinh(Z),0,N+1); h=X[1]-X[0]; cb=lam
    t=2*np.pi*np.arange(n)/n; v=np.sqrt(2)*(Z*Z+cb)**-.25+0*t
    def F(x,t,v): z=np.sinh(x); d=np.cosh(x); return d/v,-d*z*(z*z+c(t))**-1.5/v
    for x in X[:-1]:
        A=F(x,t,v);B=F(x+h/2,t+h/2*A[0],v+h/2*A[1]);C=F(x+h/2,t+h/2*B[0],v+h/2*B[1]);D=F(x+h,t+h*C[0],v+h*C[1])
        t=t+h/6*(A[0]+2*B[0]+2*C[0]+D[0]);v=v+h/6*(A[1]+2*B[1]+2*C[1]+D[1])
    return t,v,lc
def parts(a,lam):
    t,v,lc=V2(a,lam); w=(np.roll(t,-1)-np.roll(t,1)); w[0]+=2*np.pi; w[-1]+=2*np.pi; w/=4*np.pi
    k=np.arange(1,K+1); d=-(k*a[0::2])@np.sin(np.multiply.outer(k,t))+(k*a[1::2])@np.cos(np.multiply.outer(k,t)); L=lc(t); W=v*v/2
    out=[]
    for s in(-.5,0.,1.,-1.5): g=d*np.exp(s*L); g=g-w@g; out.append(-(w@(g*(W-w@W)))/np.sqrt((w@g**2)*(w@(W-w@W)**2)+1e-300))
    return np.array(out),np.sqrt(w@(W-w@W)**2)/(w@W)
def run(a):
    seed,lam,A=a; r=np.random.default_rng(seed); x=r.normal(size=2*K)/np.repeat(np.arange(1,K+1),2); x*=A/abs(x).sum(); return np.r_[parts(x,lam)[0]]
def desc(a):
    seed,lam,i=a; r=np.random.default_rng(seed); x=r.normal(size=2*K)/np.repeat(np.arange(1,K+1),2); x*=2/abs(x).sum()
    f=lambda y:parts(y*min(1,3/abs(y).sum()),lam)[0][i]; m=minimize(f,x,method='Powell',options=dict(maxfev=250)); return lam,i,m.fun
if __name__=="__main__":
    with Pool(20) as P:
        for lam in(.1,1.,10.,100.):
            R=np.array(P.map(run,[(s,lam,3.) for s in range(120)],chunksize=4)); print("scale",lam,"min",np.round(R.min(0),5),"max",np.round(R.max(0),5),flush=True)
        D=P.map(desc,[(s,l,i) for s in range(2) for l in(.3,3.,30.) for i in range(4)],chunksize=1)
    for i in range(4): print("descent phi",i,["%g:%.2e"%(d[0],d[2]) for d in D if d[1]==i])
