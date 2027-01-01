"""Search for a nonconstant law with constant critical speed: least squares on (harmonics 1..K of V, weighted by 1+k^2 lam^1.5)/(V |a|), c = lam exp(sum). Zero residual = candidate. Many starts."""
import sys; from signq import *; from scipy.optimize import least_squares; import time
KK=np.arange(1,K+1)
def res(a,lam,**o):
    t,v,lc=V2(a,lam,**o); B=np.column_stack([np.ones(len(t))]+[f(k*t) for k in range(1,len(t)//4) for f in(np.cos,np.sin)]); co=np.linalg.lstsq(B,v,rcond=None)[0]
    return co[1:2*K+1]*np.repeat(1+KK**2*lam**1.5,2)/co[0]/np.linalg.norm(a)
def go(x):
    s,lam,A=x; r=np.random.default_rng(s); y=r.normal(size=2*K)/np.repeat(KK,2); y*=A/abs(y).sum(); f=lambda a:res(a,lam,n=64,N=350,Z=200.)
    m=least_squares(f,y,bounds=(-4,4),max_nfev=14,diff_step=1e-5); return lam,np.linalg.norm(f(y)),np.linalg.norm(m.fun),m.x
if __name__=="__main__":
    lams=[float(x) for x in sys.argv[1:]]; J=[(s,l,A) for l in lams for s in range(8) for A in(1.,4.)]
    with Pool(10) as P: R=P.map(go,J,chunksize=1)
    for l in lams:
        Q=sorted((r for r in R if r[0]==l),key=lambda r:r[2]); print(f"lam {l:g}: start residuals {min(r[1] for r in Q):.3f}..{max(r[1] for r in Q):.3f}; after descent min {Q[0][2]:.4f} median {Q[len(Q)//2][2]:.4f}; fine-grid {np.linalg.norm(res(Q[0][3],l)):.4f}; |a|={np.linalg.norm(Q[0][3]):.2f} a=",np.round(Q[0][3],2),flush=True)
