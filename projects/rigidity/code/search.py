from core import *
import sys,time
from scipy.optimize import least_squares
rng=np.random.default_rng(int(sys.argv[3]) if len(sys.argv)>3 else 0)
N=int(sys.argv[1]); budget=float(sys.argv[2]); K=8
gr=np.exp(1j*np.outer(2*np.pi*np.arange(256)/256,np.arange(1,N+1)))
def unpack(p):
    u=p[:N]+1j*p[N:2*N]; u=u/np.sqrt(np.sum(abs(u)**2))
    M=-(gr@u).real.min(); r=.05+.92/(1+np.exp(-p[2*N])); g=np.exp(np.log(.03)+(np.log(8)-np.log(.03))/(1+np.exp(-p[2*N+1])))
    return g,r*u/M,r
def res(p,Kr):
    g,A,r=unpack(p)
    if not np.all(np.isfinite(A)) or (1+(gr@A).real).min()<=0: return np.ones(2*Kr+1)*3
    try: e,m,d=eps(g,A,Kr)
    except Exception: return np.ones(2*Kr+1)*3
    if not np.all(np.isfinite(e)): return np.ones(2*Kr+1)*3
    e=e/np.sqrt(np.sum(abs(A)**2))
    return np.concatenate([e.real,e.imag,[1e-3*(np.sum(p[:2*N]**2)-1)]])
def run(Kr):
    p=np.concatenate([rng.normal(size=2*N)/np.sqrt(2*N),rng.normal(size=2)*1.5])
    s=least_squares(res,p,args=(Kr,),diff_step=1e-5,x_scale=1.0,max_nfev=40,bounds=(-6,6))
    return s
for name,Kr in (("square: first N coefficients",N),("full: K=8",K)):
    t0=time.time();L=[]
    while time.time()-t0<budget/2:
        s=run(Kr); L.append((np.sqrt(2*s.cost),s.x))
    L.sort(key=lambda q:q[0])
    print("N=%d %s starts=%d ratios:"%(N,name,len(L)),np.round([l[0] for l in L[:8]],5),"median %.3f"%np.median([l[0] for l in L]))
    for q in L[:2]:
        g,A,r=unpack(q[1]); e,m,d=eps(g,A,8,192,160.,.015)
        print("   g=%.4f frac=%.3f A="%(g,r),np.round(A,4)," |e_k|/|A|=",np.round(abs(e)/np.linalg.norm(A),5),"mindt %.2f"%m,flush=True)
