from core import *
from scipy.optimize import least_squares
import time
A0=np.array([-0.0086+0.0051j,-0.0044+0.0105j,0.011-0.0003j,0.0092-0.0078j,0.0037-0.0083j,-0.0265-0.1024j]); N=6
def F(p,K,n=64,X=100.,h=.015):
    A=p[:N]+1j*p[N:2*N]; g=np.exp(p[2*N])
    e,m,d=eps(g,A,K,n,X,h); return e,d,A,g
t0=time.time()
for lg in (np.log(7.4),np.log(12.),np.log(20.)):
    def res(p):
        e,d,A,g=F(p,N); e=e/np.linalg.norm(A)
        return np.concatenate([e.real,e.imag,[10*(np.linalg.norm(A)-nrm)]])
    best=None
    for nrm in (.108,.15,.2,.3):
        p=np.concatenate([A0.real,A0.imag,[lg]]); p[:12]*=nrm/.108
        s=least_squares(res,p,bounds=(np.r_[-np.ones(12)*2,np.log(.03)],np.r_[np.ones(12)*2,np.log(30.)]),diff_step=1e-6,max_nfev=40)
        e,d,A,g=F(s.x,8,192,200.,.006)
        x=np.linspace(0,2*np.pi,400);mn=(1+(np.exp(1j*np.outer(x,np.arange(1,7)))@A).real).min()
        print("start g=%.1f |A|=%.2f -> g=%.2f |A|=%.3f minc/g=%.2f sq.ratio=%.4f"%(np.exp(lg),nrm,g,np.linalg.norm(A),mn,np.linalg.norm(e[:6])/np.linalg.norm(A)),"e/|A|",np.round(abs(e)/np.linalg.norm(A),3),"raw|d|",["%.1e"%q for q in abs(d)],flush=True)
    if time.time()-t0>80: break
