# Parameter-free test: at a zero of b1, mean(dE_out) = (2/n){Re b1, Im b1}, bracket {gam,G}=1 at fixed total J.
import numpy as np, sys
from multiprocessing import Pool
from portal_b import one,rhs
from portal3 import true
K=12; ell=2*np.pi*np.arange(K)/K
def consts(m):
    m0,m1,m2=m; M=m0+m1; return m0*m1/M, M, M*m2/(M+m2), M+m2
def Gin(s,e,m): mu,M,_,_=consts(m); return s*mu*np.sqrt(M*(1-e*e))
def job(P,s,q0,x0,m,X):
    # keep J = G + Lout fixed at the value given by (q0,x0); outer parabola: Lout = muo sqrt(2 MT q)
    mu,M,muo,MT=consts(m); J=Gin(s,np.hypot(*x0),m)+muo*np.sqrt(2*MT*q0); L=[]
    for x in X:
        e=float(np.hypot(*x)); w=float(np.arctan2(x[1],x[0])); q=((J-Gin(s,e,m))/muo)**2/(2*MT)
        L+=[(s,q,true(l,e),e,w,m) for l in ell]
    D=np.array(P.map(one,L,chunksize=3)).reshape(-1,K); return D,np.fft.rfft(D,axis=1)/K
A=[("new zero",-1,3.,(-.0299,.4154),(1.,1.,1.)),("new zero",-1,3.5,(-.0208,.3669),(1.,1.,1.)),("new zero",-1,4.,(-.0152,.3291),(1.,1.,1.))]
B=[("near-circular retro",-1,1.8,(.04,.0),(1.,.5,1.)),("near-circular retro",-1,2.4,(.04,.0),(1.,.5,1.)),
   ("near-circular pro",1,3.,(.0,.01),(1.,.5,1.)),("near-circular pro",1,4.,(.0,.01),(1.,.5,1.)),("near-circular pro",1,5.,(.0,.01),(1.,.5,1.))]
if __name__=="__main__":
    rhs(0.,np.ones(8),1.,1.,1.)
    with Pool(10) as P:
        for n,s,q,x,m in(A if sys.argv[1]=="A" else B):
            x=np.array(x)
            for it in range(5):
                h=1e-3; X=[x,x+[h,0],x-[h,0],x+[0,h],x-[0,h]]; D,F=job(P,s,q,x,m,X); f=F[:,1]
                a,b=(f[1]-f[2])/(2*h),(f[3]-f[4])/(2*h); Jm=np.array([[a.real,b.real],[a.imag,b.imag]])
                if abs(f[0])<1e-3*abs(F[0,0]): break
                x=x-np.linalg.solve(Jm,[f[0].real,f[0].imag])
            mu,M,_,_=consts(m); e=np.hypot(*x); nn=np.sqrt(M)
            # d(x,y)=e de dgam ; dG=-s mu sqrt(M) e/sqrt(1-e^2) de ; {u,v}=d(u,v)/d(gam,G)= det * e /(dG/de) * (-1)
            br=np.linalg.det(Jm)*np.sqrt(1-e*e)/(s*mu*np.sqrt(M))
            pred=2/nn*br; mean=F[0,0].real
            print(f"{n:20s} m={m} q={q} zero=({x[0]:+.4f},{x[1]:+.4f}) measured={mean:+.4e} predicted={pred:+.4e} ratio={mean/pred:.4f}",flush=True)
