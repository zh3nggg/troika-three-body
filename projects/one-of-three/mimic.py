"""Planar three-body problem, G=1. Body 0 is observed. Search for a second system (m0,m1,m2,r1,r2,v1,v2)
with the same motion of body 0. Frame: body 0 at rest at the origin at time 0."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np,sys,time
from multiprocessing import Pool
from scipy.optimize import least_squares
def traj(P,T,n,m):
    """P: (k,11) array of systems. Returns star path at m times, by RK8-like composition of RK4 with n steps."""
    M=P[:,:3];k=len(P);x=np.zeros((k,3,2));v=np.zeros((k,3,2));x[:,1]=P[:,3:5];x[:,2]=P[:,5:7];v[:,1]=P[:,7:9];v[:,2]=P[:,9:11]
    def acc(x):
        a=np.zeros_like(x)
        for i,j in((0,1),(0,2),(1,2)):
            d=x[:,j]-x[:,i];q=(d**2).sum(1)**-1.5
            a[:,i]+=(M[:,j]*q)[:,None]*d;a[:,j]-=(M[:,i]*q)[:,None]*d
        return a
    h=T/n;out=[]
    for s in range(n):
        a1=acc(x);x2=x+h/2*v;v2=v+h/2*a1;a2=acc(x2);x3=x+h/2*v2;v3=v+h/2*a2;a3=acc(x3);x4=x+h*v3;v4=v+h*a3;a4=acc(x4)
        x=x+h/6*(v+2*v2+2*v3+v4);v=v+h/6*(a1+2*a2+2*a3+a4)
        if (s+1)%(n//m)==0:out.append(x[:,0])
    return np.stack(out,1).reshape(k,-1)
def enc(p):q=p.copy();q[:3]=np.log(p[:3]);return q
def dec(q):p=q.copy();p[...,:3]=np.exp(q[...,:3]);return p
def system(rng):
    while 1:
        p=np.empty(11);p[:3]=np.exp(rng.uniform(-1,1,3));p[3:7]=rng.uniform(-2,2,4);p[7:]=rng.normal(0,.8,4)
        r1,r2=p[3:5],p[5:7]
        if min(np.hypot(*r1),np.hypot(*r2),np.hypot(*(r1-r2)))>.5:return p
def work(seed):
    rng=np.random.default_rng(seed);p=system(rng);T,n,m=2.5,400,40;t0=time.time();res=[]
    D=traj(p[None],T,n,m)[0]
    if not np.isfinite(D).all() or np.abs(D).max()>50:return seed,None,[]
    starts=0
    while time.time()-t0<50:
        q0=enc(system(rng));starts+=1
        def f(q):
            with np.errstate(all='ignore'):r=traj(dec(q)[None],T,n,m)[0]-D
            return np.nan_to_num(r,nan=1e3,posinf=1e3,neginf=-1e3).clip(-1e3,1e3)
        def J(q):
            h=1e-6;Q=np.concatenate([q+h*np.eye(11),q-h*np.eye(11)])
            with np.errstate(all='ignore'):R=traj(dec(Q),T,n,m)
            return np.nan_to_num((R[:11]-R[11:]).T/(2*h),nan=0,posinf=0,neginf=0).clip(-1e6,1e6)
        try:s=least_squares(f,q0,J,method='lm',max_nfev=150,xtol=1e-14,ftol=1e-14,gtol=1e-15)
        except Exception:continue
        e=np.abs(s.fun).max();q=dec(s.x);sw=q[[0,2,1,5,6,3,4,9,10,7,8]]
        d=min(np.abs(q-p).max(),np.abs(sw-p).max());res.append((e,d,q))
    return seed,p,res
if __name__=='__main__':
    k=int(sys.argv[1]) if len(sys.argv)>1 else 20
    with Pool(k) as pool:R=pool.map(work,range(100,100+k),chunksize=1)
    tot=same=0;near=[]
    for s,p,r in R:
        if p is None:continue
        tot+=len(r);ok=[x for x in r if x[1]<1e-3];same+=len(ok);other=[x for x in r if x[1]>=1e-3]
        b=min(other,key=lambda x:x[0]) if other else None
        print(s,'starts',len(r),'true system found',len(ok),'best other: max error %.1e distance %.2g'%(b[0],b[1]) if b else '')
        near+=[(x[0],x[1],s,x[2],p) for x in other if x[0]<1e-7]
    print('total',tot,'true',same,'other below 1e-7:',len(near))
    for z in sorted(near,key=lambda z:z[0])[:6]:print('%.1e %.2g'%z[:2],z[2],np.round(z[3],4),np.round(z[4],4))
