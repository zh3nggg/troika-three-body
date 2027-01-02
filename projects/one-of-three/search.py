"""Batched search for a second planar three-body system with the same motion of body 0. Same model as mimic.py.
Many starts at once, short interval first. The same integrator makes the data, so a true solution has error ~1e-13."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np,sys,time
from multiprocessing import Pool
from mimic import traj,enc,dec,system
def lm(q,D,T,n,m,it,w):
    k=len(q);lam=np.full(k,1e-2);I=np.eye(11)
    def F(q):
        with np.errstate(all='ignore'):r=(traj(dec(q),T,n,m)-D)*w
        return np.nan_to_num(r,nan=1e6,posinf=1e6,neginf=-1e6).clip(-1e6,1e6)
    r=F(q);c=(r**2).sum(1)
    for _ in range(it):
        h=1e-6;Q=(q[:,None,:]+h*np.concatenate([I,-I])[None]).reshape(-1,11);R=F(Q).reshape(k,22,-1)
        J=(R[:,:11]-R[:,11:])/(2*h);H=J@J.transpose(0,2,1);g=np.einsum('kij,kj->ki',J,r)
        d=np.einsum('kii->ki',H)+1e-300
        try:s=-np.linalg.solve(H+(lam[:,None]*d+1e-14*d.max(1,keepdims=True))[:,:,None]*I,g[...,None])[...,0]
        except np.linalg.LinAlgError:break
        s=np.nan_to_num(s);s*=np.minimum(1,2/np.maximum(np.abs(s).max(1),1e-300))[:,None]
        q2=q+s;q2[:,:3]=q2[:,:3].clip(-9,9);r2=F(q2);c2=(r2**2).sum(1);ok=c2<c
        q=np.where(ok[:,None],q2,q);r=np.where(ok[:,None],r2,r);c=np.where(ok,c2,c);lam=np.where(ok,lam*.3,lam*4).clip(1e-15,1e8)
    return q,r
def work(seed):
    rng=np.random.default_rng(seed);t0=time.time();lim=float(sys.argv[2]) if len(sys.argv)>2 else 45
    while 1:
        p=system(rng);D=traj(p[None],3.,240,40)[0]
        if np.isfinite(D).all() and np.abs(D).max()<10:break
    acc0=None;tot=0;found=[]
    while time.time()-t0<lim:
        q=enc(np.array([system(rng) for _ in range(60)]).T).T if False else np.array([enc(system(rng)) for _ in range(60)])
        tot+=60
        for T,it in((.75,25),(1.5,20),(3.,40)):
            n=int(80*T);m=20;d=traj(p[None],T,n,m)[0];q,r=lm(q,d,T,n,m,it,1/T**2)
            e=np.abs(r).max(1);keep=np.argsort(e)[:{.75:40,1.5:25,3.:25}[T]];q=q[keep];r=r[keep]
        e=np.abs(r).max(1)
        for a,b in zip(e,dec(q)):
            s=b[[0,2,1,5,6,3,4,9,10,7,8]];found.append((a,min(np.abs(b-p).max(),np.abs(s-p).max()),b))
    return seed,p,tot,found
if __name__=='__main__':
    k=int(sys.argv[1])
    with Pool(k) as pool:R=pool.map(work,range(200,200+k),chunksize=1)
    hit=0;odd=[]
    for s,p,tot,f in R:
        good=[x for x in f if x[0]<1e-9];true=[x for x in good if x[1]<1e-2];other=[x for x in f if x[1]>=1e-2]
        hit+=bool(true);b=min(other,key=lambda x:x[0]) if other else (9,9)
        print(s,'starts',tot,'true',len(true),'best other %.1e at distance %.2g'%(b[0],b[1]));odd+=[(x,s,p) for x in good if x[1]>=1e-2]
    print('true system recovered in',hit,'of',k,'| other exact solutions',len(odd))
    for x,s,p in odd[:6]:print(s,'%.1e'%x[0],np.round(x[2],4),np.round(p,4))
