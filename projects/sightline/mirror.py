"""Two light planets, exact three-body integration. Which systems have the same line-of-sight velocity of the star?
Parameters: for each planet (log P, e cos w, e sin w, mean longitude phase, log K) and the hidden log m0, i1, i2, dOmega.
Starts: visible parameters near the truth, hidden ones random. Counts distinct solutions of zero residual."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np,sys,time
from multiprocessing import Pool
from functools import reduce
def state(q):
    """q (k,14), complex allowed -> masses (k,3), positions and velocities relative to the star. z is the line of sight."""
    q=q.T;m0=np.exp(q[10]);out=[];ms=[m0]
    for j in(0,1):
        P=np.exp(q[5*j]);h,k=q[5*j+1],q[5*j+2];l=q[5*j+3];K=np.exp(q[5*j+4]);i=q[11+j];O=q[13] if j else 0*q[13]
        e=np.sqrt(h*h+k*k);w=np.arctan(k/h)+np.pi*(h.real<0) if not np.iscomplexobj(h) else np.arctan(k/h)+np.pi*(h.real<0)
        M=l-w;E=M+e*np.sin(M)
        for _ in range(30):E=E-(E-e*np.sin(E)-M)/(1-e*np.cos(E))
        n=2*np.pi/P;m=K/np.sin(i)*(m0*m0/n)**(1/3)*np.sqrt(1-e*e);a=((m0+m)/n**2)**(1/3);b=a*np.sqrt(1-e*e)
        X,Y=a*(np.cos(E)-e),b*np.sin(E);d=n/(1-e*np.cos(E));U,V=-a*np.sin(E)*d,b*np.cos(E)*d
        c,s=np.cos(w),np.sin(w);f=lambda x,y:(lambda p,r:np.stack([np.cos(O)*p-np.sin(O)*r*np.cos(i),np.sin(O)*p+np.cos(O)*r*np.cos(i),r*np.sin(i)],-1))(c*x-s*y,s*x+c*y)
        out.append((f(X,Y),f(U,V)));ms.append(m)
    return np.stack(ms,-1),out
c3=2**(1/3);CS=[1/(2-c3),-c3/(2-c3),1/(2-c3)]
def rv(q,T,n,st):
    m,o=state(q);k=len(q);z=np.zeros((k,3),o[0][0].dtype);X=np.stack([z,o[0][0],o[1][0]],1);W=np.stack([z,o[0][1],o[1][1]],1);dt=T/n/st;out=[]
    def acc(X):
        A=np.zeros_like(X)
        for a,b in((0,1),(0,2),(1,2)):
            D=X[:,b]-X[:,a];s=((D**2).sum(1)**-1.5)[:,None];A[:,a]+=m[:,b:b+1]*s*D;A[:,b]-=m[:,a:a+1]*s*D
        return A
    for s in range(n*st):
        for c in CS:X=X+.5*c*dt*W;W=W+c*dt*acc(X);X=X+.5*c*dt*W
        if (s+1)%st==0:out.append(W[:,0,2])
    return np.stack(out,1)
def truth(rng,mu):
    while 1:
        r=rng.uniform(1.6,3.2);e=rng.uniform(.08,.3,2);w=rng.uniform(0,2*np.pi,2);i=rng.uniform(.5,np.pi-.5,2);O=rng.uniform(-np.pi,np.pi)
        cosm=np.cos(i[0])*np.cos(i[1])+np.sin(i[0])*np.sin(i[1])*np.cos(O)
        if r**(2/3)*(1-e[1])>1.25*(1+e[0]) and abs(cosm)<np.cos(.25):break
    q=np.array([0,e[0]*np.cos(w[0]),e[0]*np.sin(w[0]),rng.uniform(0,6.28),0,np.log(r),e[1]*np.cos(w[1]),e[1]*np.sin(w[1]),rng.uniform(0,6.28),0,0,i[0],i[1],O])
    for j,s in((4,11),(9,12)):   # K for planet mass mu
        P=np.exp(q[j-4]);q[j]=np.log(mu*rng.uniform(.5,1)*np.sin(q[s])*(2*np.pi/P)**(1/3)/np.sqrt(1-e[j//5]**2))
    return q
def res(q,D,T,n,st):
    with np.errstate(all='ignore'):return np.nan_to_num(rv(q,T,n,st).real-D,nan=1e3,posinf=1e3,neginf=-1e3)
def work(a):
    seed,mu,lim=a;t0=time.time();rng=np.random.default_rng(seed);p=truth(rng,mu);T,n,st=12.,120,6;D=rv(p[None],T,n,st)[0];sc=np.abs(D).max();S=[];tot=0
    while time.time()-t0<lim:
        k=12;q=np.tile(p,(k,1));q[:,:10]+=rng.normal(0,mu,(k,10));q[:,10]=rng.uniform(-1.5,1.5,k);q[:,11:13]=np.arccos(rng.uniform(-.97,.97,(k,2)));q[:,13]=rng.uniform(-np.pi,np.pi,k);tot+=k
        lam=np.full(k,1e-3);r=res(q,D,T,n,st)/sc;c=(r**2).sum(1)
        for it in range(45):
            Q=(q[:,None,:]+1e-30j*np.eye(14)).reshape(-1,14)
            with np.errstate(all='ignore'):J=np.nan_to_num(rv(Q,T,n,st).imag.reshape(k,14,n)/1e-30/sc,posinf=0,neginf=0)
            d=np.sqrt((J**2).sum(2))+1e-300;Jn=J/d[:,:,None];step=np.empty_like(q)
            for u in range(k):
                U,s,Vt=np.linalg.svd(Jn[u].T,full_matrices=False);step[u]=-(Vt.T@(s/(s*s+lam[u]*s[0]**2*1e-3+1e-30)*(U.T@r[u])))/d[u]
            step*=np.minimum(1,.6/np.maximum(np.abs(step).max(1),1e-300))[:,None]
            q2=q+step;q2[:,10]=q2[:,10].clip(-4,4);r2=res(q2,D,T,n,st)/sc;c2=(r2**2).sum(1);ok=c2<c
            q=np.where(ok[:,None],q2,q);r=np.where(ok[:,None],r2,r);c=np.where(ok,c2,c);lam=np.where(ok,lam*.1,lam*8).clip(1e-26,1e9)
        for a_,b in zip(np.abs(r).max(1),q):S.append((a_,b))
    return seed,p,tot,S
def canon(q):
    """positions and velocities up to rotation about z"""
    m,o=state(q[None]);return np.concatenate([m[0]/[1,.01,.01]]+[np.concatenate([o[j][k][0] for j in(0,1) for k in(0,1)])]),m[0],np.stack([o[j][k][0] for j in(0,1) for k in(0,1)])
def compare(q,p):
    _,m,X=canon(q);_,mp,Y=canon(p);best=[]
    for mir in(1,-1):
        A=X[:,0]+1j*X[:,1]*mir;B=Y[:,0]+1j*Y[:,1];ph=(A.conj()@B);ph/=abs(ph);best.append(max(np.abs(A*ph-B).max(),np.abs(X[:,2]-Y[:,2]).max(),np.abs(m/mp-1).max()))
    return best
if __name__=='__main__':
    k=int(sys.argv[1]);mu=float(sys.argv[2]);lim=float(sys.argv[3])
    with Pool(min(k,20)) as pool:R=pool.map(work,[(s,mu,lim) for s in range(k)],chunksize=1)
    tp=tm=to=0
    for s,p,tot,S in R:
        C=[(a,*compare(b,p),b) for a,b in S if a<1e-10];same=sum(c[1]<1e-3 for c in C);mir=sum(c[2]<1e-3 and c[1]>=1e-3 for c in C);oth=[c for c in C if min(c[1],c[2])>=1e-3]
        bad=sorted([(a,min(compare(b,p))) for a,b in S if a>=1e-10 and min(compare(b,p))>=.05],key=lambda x:x[0])[:1];tp+=same;tm+=mir;to+=len(oth)
        print(s,'P ratio %.2f mutual incl %3.0f'%(np.exp(p[5]),np.degrees(np.arccos(np.cos(p[11])*np.cos(p[12])+np.sin(p[11])*np.sin(p[12])*np.cos(p[13])))),'starts',tot,'true',same,'mirror',mir,'other exact',len(oth),'best non-solution %.0e'%bad[0][0] if bad else '',[np.round(o[3][10:],3) for o in oth[:2]])
    print('sum true',tp,'mirror',tm,'other',to)
