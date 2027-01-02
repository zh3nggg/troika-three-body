"""Cramer-Rao forecast: one star and a dark pair, velocity of the star along the line of sight only.
Masses and outer orbit as published for Gaia BH1, the dark object replaced by two equal ones. Units: solar mass, AU, yr/(2 pi), G=1.
200 velocities, 10 m/s each, evenly spread. All 15 parameters and the velocity zero point are free.
Derivatives by complex steps. Random phases, node and pericentres; prints the median and the range."""
import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from multiprocessing import Pool
AU=29.7847e3   # m/s, orbital speed of a unit orbit
def Rx(a):return np.array([[1,0,0],[0,np.cos(a),-np.sin(a)],[0,np.sin(a),np.cos(a)]])
def Rz(a):return np.array([[np.cos(a),-np.sin(a),0],[np.sin(a),np.cos(a),0],[0,0,1]])
def errors(ratio,mut,orb,seed,sub=1,k=1.,n=200):
    rng=np.random.default_rng(seed);ph1,ph2,w1,nod=rng.uniform(0,2*np.pi,4);d=np.pi/180
    M=k*np.array([.93,4.81,4.81]);tot=M.sum();mi=M[1]+M[2];Pout=185.6/365.25*2*np.pi;aout=(tot*(Pout/2/np.pi)**2)**(1/3);ain=(mi*(Pout/ratio/2/np.pi)**2)**(1/3)
    O=Rx(126.6*d)@Rz(12.8*d);I=O@Rz(nod)@Rx(mut*d)@Rz(w1)          # inner plane tilted by exactly `mut` against the outer one
    def kep(mu,a,e,f,R):
        r=a*(1-e*e)/(1+e*np.cos(f));h=np.sqrt(mu*a*(1-e*e));return R@(r*np.array([np.cos(f),np.sin(f),0])),R@(mu/h*np.array([-np.sin(f),e+np.cos(f),0]))
    r,v=kep(mi,ain,.05,ph1,I);R,V=kep(tot,aout,.45,ph2,O)           # R: star minus centre of the pair
    x1=-R-M[2]/mi*r;x2=-R+M[1]/mi*r;v1=-V-M[2]/mi*v;v2=-V+M[1]/mi*v
    q=np.concatenate([np.log(M),x1,x2,v1,v2]);B=q+1e-30j*np.eye(15);m=np.exp(B[:,:3]);z=np.zeros((15,3),complex)
    X=np.stack([z,B[:,3:6],B[:,6:9]],1);W=np.stack([z,B[:,9:12],B[:,12:]],1);T=orb*Pout;st=sub*int(np.ceil(orb*ratio*160/n));dt=T/n/st;out=[]
    def acc(X):
        A=np.zeros_like(X)
        for a,b in((0,1),(0,2),(1,2)):
            D=X[:,b]-X[:,a];s=((D**2).sum(1)**-1.5)[:,None];A[:,a]+=m[:,b:b+1]*s*D;A[:,b]-=m[:,a:a+1]*s*D
        return A
    c3=2**(1/3);cs=[1/(2-c3),-c3/(2-c3),1/(2-c3)]
    for s in range(n*st):
        for c in cs:X=X+.5*c*dt*W;W=W+c*dt*acc(X);X=X+.5*c*dt*W
        if (s+1)%st==0:out.append(W[:,0,2])
    J=np.column_stack([np.stack(out,1).imag.T/1e-30,np.ones(n)])*AU/10.
    sc=np.linalg.norm(J,axis=0)+1e-300;U,S,Vt=np.linalg.svd(J/sc,full_matrices=False)
    S,Vt=S[:-1],Vt[:-1]                                              # the unseen rotation
    C=(Vt.T/S**2)@Vt/np.outer(sc,sc);return np.sqrt(np.diag(C)[:3]),S[-1]/S[0]
def f(j):return j,errors(*j)
if __name__=='__main__':
    a,_=errors(12.3,30,4,0);b,_=errors(12.3,30,4,0,2);c,_=errors(12.3,30,4,0,1,8.)
    print('step check',np.abs(b/a-1).max(),' all masses times 8 (lengths, speeds times 2): errors halve',c/a)
    L=[(r,mu,o,s) for r in(8.3,12.3,20.3) for mu in(0,10,30,60) for o in(4,10) for s in range(9)]
    with Pool(20) as p:R=dict(p.map(f,L,chunksize=1))
    for r in(8.3,12.3,20.3):
        for mu in(0,10,30,60):
            for o in(4,10):
                E=np.array([R[r,mu,o,s][0] for s in range(9)])*100;E=np.column_stack([E[:,0],E[:,1:].max(1)]);c=min(R[r,mu,o,s][1] for s in range(9))
                print('inner %4.1f d, tilt %2d, %4.1f yr: star %.2g%% (%.2g-%.2g)  worse dark body %.2g%% (%.2g-%.2g)  smallest cond %.0e'%(185.6/r,mu,o*185.6/365.25,np.median(E[:,0]),*E[:,0].take([E[:,0].argmin(),E[:,0].argmax()]),np.median(E[:,1]),E[:,1].min(),E[:,1].max(),c))
