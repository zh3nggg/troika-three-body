"""Second-order term of the star's line-of-sight acceleration for two light planets, continued to complex time.
Claim: it has a square-root branch point where D=|r1-r2|^2=0, with jump  2*(-4) D'^(-3/2) tau^(1/2) e_z.[DF(r1)-DF(r2)](r2-r1)."""
import numpy as np
rng=np.random.default_rng(3);dot=lambda a,b:(a*b).sum()
def rot(a,b,c):
    R=lambda t:np.array([[np.cos(t),-np.sin(t),0],[np.sin(t),np.cos(t),0],[0,0,1]]);X=np.array([[1,0,0],[0,np.cos(b),-np.sin(b)],[0,np.sin(b),np.cos(b)]]);return R(a)@X@R(c)
P=[1.,2.37];e=[.25,.15];T=[.1,.9];F=[rot(.3,1.1,.7),rot(1.9,.6,2.2)];n=[2*np.pi/p for p in P];a=[k**(-2/3) for k in n]
def solveE(j,t,E):
    for _ in range(60):E=E-(E-e[j]*np.sin(E)-n[j]*(t-T[j]))/(1-e[j]*np.cos(E))
    return E
def orb(j,E):
    b=np.sqrt(1-e[j]**2);d=n[j]/(1-e[j]*np.cos(E));return a[j]*(F[j][:,0]*(np.cos(E)-e[j])+F[j][:,1]*b*np.sin(E)),a[j]*d*(-F[j][:,0]*np.sin(E)+F[j][:,1]*b*np.cos(E)),a[j]*(1-e[j]*np.cos(E))
DF=lambda r,rho,w:w/rho**3-3*r*dot(r,w)/rho**5
def rhs(t,y,S):
    """y=(u1,u1',u2,u2'); S carries E1,E2 and sqrt(D) for continuation"""
    E1,E2=solveE(0,t,S[0]),solveE(1,t,S[1]);r1,_,p1=orb(0,E1);r2,_,p2=orb(1,E2);N=r2-r1;q=np.sqrt(dot(N,N)+0j);q=q if abs(q-S[2])<abs(q+S[2]) else -q;S[:]=[E1,E2,q]
    f1=-DF(r1,p1,y[0:3])+N/q**3-r2/p2**3;f2=-DF(r2,p2,y[6:9])-N/q**3-r1/p1**3
    return np.concatenate([y[3:6],f1,y[9:12],f2]),DF(r1,p1,y[0:3])+DF(r2,p2,y[6:9]),(r1,r2,p1,p2)
def path(t0,pts,y,S):
    g=None
    for t1 in pts:
        h=t1-t0
        k1,_,_=rhs(t0,y,S);k2,_,_=rhs(t0+h/2,y+h/2*k1,S);k3,_,_=rhs(t0+h/2,y+h/2*k2,S);k4,_,_=rhs(t1,y+h*k3,S);y=y+h/6*(k1+2*k2+2*k3+k4);t0=t1
    return y
def dist(t,E):E1,E2=solveE(0,t,E[0]),solveE(1,t,E[1]);d=orb(0,E1)[0]-orb(1,E2)[0];return dot(d,d),(E1,E2)
t0=.2;found=[]
for x in np.linspace(.2,2.4,23):                      # zeros of D above the real axis, continued along x+iy
    E=[solveE(0,t0+0j,n[0]*(t0-T[0])),solveE(1,t0+0j,n[1]*(t0-T[1]))]
    for s in np.linspace(t0,x,400):E=list(dist(s+0j,E)[1])
    for y in np.linspace(0,.16,80):E=list(dist(x+1j*y,E)[1])
    t=x+.16j;G=list(E)
    for _ in range(50):
        d,G2=dist(t,G);h=1e-7;dd=(dist(t+h,G2)[0]-d)/h;st=d/dd;t=t-st*min(1,.03/abs(st));G=list(G2)
    if abs(dist(t,G)[0])<1e-12 and 0<t.imag<.4 and .1<t.real<2.6 and all(abs(t-f)>1e-5 for f in found):found.append(t)
print('complex encounters near the real axis:',np.round(found,4))
h=[(np.arccosh(1/x)-np.sqrt(1-x*x))/k for x,k in zip(e,n)];print('singular points of planet 1 alone:',np.round(T[0]+P[0]*np.arange(3)+1j*h[0],4),'planet 2:',np.round(T[1]+1j*h[1],4))
import sys
for ts in [found[int(sys.argv[1])]]:
    for R in map(float,sys.argv[2:]):
        S=[solveE(0,t0+0j,n[0]*(t0-T[0])),solveE(1,t0+0j,n[1]*(t0-T[1])),0];d=orb(0,S[0])[0]-orb(1,S[1])[0];S[2]=np.sqrt(dot(d,d));y=np.zeros(12,complex)
        x1=ts.real;y=path(t0,np.linspace(t0,x1,4001)[1:]+0j,y,S);b=ts-1j*R;y=path(x1+0j,x1+1j*np.linspace(0,b.imag,2001)[1:],y,S)
        _,g1,(r1,r2,p1,p2)=rhs(b,y,S);q=S[2];y=path(b,ts+(b-ts)*np.exp(2j*np.pi*np.linspace(0,1,8001)[1:]),y,S);_,g2,_=rhs(b,y,S)
        N=r2-r1;tau=b-ts;dp=dot(N,N)/tau;lead=-4*dp**-1*tau/q*1.0           # D'^(-3/2) tau^(1/2) = tau/(D' sqrt D), branch of sqrt D carried by the path
        lead=-4*tau/(dp*q);pred=-2*lead*(DF(r1,p1,N)-DF(r2,p2,N))
        print('t*=%s radius %.3f  jump/predicted in three directions:'%(np.round(ts,3),R),np.round((g2-g1)/pred,3))
