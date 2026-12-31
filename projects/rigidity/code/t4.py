# complex test of Lemma 3: D(t0,s0=i sigma) computed from complex orbits with REAL time, c=1+A cos(m t)
import numpy as np
T0=0.618024892433790639
def f(z,c): r=z*z+c; return -z*r**-1.5
def U(z,c): return (z*z+c)**-.5
def half(z0,t0,A,w,sg,L=60.,n=9000):
    """parabolic orbit from z0 at t0 to +inf in direction sg; returns renormalised action. sg=-1: reversal, z->-z."""
    z0=z0*sg
    c=lambda t: 1+A*np.cos(w*(t0+sg*t))
    # graded real time grid t=x^3-type refined near 0
    x=np.linspace(0,1,n+1); T=L*(0.004*x+0.996*x**3)
    def go(v0):
        z=z0*np.ones_like(t0,complex); v=v0.copy(); S=np.zeros_like(z)
        # variational dz/dv0
        y=np.zeros_like(z);p=np.ones_like(z)
        def rhs(t,s):
            z,v,S,y,p=s; ct=c(t); r=z*z+ct; rm=r**-1.5
            return np.array([v,-z*rm,.5*v*v+r**-.5,p,(-rm+3*z*z*rm/r)*y])
        s=np.array([z,v,S,y,p])
        for i in range(n):
            h=T[i+1]-T[i];t=T[i]
            k1=rhs(t,s);k2=rhs(t+h/2,s+h/2*k1);k3=rhs(t+h/2,s+h/2*k2);k4=rhs(t+h,s+h*k3)
            s=s+h/6*(k1+2*k2+2*k3+k4)
        return s
    v=np.sqrt(2*U(z0,1+0j))*np.ones_like(t0,complex)
    tE=T[-1]; ct=c(tE); C1=A*np.sin(w*(t0+sg*tE))/w*sg   # primitive in the forward variable
    for _ in range(7):
        s=go(v); z,vv,S,y,p=s
        E=.5*(ct-1)*z**-3-1.5*C1*z**-4*vv
        vt=np.sqrt(2*(U(z,ct)+E)); 
        dv=(vv-vt)/(p+vt**-1*z**-2*y)
        v=v-dv
        if np.max(abs(dv))<1e-14: break
    s=go(v);z,vv,S,y,p=s
    # renormalisation: S - 2 sqrt2 z^{1/2}, tail for c=1 : int (v0 - sqrt2 z^-1/2) dz = -(sqrt2/4)*z^{-3/2}/(3/2)
    tail=-(np.sqrt(2)/4)*z**-1.5/1.5
    return S-2*np.sqrt(2)*np.sqrt(z)+tail
def z0of(sig):
    from scipy.special import hyp2f1; from scipy.optimize import brentq
    return 1j*brentq(lambda y:y*hyp2f1(-.25,.5,1.5,y*y)/np.sqrt(2)-sig,0,1)
nt=16; ph=2*np.pi*np.arange(nt)/nt
for w in (2.,4.,8.,16.):
    W=2*w; d=min(T0/2,1/W); zz=z0of(T0-d)
    for A in (.01,.02):
        D=-(half(zz,ph/w,A,w,1)+half(zz,ph/w,A,w,-1))
        F=np.fft.fft(D)/nt
        print("w=%g delta=%.4f A=%g"%(w,d,A),"|D_1|/A %.4f"%(abs(F[-1])/A),"|D_2|/A^2 %.4f %.4f"%(abs(F[2])/A**2,abs(F[-2])/A**2),"times delta: %.4f"%(max(abs(F[2]),abs(F[-2]))/A**2*d),"D_0 dev/A^2*delta %.4f"%(abs(F[0]-F0)/A**2*d if False else 0),flush=True)
