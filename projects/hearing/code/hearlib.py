"""V(t): critical launch speed from z=0 for z''=-z/(z^2+c(t))^{3/2}. Integrate the parabolic family inwards with z as the variable.
1) trace identity  mean V^2 = 2 mean c^{-1/2};  2) recover c from V by Newton's method, starting from a constant."""
import numpy as np
n=48; X=np.linspace(0,np.arcsinh(3000.),2401)[::-1]; zz=np.sinh(X)
def ev(co,t): return sum((co[2*k-1]*np.cos(k*t)+co[2*k]*np.sin(k*t) for k in range(1,(len(co)+1)//2)),co[0]+0*t)
def V(cf,cbar,m=n):
    s=2*np.pi*np.arange(m)/m; t=s.copy(); v=np.sqrt(2)*(zz[0]**2+cbar)**-.25*np.ones(m)
    def F(x,t,v): z=np.sinh(x); d=np.cosh(x); return d/v,-d*z*(z*z+cf(t))**-1.5/v
    for x0,x1 in zip(X[:-1],X[1:]):
        h=x1-x0; a=F(x0,t,v);b=F(x0+h/2,t+h/2*a[0],v+h/2*a[1]);c=F(x0+h/2,t+h/2*b[0],v+h/2*b[1]);e=F(x1,t+h*c[0],v+h*c[1])
        t=t+h/6*(a[0]+2*b[0]+2*c[0]+e[0]);v=v+h/6*(a[1]+2*b[1]+2*c[1]+e[1])
    o=np.argsort(t%(2*np.pi)); tt=(t%(2*np.pi))[o]; vv=v[o]           # trigonometric least squares on a uniform-ish sample
    K=m//2-2; B=np.column_stack([np.ones(m)]+[f(k*tt) for k in range(1,K) for f in(np.cos,np.sin)]); co=np.linalg.lstsq(B,vv,rcond=None)[0]; return co
ecc=lambda e:(lambda t:(lambda u:(1-e*np.cos(u))**2/4)(kepler(t,e)))
def kepler(t,e):
    u=t+e*np.sin(t)
    for _ in range(30): u=u-(u-e*np.sin(u)-t)/(1-e*np.cos(u))
    return u
T=2*np.pi*np.arange(4096)/4096
