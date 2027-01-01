"""Check of equation (3), Section 8: for c=1+.5cos t compute V,a,b by integrating the field from three nearby starts, then compare Gamma(t,v) with c(t)."""
import numpy as np
from scipy.integrate import solve_ivp
c=lambda t:1+.5*np.cos(t)
def speed(z0,t0):
    lo,hi=.5,3.
    f=lambda x,y:[y[1],-y[0]*(y[0]**2+c(t0+x))**-1.5]
    top=lambda x,y:y[0]-300; top.terminal=True
    back=lambda x,y:y[1]; back.terminal=True
    for _ in range(46):
        m=(lo+hi)/2; r=solve_ivp(f,(0,1e5),[z0,m],events=[top,back],rtol=1e-11,atol=1e-12,method='DOP853')
        lo,hi=(m,hi) if (len(r.t_events[1]) or r.y[1,-1]**2/2<(300**2+1)**-.5) else (lo,m)
    return (lo+hi)/2
h=.04
def one(t):
    v=[speed(j*h,t) for j in(-2,-1,0,1,2)]; w=[speed(0.,t+j*h) for j in(-2,-1,1,2)]; V=v[2]
    d1=lambda u:(u[0]-8*u[1]+8*u[3]-u[4])/(12*h); d2=lambda u:(-u[0]+16*u[1]-30*u[2]+16*u[3]-u[4])/(12*h*h)
    u=[w[0],w[1],V,w[2],w[3]]; return t,d1(v)+d1(u)/V,(d2(u)/V-2*(d1(u)/V)**2-V*d2(v))**(-2/3),c(t)
if __name__=="__main__":
    from multiprocessing import Pool
    with Pool(6) as P:
        for r in P.imap(one,np.arange(6)*1.05): print("t=%.2f  a+V'/V=%.1e  Gamma(t,v) %.6f  true %.6f"%r,flush=True)
