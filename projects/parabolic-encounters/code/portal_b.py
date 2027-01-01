# Parabolic passage past a circular binary, all phases: change of outer energy, prograde vs retrograde.
import numpy as np, numba as nb, sys
from scipy.integrate import solve_ivp
from multiprocessing import Pool
@nb.njit(cache=True)
def rhs(t,y,m0,m1,m2):
    # r = q1-q0, X = q2 - cm(q0,q1)
    M=m0+m1; rx,ry,vx,vy,X,Y,U,V=y
    a0=-m1/M; a1=m0/M
    d0x=X-a0*rx; d0y=Y-a0*ry; d1x=X-a1*rx; d1y=Y-a1*ry
    i0=(d0x*d0x+d0y*d0y)**-1.5; i1=(d1x*d1x+d1y*d1y)**-1.5; ir=(rx*rx+ry*ry)**-1.5
    f=(M+m2)/M
    return np.array([vx,vy,-M*rx*ir+m2*(d1x*i1-d0x*i0),-M*ry*ir+m2*(d1y*i1-d0y*i0),U,V,
                     -f*(m0*d0x*i0+m1*d1x*i1),-f*(m0*d0y*i0+m1*d1y*i1)])
def Eout(y,m0,m1,m2):
    # inner Kepler energy change is measured from the inner orbit: outer = total - inner
    M=m0+m1; mu=m0*m1/M; r=np.hypot(y[0],y[1]); return mu*(y[2]**2+y[3]**2)/2-m0*m1/r
def one(a):
    s,q,ph,e,w,m=a; m0,m1,m2=m; M=m0+m1; MT=M+m2; R=120.
    p=2*q; f=-np.arccos(p/R-1); L=np.sqrt(MT*p)
    X=[R*np.cos(f),R*np.sin(f)]; Vv=[-np.sin(f)*MT/L,(1+np.cos(f))*MT/L]
    # inner orbit, semi-major axis 1, true anomaly ph, pericentre direction w, sense s
    h=np.sqrt(M*(1-e*e)); r=(1-e*e)/(1+e*np.cos(ph)); vr=M/h*e*np.sin(ph); vt=h/r
    c,sn=np.cos(ph),np.sin(ph); x=np.array([r*c,s*r*sn]); v=np.array([vr*c-vt*sn,s*(vr*sn+vt*c)])
    Q=np.array([[np.cos(w),-np.sin(w)],[np.sin(w),np.cos(w)]]); x=Q@x; v=Q@v
    y0=np.r_[x,v,X,Vv]; T=2*(np.sqrt(p**3/MT)*(np.tan(-f/2)+np.tan(-f/2)**3/3)/2)
    S=solve_ivp(rhs,(0,T),y0,method="DOP853",rtol=1e-12,atol=1e-13,args=(m0,m1,m2))
    return -(Eout(S.y[:,-1],*m)-Eout(y0,*m))
if __name__=="__main__":
    rhs(0.,np.ones(8),1.,1.,1.)
    m=(1.,1.,1.); K=12; ph=2*np.pi*np.arange(K)/K
    with Pool(8) as P:
        for s,name in((1,"prograde"),(-1,"retrograde")):
            for q in((2.5,3,3.5,4) if s>0 else (1.5,1.8,2.1,2.4)):
                d=np.array(P.map(one,[(s,q,x,0.,0.,m) for x in ph])); F=np.fft.rfft(d)/K
                print(f"{name:10s} q={q}: outer energy change min={d.min():+.3e} max={d.max():+.3e} mean={F[0].real:+.3e} |h1|={2*abs(F[1]):.1e} |h2|={2*abs(F[2]):.1e}")
