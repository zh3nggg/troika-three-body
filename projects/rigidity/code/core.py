import numpy as np, math, os
from numba import njit, prange, set_num_threads
from scipy.interpolate import CubicSpline
set_num_threads(8)
# c(t)=g(1+Re sum_k A_k e^{ikt}), A complex, k=1..N   (A_k = 2 a_k in the text, a_k Fourier coeff)
@njit(fastmath=False)
def cf(g,A,t):
    e=complex(math.cos(t),math.sin(t)); s=0j
    for k in range(A.size-1,-1,-1): s=(s+A[k])*e
    return g*(1+s.real)
@njit(fastmath=False)
def cint(g,A,t):   # mean-zero primitive of c-g and second primitive
    s=0.0;s2=0.0
    for k in range(1,A.size+1):
        w=A[k-1]*complex(math.cos(k*t),math.sin(k*t))
        s+=(w/(1j*k)).real; s2+=(-w/(k*k)).real
    return g*s,g*s2
@njit(fastmath=False)
def shoot(g,A,T,X,h0,sg):
    # forward (sg=1): future parabolic orbit at height X, time T; integrate back to z=0. sg=-1: time reversed c(-t)
    # E(T) = -1/2 int_T^inf c' U^3 ds ; integrate by parts with u=(z^2+c)^{-3/2}~z^{-3}(1-1.5c/z^2)
    B=A if sg>0 else np.conj(A)
    c=cf(g,B,T); C1,C2=cint(g,B,T)
    v=math.sqrt(2/X)
    for _ in range(8):
        E=0.5*(c-g)*X**-3 +0.5*(-3*X**-4*v)*C1*(-1)*(-1) - 0.5*(12*X**-5*v*v+3*X**-6)*C2
        # 5th order piece from c-dependence of U^3 : -(3/8)(c^2-<c^2>)X^-5
        c2m=0.0
        for k in range(A.size): c2m+=abs(A[k])**2/2
        E-= (3/8.)*(c*c-g*g*(1+c2m))*X**-5
        v=math.sqrt(2*(1/math.sqrt(X*X+c)+E))
    t=T;z=X
    w1=-1.17767998417887;w2=0.235573213359357;w3=0.784513610477560;w0=1-2*(w1+w2+w3)
    W=(w3,w2,w1,w0,w1,w2,w3)
    while True:
        h=-h0*(1+0.25*min(z,16.0)/ (g**0.5+0.3)) if True else -h0
        if h<-0.12: h=-0.12
        if not (z==z and v==v and abs(z)<1e4): return T,0.0
        t0,z0,v0=t,z,v
        for w in W:
            k=w*h; z+=.5*k*v;t+=.5*k; r=z*z+cf(g,B,t); v-=k*z/(r*math.sqrt(r)); z+=.5*k*v;t+=.5*k
        if z<=0:
            t,z,v=t0,z0,v0
            for _ in range(7):
                h=-z/v
                for w in W:
                    k=w*h; z+=.5*k*v;t+=.5*k; r=z*z+cf(g,B,t); v-=k*z/(r*math.sqrt(r)); z+=.5*k*v;t+=.5*k
            return t,v
@njit(parallel=True)
def curves(g,A,n,X,h):
    o=np.empty((4,n))
    for j in prange(2*n):
        i=j%n; s=j//n
        t,v=shoot(g,A,2*np.pi*i/n,X,h,1 if s==0 else -1)
        o[2*s,i]=t;o[2*s+1,i]=v
    return o
def fgraph(t,v,m):   # returns 0.5 v^2 on uniform grid; None if not a graph
    t=t.copy()
    tt=np.concatenate([t,[t[0]+2*np.pi]])
    if np.any(np.diff(tt)<=1e-6): return None
    # Fourier inversion: t = T + tau(T) smooth; solve by spline
    cs=CubicSpline(tt,np.concatenate([.5*v*v,[.5*v[0]**2]]),bc_type='periodic')
    x=2*np.pi*np.arange(m)/m
    return cs(tt[0]+np.mod(x-tt[0],2*np.pi))
def fcoef(t,v,K):
    """Fourier coeffs of F(t)=v^2/2 on the section, k=1..K, by change of variables in the integral (spectral)."""
    n=t.size; T=2*np.pi*np.arange(n)/n
    tau=t-T; f=.5*v*v
    th=np.fft.fft(tau)/n; kk=np.fft.fftfreq(n,1/n); dt=1+np.real(np.fft.ifft(1j*kk*th*n))
    return np.array([np.mean(f*dt*np.exp(-1j*k*t)) for k in range(1,K+1)]), dt.min()
_g={}
import mpmath as mp
def ghat(w):
    w=round(float(w),10)
    if w not in _g:
        e=np.exp(1j*np.pi/6)
        u,wt=GL; x=u
        from scipy.special import hyp2f1
        z=x*e; s=SZ
        _g[w]=2*np.real(np.sum(wt*(1+z*z)**(-1.25)/np.sqrt(2)*e*np.exp(1j*w*s)))
    return _g[w]
def _setup():
    xs=[];ws=[];u,w=np.polynomial.legendre.leggauss(40)
    ed=np.concatenate([[0,.3,.6,.9,1.2,1.6],2.0*1.35**np.arange(0,45)])
    for a,b in zip(ed[:-1],ed[1:]): xs.append((b-a)/2*u+(a+b)/2);ws.append((b-a)/2*w)
    x=np.concatenate(xs);wt=np.concatenate(ws); e=np.exp(1j*np.pi/6)
    ds=(1+(x*e)**2)**.25/np.sqrt(2)*e
    # s(z) by cumulative quadrature per panel
    s=np.empty(x.size,complex);acc=0;i=0
    for a,b in zip(ed[:-1],ed[1:]):
        for j in range(40):
            xx=(x[i+j]-a)/2*u+(x[i+j]+a)/2; s[i+j]=acc+np.sum((x[i+j]-a)/2*w*(1+(xx*e)**2)**.25)/np.sqrt(2)*e
        acc+=np.sum((b-a)/2*w*(1+(x[i:i+40]*e)**2)**.25)/np.sqrt(2)*e; i+=40
    return (x,wt),s
GL,SZ=_setup()
def eps(g,A,K,n=48,X=80.,h=.03):
    """normalised splitting coefficients e_k; linear theory: e_k=A_k"""
    o=curves(float(g),np.asarray(A,complex),n,X,h)
    a,d1=fcoef(o[0],o[1],K); b,d2=fcoef(o[2],o[3],K)
    d=a-np.conj(b)        # F+ - F-, F-(t)=F~+(-t)
    k=np.arange(1,K+1); w=k*g**.75
    lin=np.array([ghat(x) for x in w])
    return d/(-0.25j*w*lin/np.sqrt(g)), min(d1,d2), d
