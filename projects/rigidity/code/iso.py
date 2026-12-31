# isosceles: q=r^2, q'^2=8q(q+1)^{-1/2}-4G^2 ; ghat_G(w)=int (q+1)^{-3/2} cos(w s) ds ; check positivity + T0(G)
import numpy as np
from scipy.integrate import quad, solve_ivp
from scipy.optimize import brentq
def run(G,ws):
    F=lambda q:8*q/np.sqrt(q+1)-4*G*G
    qm=brentq(F,0,16*G**4+10)
    # T0 = int_{-1}^{qm} dq/sqrt(4G^2-8q(q+1)^{-1/2}), q=qm-x^2
    T0=quad(lambda x:2*x/np.sqrt(max(-F(qm-x*x),1e-300)),0,np.sqrt(qm+1),limit=400,epsabs=1e-12)[0]
    # cut representation: w=q+1 on right side of cut, dw/dtau = i q'
    # solve second order real eq on real axis: q''=4(q+1)^{-1/2}-2q(q+1)^{-3/2}... (E=0)
    f=lambda s,y:[y[1],4/np.sqrt(y[0]+1)-2*y[0]*(y[0]+1)**-1.5]
    out=[]
    # integrate along ray s = x e^{i a}, a=0.35 for decay (q analytic there)
    a=.4;e=np.exp(1j*a)
    # need q along ray: d/dx
    def rhs(x,y):
        q=y[0];p=y[1];qq=np.sqrt(q+1)
        return np.concatenate([[p*e,(4/qq-2*q/qq**3)*e],e*np.exp(1j*ws*x*e)/qq**3])
    s=solve_ivp(rhs,(0,400*max(1,G**3)),np.concatenate([[qm+0j,0j],0j*ws]),rtol=1e-12,atol=1e-14,method='DOP853')
    return T0,2*s.y[2:,-1].real
for G in (.05,.2,.5,1.,1.5):
    ws=np.array([.02,.1,.5,1,2,4,8]); T0,g=run(G,ws)
    print(G,"T0=%.5f"%T0,"g e^{wT0}:",np.round(g*np.exp(ws*T0),4))
