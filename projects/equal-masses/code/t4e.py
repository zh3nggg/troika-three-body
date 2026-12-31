import sys; sys.path.insert(0,'.')
src=open('t4a.py').read().split("p=params(1.,1.,1.)\nfor ms")[0]; exec(src)
p=params(1.,2.,.7); L0=.7; G=12.; eta=.05-.02j; xi=np.conj(eta); Th=G-abs(eta)**2
for h in (1e-3,1e-2):
  for nx in (4001,16001):
    LL=lambda x: pieces(p,L0,Th+eta*x,eta,x,0,nx=nx)[0]
    num=-1j*(LL(xi+h)-LL(xi-h))/(2*h); C=pieces(p,L0,G,eta,xi,0,nx=nx)[1]
    print('h',h,'nx',nx,'rel.err %.1e'%(abs(C-num)/abs(num)))
# Lemma 2: check the bound sup(|x|+|y|)<=C a and q(0)~T^{-2/3} for a perturbed saddle, by shooting
from scipy.integrate import solve_ivp
from scipy.optimize import brentq
def run(a,q0,K=1.):
    f=lambda s,Y:(lambda q,p,t:[q*(1+K*(q-.5*p)*np.cos(t)),-p*(1+K*(p+.3*q)*np.sin(t+1)),(q+p)**-3])(Y[0],Y[1],Y[2])
    ev=lambda s,Y:Y[0]-a; ev.terminal=True; ev.direction=1
    r=solve_ivp(f,(0,80),[q0,a,0.],events=ev,rtol=1e-7,atol=1e-11,method='DOP853'); return r.y[2,-1],r.y[1,-1]
c=np.pi/16
for a in (.2,.1):
    print('a',a,[ '%.0f: %.3f %.3f'%(T,q0*T**(2/3)*a,p1*T**(2/3)*a) for q0 in (2e-2,7e-3,2e-3) for T,p1 in [run(a,q0)]],' model c^(2/3)=%.3f'%c**(2/3))
