import sys; sys.path.insert(0,'.')
import numpy as np
from meln import params
from meln2 import harm, lead
from scipy.optimize import brentq
# (a) unequal masses: position of the zero of L^[1] vs eta_bad (p.21)
for ms in ((1.,2.,1.),(1.,3.,2.)):
    p=params(*ms); L0=1.0
    N3P=-p['N3']    # paper's sign convention N3 ~ (m1-m0): V2=-N3*nut*rho^3/(8 r^4)(...)
    for G in (20.,60.):
        f=lambda x: harm(p,L0,G,x+0j if x>=0 else abs(x)*np.exp(1j*np.pi),1)[0].real
        s=N3P/(24*np.sqrt(2)*p['N2'])*L0**2.5*G**-2
        x=np.linspace(-6*abs(s),6*abs(s),25); v=[f(t) for t in x]
        z=[brentq(f,x[i],x[i+1]) for i in range(24) if v[i]*v[i+1]<0]
        print(ms,'G0',G,'zero of L1 at eta0=',z,' eta_bad(p.21)=',s,' ratio',[zz/s for zz in z])
# (b) dependence on L0 : ratio num/(paper bracket) = 4 (nu/L0^3)^{3/2}
p=params(1.,1.,1.)
for L0 in (0.5,0.7071,1.0,2.0):
    G0=60.*L0; eta=0.01*G0**-1.5
    v=harm(p,L0,G0,eta,1)[0]; br=-0.75*np.sqrt(np.pi)*p['nut']*p['N2']*L0**3.5*G0**1.5*eta
    print('L0',L0,'num/bracket',(v/br).real,' 4(nu/L0^3)^1.5=',4*(p['nu']/L0**3)**1.5)
# (c) second harmonic relative size on A at |eta0| G0^{3/2}=0.1 (equal masses, L0^3=nu)
L0=p['nu']**(1/3)
for G0 in (3.,4.,5.,6.,8.):
    eta=0.1*G0**-1.5
    v1,e,w=harm(p,L0,G0,eta,1); v2,_,_=harm(p,L0,G0,eta,2)
    print('G0',G0,'e=%.4f'%e,'|L1|=%.3e'%(abs(v1)*np.exp(-w/3)),'|L2|=%.3e'%(abs(v2)*np.exp(-2*w/3)),'2|L2|/|L1|=%.3e'%(2*abs(v2)/abs(v1)*np.exp(-w/3)))
