import sys; sys.path.insert(0,'.')
import numpy as np
from meln import params
from meln2 import harm
p=params(1.,1.,1.); 
for L0 in (p['nu']**(1/3),.7071):
  for G0 in (5.,10.,20.,40.,80.):
    out=[]
    for r in (.1,.2):
        v=[abs(harm(p,L0,G0,r*G0**-1.5*np.exp(1j*g),1)[0]) for g in (0,np.pi/2)]
        out.append((v[0]-v[1])/(v[0]+v[1]))
    print('L0=%.3f G0=%g  rel. cos2g coefficient at rho=.1,.2:'%(L0,G0),['%.3e'%x for x in out],' kappa=(diff)/(.03) * G0 =',(out[1]-out[0])/.03*G0,' const part*G0^3=',(4*out[0]-out[1])/3*G0**3)
