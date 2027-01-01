from hearlib import *
for name,cf in(("1+.5cos+.3sin2",lambda t:1+.5*np.cos(t)+.3*np.sin(2*t)),("Kepler e=.3",ecc(.3)),("Kepler e=.6",ecc(.6))):
    co=V(cf,cf(T).mean(),96); print(f"{name}: mean V^2 = {(ev(co,T)**2).mean():.7f}   2 mean c^-1/2 = {2*(cf(T)**-.5).mean():.7f}")
K=6; true=np.array([1,.5,0,0,.3,.1,0,0,-.05,0,0,0,0]); tgt=V(lambda t:ev(true,t),1.)[:2*K+1]; x=np.zeros(2*K+1); x[0]=.8
for it in range(9):
    f=V(lambda t:ev(x,t),x[0])[:2*K+1]-tgt; print("Newton",it,"residual %.1e"%abs(f).max(),"error in c %.1e"%abs(x-true).max())
    if abs(f).max()<1e-8: break
    J=np.array([(V(lambda t,y=x+1e-5*np.eye(2*K+1)[j]:ev(y,t),x[0])[:2*K+1]-tgt-f)/1e-5 for j in range(2*K+1)]).T; dx=np.linalg.solve(J,f); st=1.
    while ev(x-st*dx,T).min()<.05: st/=2
    x=x-st*dx
