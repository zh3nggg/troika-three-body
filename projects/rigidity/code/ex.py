import mpmath as mp, random
mp.mp.dps=25; e=mp.mpf('0.3')
psi=lambda t,z: z+e*mp.cos(t)*z*(1+z*z)**(-2.5)
w=lambda t,z: e*mp.sin(t)*z*(1+z*z)**(-2.5)/(1+e*mp.cos(t)*(1-4*z*z)*(1+z*z)**(-3.5))
S0z=lambda x: mp.sqrt(2)*(1+x*x)**(-.25)
Sz=lambda t,z: S0z(psi(t,z))*mp.diff(lambda x:psi(t,x),z)+w(t,z)
V=lambda t,z: -mp.quad(lambda x: mp.diff(lambda s:w(s,x),t),[z,z+1,z+5,z+50,mp.inf])+w(t,z)**2/2+mp.diff(lambda x:psi(t,x),z)**2/mp.sqrt(1+psi(t,z)**2)
for t,z in ((.7,.4),(2.,-1.3),(4.,2.5)):
    # along z'=S_z the force must equal V_z
    acc=mp.diff(lambda s:Sz(s,z),t)+Sz(t,z)*mp.diff(lambda x:Sz(t,x),z)
    print(mp.nstr(acc-mp.diff(lambda x:V(t,x),z,h=1e-6),5), mp.nstr(V(t,z)-V(t,-z),5), mp.nstr(Sz(t,z),5))
