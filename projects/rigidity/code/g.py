import mpmath as mp
mp.mp.dps=30
T0=mp.beta(mp.mpf(1)/2,mp.mpf(5)/4)/(2*mp.sqrt(2)); print("T0",T0)
# z as variable: s(z); g=int (1+z^2)^{-3/2} e^{iws} ds ; p^3 ds = (1+z^2)^{-5/4}dz/sqrt2
def s(z): return z*mp.hyp2f1(-0.25,0.5,1.5,-z*z)/mp.sqrt(2)
def ghat_direct(w):
    # rotate contour in z: go from 0 along ray? use z=x real with oscillation, change to s via quadosc-free: integrate on ray z=x e^{i a}
    e=mp.expjpi(mp.mpf(1)/6)
    f=lambda x:(1+(x*e)**2)**(-mp.mpf(5)/4)/mp.sqrt(2)*e*mp.exp(1j*w*s(x*e))
    return 2*mp.re(mp.quad(f,[0,.5,1,2,4,8,16,40]))   # tail decays
g0=mp.quad(lambda x:(1+x*x)**(-mp.mpf(5)/4),[0,1,10,mp.inf])*2/mp.sqrt(2)
print("g0",g0)
# laplace repr: right side of cut
from mpmath import odefun
def Phi_int(w):
    # param by z along curve: solve dz/dtau=i sqrt2 w^{-1/4}; use y=tau^{1/5}... start from local expansion
    pass
K=[0.1,0.5,1,2,3,5,8,12,20,40]
for w in K:
    g=ghat_direct(mp.mpf(w)); print(w,mp.nstr(g,12),mp.nstr(g*mp.exp(w*T0),10),mp.nstr(g*mp.exp(w*T0)/mp.mpf(w)**.2,10))
# asymptotic constant: s-iT0 = (4/5)(2i)^{1/4}(z-i)^{5/4}/sqrt2 ; w=2i(z-i)=C (i tau)^{4/5}
C=(2j)*((5/mp.mpf(4))*mp.sqrt(2)/mp.root(mp.mpc(0,2),4))**(mp.mpf(4)/5)
c3=C**(-1.5)*mp.exp(1j*mp.pi/2*(-mp.mpf(6)/5))
print("arg w start",mp.arg(C*mp.exp(1j*mp.pi/2*0.8))*180/mp.pi, "Phi coeff",c3, "const",-2*mp.gamma(-mp.mpf(1)/5)*mp.im(c3))
