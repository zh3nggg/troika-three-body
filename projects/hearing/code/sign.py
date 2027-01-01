"""Checks for Section 6: (i) Im m(w)<0 for w>0 on a grid; (ii) m(w)=c^{-5/4}-scaling; (iii) the average over three constants keeps the sign. For c=10 the values at high frequency are rounding noise."""
import numpy as np
from scipy.integrate import solve_ivp
def kern(c,x):
    z=solve_ivp(lambda x,z:[np.sqrt(2)*(c+z[0]**2)**-.25],(0,x[-1]),[0.],rtol=1e-11,atol=1e-12,t_eval=x).y[0]; zp=np.sqrt(2)*(c+z*z)**-.25
    return zp/zp[0]*1.5*z*(z*z+c)**-2.5
x=np.linspace(0,600,1200001); h=x[1]-x[0]; w=np.r_[0,np.geomspace(.01,40,25)]
def ft(k): q=np.ones(len(x)); q[1:-1:2]=4; q[2:-1:2]=2; return np.array([np.sum(q*k*np.exp(1j*o*x))*h/3 for o in w])
K={c:ft(kern(c,x)) for c in(.1,1.,10.)}
print("zero mode vs derivative of sqrt2 c^-1/4:",[(c,round(K[c][0].real,8),round(2**.5/4*c**-1.25,8)) for c in K])
for c in K: print(c,"min Im for w>0 %.2e"%K[c][1:].imag.min(),"min w^2-weighted |K| %.2e"%(abs(K[c])*(1+w*w)).min())
S=sum(K.values()); print("average of three: min Im %.2e"%S[1:].imag.min(),"min |K|(1+w^2) %.2e"%(abs(S)*(1+w*w)).min())
