"""Checks for model-with-portal.md: Theta preserves |z| and {G>0}; the f^2 identity; stretching of arcs on z=0."""
import numpy as np
rng=np.random.default_rng(2); rho=.8; eps=.1
def tau(s,d,z): return s,d+rho**2/2+rho*(np.exp(-1j*s)*z).real,z+rho*np.exp(1j*s)
def theta(s,d,z,n=40):
    def g(s,d,z):
        G=d-abs(z)**2/2; h=2*eps*G*np.cos(s)            # eta=G^2, chi=1
        return h,eps*G**2*np.sin(s),1j*h*z              # ds=H_d, dd=-H_s, dz=-2i dH/dzbar
    h=1/n
    for _ in range(n):
        a=g(s,d,z);b=g(*(u+h/2*v for u,v in zip((s,d,z),a)));c=g(*(u+h/2*v for u,v in zip((s,d,z),b)));e=g(*(u+h*v for u,v in zip((s,d,z),c)))
        s,d,z=(u+h/6*(p+2*q+2*r+t) for u,p,q,r,t in zip((s,d,z),a,b,c,e))
    return s,d,z
N=10000; s=rng.uniform(0,2*np.pi,N); z=.1*np.sqrt(rng.uniform(size=N))*np.exp(1j*rng.uniform(0,6.3,N)); d=abs(z)**2/2+rng.uniform(1e-4,.02,N)
S,D,Z=theta(s,d,z); print("|z| defect",abs(abs(Z)-abs(z)).max()," least G after kick",(D-abs(Z)**2/2).min())
h=1e-5
def vec(v): a,b,c=theta(v[0],v[1],v[2]+1j*v[3]); return np.array([a,b,c.real,c.imag])
J=np.zeros((4,4)); J[0,1]=J[2,3]=1; J-=J.T; m=0
for _ in range(50):
    v=np.array([rng.uniform(0,6),.05,*rng.normal(size=2)*.1]); Dm=np.array([(vec(v+h*e)-vec(v-h*e))/(2*h) for e in np.eye(4)]).T; m=max(m,abs(Dm.T@J@Dm-J).max())
print("Theta symplectic defect",m)
a=tau(s,d,z); b=tau(a[0]+np.pi,a[1],a[2]); print("identity defect",max(abs(b[0]-s-np.pi).max(),abs(b[1]-d).max(),abs(b[2]-z).max()))
print(" level d   image length / needed L d^{5/2}, L=20")
for d0 in (1e-4,1e-6,1e-8):  # below this the phases lose double precision
    L=20; dd=d0+np.linspace(0,L*d0**2.5,20001); ph=(np.pi+dd**-1.5)%(2*np.pi)
    lo=(ph>np.pi+np.pi/6)&(ph<np.pi+np.pi/3); i=np.flatnonzero(lo); i=i[:np.argmax(np.diff(i)>1)+1] if (np.diff(i)>1).any() else i
    drop=-eps*d0**2*np.sin(ph[i]); print("%.0e"%d0,(drop.max()-drop.min())/(L*d0**2.5)," least drop/(eps d^2)",drop.min()/(eps*d0**2))
