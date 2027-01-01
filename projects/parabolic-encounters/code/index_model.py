# Model: C^2, Lambda=|z|^2/2=K (n=1), z=q+ip. Random L of weights 1 and (tiny) 2, generic zeros on S^3/S^1=CP^1.
# Theorem predicts  #capture - #escape = (1/2pi) dArea/dLambda = 1, and mean dK = -2n{u,v} at zeros of the first harmonic.
import numpy as np
from scipy.optimize import root
M=[(0,0,1,0),(0,0,0,1),(1,0,2,0),(1,0,1,1),(1,0,0,2),(0,1,2,0),(0,1,1,1),(0,1,0,2)]  # z1^a z2^b zb1^c zb2^d, weight c+d-a-b=1
def f1(C,z,w): return sum(c*z[0]**a*z[1]**b*w[0]**d*w[1]**e for c,(a,b,d,e) in zip(C,M))
def dzb(C,z):   # dL/dzbar for L=Re f1  (f1 polynomial in z,zbar)
    w=z.conj(); fz=[0,0]; fw=[0,0]
    for c,(a,b,d,e) in zip(C,M):
        fz[0]=fz[0]+(c*a*z[0]**max(a-1,0)*z[1]**b*w[0]**d*w[1]**e); fz[1]=fz[1]+(c*b*z[0]**a*z[1]**max(b-1,0)*w[0]**d*w[1]**e)
        fw[0]=fw[0]+(c*d*z[0]**a*z[1]**b*w[0]**max(d-1,0)*w[1]**e); fw[1]=fw[1]+(c*e*z[0]**a*z[1]**b*w[0]**d*w[1]**max(e-1,0))
    return .5*np.array([fw[0]+np.conj(fz[0]),fw[1]+np.conj(fz[1])])
def flow(C,z,n=20):      # qdot=L_p, pdot=-L_q  ->  zdot=-2i dL/dzbar
    h=1/n; g=lambda y:-2j*dzb(C,y)
    for _ in range(n):
        a=g(z); b=g(z+h/2*a); c=g(z+h/2*b); d=g(z+h*c); z=z+h/6*(a+2*b+2*c+d)
    return z
th=2*np.pi*np.arange(16)/16; rng=np.random.default_rng(1); tot={}; err=[]
def pt(x,chart):   # reduced Darboux chart: one coordinate (x,y), the other real positive, |z|^2=2
    a=x[0]+1j*x[1]; b=np.sqrt(max(2-abs(a)**2,1e-12)); return np.array([a,b]) if chart==0 else np.array([b,a])
for trial in range(40):
    C=(rng.normal(size=8)+1j*rng.normal(size=8)); dl=2e-3
    Z=[]
    for ch in(0,1):
        F=lambda x:(lambda v:[v.real,v.imag])(f1(C,pt(x,ch),pt(x,ch).conj()))
        for _ in range(60):
            s=root(F,rng.uniform(-1,1,2),tol=1e-13)
            if s.success and np.hypot(*s.x)<=1.0001 and np.hypot(*F(s.x))<1e-10:
                z=pt(s.x,ch)
                if all(abs(abs(np.vdot(z,y))-2)>1e-6 for y,_,_ in Z): Z.append((z,ch,s.x))
    count=0
    for z,ch,x in Z:
        h=1e-5; F=lambda x:f1(C,pt(x,ch),pt(x,ch).conj()); a=(F(x+[h,0])-F(x-[h,0]))/(2*h); b=(F(x+[0,h])-F(x-[0,h]))/(2*h)
        # L = Re f1 = L1 e^{il}+cc, L1=f1/2
        br=(a.real*b.imag-a.imag*b.real)/4*dl**2
        y=flow(C*dl,np.exp(-1j*th)*z[:,None]); mean=np.mean((abs(y)**2).sum(0)/2-1); err.append(abs(mean/(-2*br)-1)); count+=np.sign(mean)
    tot[(len(Z),int(count))]=tot.get((len(Z),int(count)),0)+1
print("(number of zeros, capture-escape): frequency",tot); print("relative error of mean formula: median %.1e max %.1e"%(np.median(err),max(err)))
