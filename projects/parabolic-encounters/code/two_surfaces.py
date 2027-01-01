# W+ = {Lambda o phi = 1} as a graph Lambda = 1 + F(l,w) over the unperturbed level in C^2.
# Claim: mean_l F(.,w) = 2 sum_{k>=1} {Re F_k, Im F_k}/k + O(d^3) at EVERY w, with no Lambda-derivative term.
import numpy as np
rng=np.random.default_rng(3); n=32; l=2*np.pi*np.arange(n)/n
M=[(a,b,c,d) for a in range(3) for b in range(3) for c in range(3) for d in range(3) if 2<=a+b+c+d<=3]
def grad(C,z):
    w=z.conj(); P=lambda x,k:x**k; g=[0,0]
    for c,(a,b,d,e) in zip(C,M):
        fz=[c*a*P(z[0],max(a-1,0))*P(z[1],b)*P(w[0],d)*P(w[1],e), c*b*P(z[0],a)*P(z[1],max(b-1,0))*P(w[0],d)*P(w[1],e)]
        fw=[c*d*P(z[0],a)*P(z[1],b)*P(w[0],max(d-1,0))*P(w[1],e), c*e*P(z[0],a)*P(z[1],b)*P(w[0],d)*P(w[1],max(e-1,0))]
        for i in(0,1): g[i]=g[i]+.5*(fw[i]+np.conj(fz[i]))
    return np.array(g)
def Lam(C,z,m=12):
    h=1/m; g=lambda y:-2j*grad(C,y)
    for _ in range(m):
        a=g(z); b=g(z+h/2*a); c=g(z+h/2*b); d=g(z+h*c); z=z+h/6*(a+2*b+2*c+d)
    return (abs(z)**2).sum(0)/2
def graph(C,w):
    F=np.zeros(n); G=lambda F:Lam(C,np.exp(-1j*l)*np.array([w+0*F,np.sqrt(2*(1+F)-abs(w)**2)]))-1
    for _ in range(7):
        g=G(F); F=F-g/((G(F+1e-6)-g)/1e-6)
    return F
for trial in range(4):
    C0=rng.normal(size=len(M))+1j*rng.normal(size=len(M)); w=complex(*rng.uniform(-.7,.7,2)); r=[]
    for d in(4e-4,2e-4,1e-4):
        h=1e-4; c=lambda x:np.fft.fft(graph(d*C0,x))/n; a0=c(w); ax=(c(w+h)-c(w-h))/(2*h); ay=(c(w+1j*h)-c(w-1j*h))/(2*h); k=np.arange(1,n//2)
        pred=2*np.sum((ax.real[k]*ay.imag[k]-ax.imag[k]*ay.real[k])/k); r.append((a0[0].real,pred,(a0[0].real-pred)/d**3))
    print("d=4e-4,2e-4,1e-4:"," | ".join(f"mean {m:+.3e} pred {p:+.3e} err/d^3 {e:+.0f}" for m,p,e in r))
