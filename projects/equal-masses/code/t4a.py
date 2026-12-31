import sys; sys.path.insert(0,'.')
import numpy as np, time, numba as nb
nb.set_num_threads(8)
from meln import params
from meln2 import harm
from nbody import A,B
from nbody2 import scan
# --- (1) exact identity C_alpha = -i d_xi0 L for the full potential, harmonics q=0 and q=1 (contour as in Lemma A.1)
def pieces(p,L0,G0,eta,xi,q,nS=64,nx=4001,delta=1.6):
    """returns L^[q] and C_alpha^[q] (independent eta,xi) scaled by exp(|q|w/3); P1=+G0^3 W"""
    w=p['nu']*G0**3/L0**3
    if q==0:
        x=np.sinh(np.linspace(-9,9,nx)); tau=x+0.3j; dt=np.gradient(x)
    else:
        cc=1-delta/np.sqrt(q*w); xm=9/np.sqrt(q*w*cc); x=np.linspace(-xm,xm,nx); tau=x+1j*cc; dt=np.full(nx,x[1]-x[0])
    s=(tau**3/3+tau)/2; ds=(tau**2+1)/2; rh=ds.copy(); yh=2*tau/(tau**2+1); ep=(tau+1j)/(tau-1j); php=-1/rh**2
    S=2*np.pi*np.arange(nS)/nS; eS=np.exp(1j*S)[None,:]
    def W(lamshift_eta_xi):  # W as function of (E-type angle) with eta e^{i phi}=H, xi e^{-i phi}=X, r ; fourier coefficient in gamma
        H,X,r=lamshift_eta_xi
        I=H*X; Ec=np.sqrt(2*L0-I)/L0; e2=I*Ec**2; a2=(1+np.sqrt(1-e2))/2
        # rho e^{i(theta)}: L0^2( a2 eS - Ec*H + (Ec H)^2/(4 a2)/eS ), eS=e^{i(E+phi)}
        zz=L0**2*(a2*eS-Ec*H+(Ec*H)**2/(4*a2)/eS)/r; zb=L0**2*(a2/eS-Ec*X+(Ec*X)**2/(4*a2)*eS)/r
        A_=p['m0']*(((1+p['s0']*zz)*(1+p['s0']*zb))**-.5-1)+p['m1']*(((1-p['s1']*zz)*(1-p['s1']*zb))**-.5-1)
        ecosE=.5*Ec*(X*eS+H/eS); esinE=.5/1j*Ec*(X*eS-H/eS)
        lam=1j*0  # lambda = S - esinE
        return (p['nut']*A_/r*eS**(-q)*np.exp(1j*q*esinE)*(1-ecosE)).mean(axis=1)   # coefficient of e^{i q lambda}
    c=lambda v:v[:,None]
    H=eta*ep; X=xi/ep; r=G0**2*rh; base=lambda H,X,r:W((c(H),c(X),c(r)))
    d=1e-4
    V=base(H,X,r); sc=1.0
    dH=(base(H*(1+d*1j),X,r)-base(H*(1-d*1j),X,r))/(2j*d*H) if abs(eta)>0 else None
    dX=(base(H,X+d*xi/ep,r)-base(H,X-d*xi/ep,r))/(2*d*xi/ep)
    dr=(base(H,X,r*(1+d))-base(H,X,r*(1-d)))/(2*d*r)
    osc=np.exp(1j*q*w*s+abs(q)*w/3)*ep**q*ds*dt*G0**3
    L=np.sum(V*osc)
    Gam=1j*q*V; D=Gam+1j*H*dH-1j*X*dX; R=G0**2*dr
    # C_alpha = int[-i d_beta P1 + eta( (3i/G0) s phi' D - (i/G0)(2 rh - 3 s yh) R )]
    C=np.sum((-1j*dX/ep+eta*(3j/G0*s*php*D-1j/G0*(2*rh-3*s*yh)*R))*osc)
    return L,C,w
p=params(1.,1.,1.)
for ms in ((1.,1.,1.),(1.,2.,.7)):
    p=params(*ms); L0=.7
    for q,G,eta in ((0,5.,.15+.1j),(0,12.,.05-.02j),(1,5.,.02+.01j),(1,9.,.01j+.004)):
        xi=np.conj(eta); h=1e-4*abs(eta); Th=G-abs(eta)**2
        def LL(x):
            G0=Th+eta*x; L,_,w=pieces(p,L0,G0,eta,x,q); return L*np.exp(-abs(q)*(w-p['nu']*G**3/L0**3)/3)
        num=-1j*(LL(xi+h)-LL(xi-h))/(2*h); _,C,_=pieces(p,L0,G,eta,xi,q)
        print('identity',ms,'q',q,'G0',G,'C=',C,' -i dL/dxi=',num,' rel.err %.1e'%(abs(C-num)/abs(num)))
# --- angle dependence of the first harmonic, equal masses: 3-body vs Melnikov
p=params(1.,1.,1.); m0=m1=m2=1.; a=1.; P=2*np.pi/np.sqrt(2); spp=100; h=P/spp; nwin=8*spp; R0=300.; M=3.
L0=np.sqrt(p['mu1']); Esc=p['mu2']*4
t0=time.time()
for rp in (6.,8.):
  for e in (.05,.1,.2):
    D0=np.sqrt(R0/rp-1); ntot=int(2*np.sqrt(2*rp**3/M)*(D0+D0**3/3)/h); G0=np.sqrt(2*p['mu2']*2*rp)
    gs=np.arange(8)*np.pi/8; amp=[];ml=[]
    for g in gs:
        dd,_,_=scan(rp,R0,a,e,g,m0,m1,m2,16,h,nwin,ntot,A,B); amp.append(abs(np.fft.fft(dd)[1]/16))
        ml.append(abs(harm(p,L0,G0,np.sqrt(L0*(1-np.sqrt(1-e*e)))*np.exp(1j*g),1)[0]))
    f=lambda v:np.fft.fft(np.array(v)/np.mean(v))/8
    print(f'rp={rp} e={e} rel. cos/sin(2g) coefficient of |h1|: 3body {2*f(amp)[1]:.3e} Melnikov {2*f(ml)[1]:.3e}  /e^2: {2*abs(f(amp)[1])/e**2:.3f} {2*abs(f(ml)[1])/e**2:.3f} t={time.time()-t0:.0f}',flush=True)
