"""Melnikov potential (32) with exact perturbing potential; contour shift in tau AND in the inner anomaly (as in Lemma B.1)."""
import numpy as np
from meln import params
def harm(p,L0,G0,eta0,q,nS=64,nx=2001,delta=1.6,signH=+1):
    """L^[q]*exp(|q|w/3)."""
    a0=abs(eta0); arg=np.angle(eta0) if a0>0 else 0.0
    Gam=L0-a0*a0; e=a0*np.sqrt(2*L0-a0*a0)/L0
    aa=(np.sqrt(1+e)+np.sqrt(1-e))/2
    w=p['nu']*G0**3/L0**3
    if q==0:
        th=(np.arange(nx)+0.5)/nx*np.pi-np.pi/2
        tau=np.tan(th).astype(complex); dt=(np.pi/nx)/np.cos(th)**2
    else:
        cc=1-delta/np.sqrt(abs(q)*w); assert cc>0
        xm=9.0/np.sqrt(abs(q)*w*cc)
        x=np.linspace(-xm,xm,nx); tau=x+1j*cc*np.sign(q); dt=np.full(nx,x[1]-x[0])
    s=(tau**3/3+tau)/2; ds=(tau**2+1)/2
    rh=(tau**2+1)/2; eiph=(tau+1j)/(tau-1j)*np.exp(1j*arg)   # e^{i phi}
    r=G0**2*rh
    S=2*np.pi*np.arange(nS)/nS; eS=np.exp(1j*S)[None,:]
    ep=eiph[:,None]
    zz=L0**2*(aa**2*eS-e*ep+e*e/(4*aa**2)*ep**2/eS)/r[:,None]
    zb=L0**2*(aa**2/eS-e/ep+e*e/(4*aa**2)*eS/ep**2)/r[:,None]
    ecosE=(e/2)*(eS/ep+ep/eS); esinE=(e/2j)*(eS/ep-ep/eS)
    A=p['m0']*(((1+p['s0']*zz)*(1+p['s0']*zb))**-0.5-1)+p['m1']*(((1-p['s1']*zz)*(1-p['s1']*zb))**-0.5-1)
    W=p['nut']*A/r[:,None]
    # e^{-iq l}: l=E-esinE, E=S-phi
    kern=(eS/ep)**(-q)*np.exp(1j*q*esinE)*(1-ecosE)
    Vq=(W*kern).mean(axis=1)
    I=G0**3*Vq*np.exp(1j*q*(w*s-arg)+abs(q)*w/3)*ds
    return np.sum(I*dt),e,w
def lead(p,L0,G0,eta0):
    w=p['nu']*G0**3/L0**3
    return -3*np.sqrt(np.pi)*p['nut']*p['N2']*L0**3.5*w**1.5/G0**3*eta0
def paper_bracket(p,L0,G0,eta0):
    return p['nut']*(p['N3']/32*np.sqrt(np.pi/2)*L0**6*G0**-0.5-0.75*p['N2']*np.sqrt(np.pi)*L0**3.5*G0**1.5*eta0)
if __name__=='__main__':
    p=params(1.,1.,1.)
    L0=p['nu']**(1/3)
    print('convergence test:', [harm(p,L0,10.,0.1*10**-1.5,1,nS=n,nx=m,delta=d)[0] for n,m,d in ((32,1001,1.6),(64,2001,1.6),(64,2001,1.2),(128,4001,2.0))])
    print('EQUAL MASSES, L0^3=nu so that omega=G0^3.  R = L1_num/(eta0*lead coefficient)')
    for G0 in (3.,4.,6.,10.,20.,40.,80.,160.):
        row=[]
        for rr in (1e-6,1e-3,1e-2,0.1,0.2,0.3):
            eta=rr*G0**-1.5
            v,e,w=harm(p,L0,G0,eta,1)
            row.append((v/lead(p,L0,G0,eta)))
        print(f'G0={G0:6.1f} w/3={w/3:12.2f} R(rr=1e-6,1e-3,.01,.1,.2,.3)=',np.round(np.array(row).real,6),' max|Im|=%.1e'%np.max(np.abs(np.array(row).imag)))
    print('num / bracket of Prop 4.2 (with nu, not nut, in the exponent):')
    for G0 in (10.,40.,160.):
        eta=0.01*G0**-1.5
        v,e,w=harm(p,L0,G0,eta,1); print(G0,(v/paper_bracket(p,L0,G0,eta)).real)
    # direction of eta0 : complex phase
    G0=40.; 
    for ph in (0,1.,2.5): 
        eta=0.1*G0**-1.5*np.exp(1j*ph); v,_,_=harm(p,L0,G0,eta,1); print('phase check arg L1 - arg(-eta0) =',np.angle(v/(-eta)))
