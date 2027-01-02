"""Key step of the proof. Given r1,r2 (complex, generic) solve
   m1' r1' + m2' r2' = k (m1 r1 + m2 r2) + a,   m1' F(r1') + m2' F(r2') = m1 F(r1) + m2 F(r2),  F(r)=r/(r.r)^(3/2)
with r1.r1 = eps^2 -> 0. Lists all branches found, their size exponent, and checks alpha = alpha0 (1 - 3/2 eps D)."""
import numpy as np
rng=np.random.default_rng(5);dot=lambda a,b:(a*b).sum(-1)
m1,m2,M1,M2,k=.7,1.3,.9,1.1,.8
cn=lambda:rng.normal(size=3)+1j*rng.normal(size=3)
n=cn();n[2]=1j*np.sqrt(n[0]**2+n[1]**2);w=cn();w=w/(2*dot(n,w));w=w-dot(w,w)*n   # n.n=0, 2n.w=1, w.w=0
r2=cn();a=cn()
def setup(e):
    r1=n+e*e*w;assert abs(dot(r1,r1)-e*e)<1e-12
    xi=r1+e**3*(m2/m1)*r2*dot(r2,r2)**-1.5;B=k*(m1*r1+m2*r2)+a
    return r1,xi,B
# unknowns al,be with r1'=al xi+be B, r2'=-(M1/M2) al xi+(1-M1 be)/M2 B ; R1,R2 = distances (signs free)
def eqs(u,e):
    al,be,R1,R2=u;r1,xi,B=setup(e);x=dot(xi,xi);y=dot(xi,B);z=dot(B,B);a2=-M1/M2*al;b2=(1-M1*be)/M2
    return np.array([R1**2-(al*al*x+2*al*be*y+be*be*z),R2**2-(a2*a2*x+2*a2*b2*y+b2*b2*z),
      M1*al*(R2**3-R1**3)*e**3-m1*R1**3*R2**3, M1*be*R2**3+M2*b2*R1**3])
def newton(u,e):
    for _ in range(80):
        f=eqs(u,e);J=np.empty((4,4),complex)
        for i in range(4):
            h=1e-7*(abs(u[i])+1e-9);d=np.zeros(4,complex);d[i]=h;J[:,i]=(eqs(u+d,e)-eqs(u-d,e))/(2*h)
        try:s=np.linalg.solve(J,f)
        except np.linalg.LinAlgError:return None
        t=1.
        u=u-t*s
        if not np.isfinite(u).all() or np.abs(u).max()>1e12:return None
        if (np.abs(s)<1e-11*(np.abs(u)+1e-30)).all():return u
    return None
def branches(e,N):
    S=[]
    for _ in range(N):
        u=np.exp(rng.uniform(-5,5,4)*abs(np.log(e))/5)*np.exp(2j*np.pi*rng.random(4));u=newton(u,e)
        if u is None or min(abs(u[2]),abs(u[3]))<1e-9:continue
        if all(np.abs(u-v).max()>1e-5*np.abs(v).max()+1e-9 for v in S):S.append(u)
    return S
e=.02;S=branches(e,6000);print('branches found at eps=.02:',len(S))
def follow(u,e0,e1,st):
    for s in range(1,st+1):
        e=e0*(e1/e0)**(s/st);u=newton(u,e)
        if u is None:return None
    return u
for u in sorted(S,key=lambda u:abs(u[0])):
    v=follow(u,e,e/8,40)
    if v is None:print('lost',np.abs(u));continue
    v2=follow(v,e/8,e/64,40)
    if v2 is None:print('lost',np.abs(v));continue
    ex=np.log(np.abs(v2)/np.abs(v))/np.log(1/8)
    size=lambda u,e:max(abs(u[0]),abs(u[1]));line='exponents al %.2f be %.2f R1 %.2f R2 %.2f'%tuple(ex)
    if abs(ex[0])<.1 and ex[2]>.5:
        e2=e/64;_,_,B=setup(e2);al0=v2[0];a0=min((s*np.sqrt(t*M1/m1+0j) for s in(1,-1) for t in(1,-1)),key=lambda z:abs(z-al0))
        D=(m2*dot(r2,r2)**-1.5*dot(n,r2)-v2[3]**-3*dot(n,B))/m1
        line+='  al0^2 m1/m1\' = %.4f  slope %.4f%+.4fi predicted %.4f%+.4fi'%((a0*a0*m1/M1).real,*(lambda z:(z.real,z.imag))((v2[0]/a0-1)/e2),*(lambda z:(z.real,z.imag))(-1.5*D))
    print(line)
