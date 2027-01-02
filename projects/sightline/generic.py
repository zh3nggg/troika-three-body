"""Exact check modulo the prime 998244353 (which has sqrt(-1)) of genericity conditions 2 and 3 for a random pair of orbits.
The conditions say that certain polynomials in the orbital data are not zero. Nonzero modulo a prime implies not identically zero."""
import random
p=998244353;inv=lambda a:pow(a%p,p-2,p);I=pow(3,(p-1)//4,p);assert I*I%p==p-1
random.seed(1);R=lambda:random.randrange(2,p);dot=lambda u,v:sum(x*y for x,y in zip(u,v))%p
def orbit():
    a,b,c,d=[R() for _ in range(4)];s=inv(a*a+b*b+c*c+d*d);v=R();q=inv(1+v*v)
    P=[(a*a+b*b-c*c-d*d)*s%p,2*(b*c+a*d)*s%p,2*(b*d-a*c)*s%p];Q=[2*(b*c-a*d)*s%p,(a*a-b*b+c*c-d*d)*s%p,2*(c*d+a*b)*s%p]
    assert dot(P,P)==1 and dot(Q,Q)==1 and dot(P,Q)==0
    s=R();return s*s%p,(1-v*v)*q%p,2*v*q%p,P,Q,inv(s**3)        # a, e, beta=sqrt(1-e^2), p, q, n with n^2 a^3=1
def trim(f):
    while f and f[-1]%p==0:f=f[:-1]
    return f
def gcd(f,g):
    f,g=trim(f),trim(g)
    while g:
        k=inv(g[-1])
        while len(f)>=len(g):c=f[-1]*k%p;s=len(f)-len(g);f=trim([(x-(c*g[i-s] if i>=s else 0))%p for i,x in enumerate(f)])
        f,g=g,f
    return f
h=inv(2);o1,o2=orbit(),orbit();(a1,e1,b1,p1,q1,n1),(a2,e2,b2,p2,q2,n2)=o1,o2
def pos(o,c,s):a,e,b,P,Q,_=o;return [a*((c-e)*x+b*s*y)%p for x,y in zip(P,Q)]
x=R();c,s=(x+inv(x))*h%p,(x-inv(x))*h*inv(I)%p;r1=pos(o1,c,s);rho2=dot(r1,r1);assert rho2==(a1*(1-e1*c))**2%p
# x2^2 D as a polynomial of degree 4 in x2: D=rho1^2+a2^2(1-e2 c2)^2-2 a2[(c2-e2) r1.p2+b2 s2 r1.q2]
A,B=dot(r1,p2),dot(r1,q2);f=[0]*5
for k,co in((0,a2*a2*e2*e2*h*h),(4,a2*a2*e2*e2*h*h),(2,rho2+a2*a2+a2*a2*e2*e2*h+2*a2*e2*A),(3,-a2*a2*e2-a2*A-a2*b2*B*inv(I)),(1,-a2*a2*e2-a2*A+a2*b2*B*inv(I))):f[k]=(f[k]+co)%p
y=R();cy,sy=(y+inv(y))*h%p,(y-inv(y))*h*inv(I)%p;r2=pos(o2,cy,sy);d=[(u-v)%p for u,v in zip(r1,r2)];assert sum(t*y**i for i,t in enumerate(f))%p==y*y*dot(d,d)%p
print('condition 2, no multiple factors:',len(gcd(f,[i*t%p for i,t in enumerate(f)][1:]))==1)
print('condition 2, r1.r2 at rho1=rho2=0:',all(dot(pos(o1,inv(e1),u*I*b1*inv(e1)),pos(o2,inv(e2),v*I*b2*inv(e2))) for u in(1,-1) for v in(1,-1)))
w=lambda o,u:[o[0]*(P-u*I*o[2]*Q)%p for P,Q in zip(o[3],o[4])]
def c3(u,v):z=u*v*e1*n2*inv(e2*n1);d=[(a-z*b)%p for a,b in zip(w(o1,u),w(o2,v))];return dot(d,d)
assert all(o[5]**2*o[0]**3%p==1 for o in(o1,o2))
print('condition 3:',all(c3(u,v) for u in(1,-1) for v in(1,-1)))
