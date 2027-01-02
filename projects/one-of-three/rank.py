"""Exact rank over a prime field: derivative of the first k derivatives of the acceleration of body 0
with respect to masses and relative states of a three-body system. Full rank at one point = generic local determinacy."""
import random
p=(1<<61)-1;inv=lambda a:pow(a,p-2,p)
def sq(a):  # square root mod p, p=3 mod 4
    r=pow(a,(p+1)//4,p);return r if r*r%p==a%p else None
class D:  # dual number with n tangents, mod p
    __slots__='a','d'
    def __init__(s,a,d):s.a=a%p;s.d=d
    def __add__(s,o):return D(s.a+o.a,[(x+y)%p for x,y in zip(s.d,o.d)])
    def __sub__(s,o):return D(s.a-o.a,[(x-y)%p for x,y in zip(s.d,o.d)])
    def __mul__(s,o):
        if isinstance(o,int):return D(s.a*o,[x*o%p for x in s.d])
        return D(s.a*o.a,[(x*o.a+s.a*y)%p for x,y in zip(s.d,o.d)])
def run(dim,K,bodies,seed,comps=None):
    comps=range(dim) if comps is None else comps
    random.seed(seed);n=bodies-1;N=bodies+2*dim*n
    def var(i,v):return D(v,[int(i==j) for j in range(N)])
    while 1:
        vals=[random.randrange(1,p) for _ in range(N)]
        X=[[0]*dim]+[vals[bodies+dim*i:bodies+dim*(i+1)] for i in range(n)]
        r={(i,j):sq(sum((a-b)**2 for a,b in zip(X[i],X[j]))%p) for i in range(bodies) for j in range(i)}
        if all(r.values()):break
    z=lambda:D(0,[0]*N);m=[var(i,vals[i]) for i in range(bodies)]
    x=[[[z()] for _ in range(dim)]]+[[[var(bodies+dim*i+c,X[i+1][c])] for c in range(dim)] for i in range(n)]
    for c in range(dim):x[0][c].append(z())
    for i in range(n):
        for c in range(dim):x[i+1][c].append(var(bodies+dim*n+dim*i+c,vals[bodies+dim*n+dim*i+c]))
    S={k:[] for k in r};U={k:[] for k in r}
    def conv(f,g,k):
        t=z()
        for i in range(k+1):t=t+f[i]*g[k-i]
        return t
    rows=[]
    for k in range(K):
        acc=[[z() for _ in range(dim)] for _ in range(bodies)]
        for (i,j) in r:
            d=[[a-b for a,b in zip(x[i][c],x[j][c])] for c in range(dim)];s=z()
            for c in range(dim):s=s+conv(d[c],d[c],k)
            S[i,j].append(s);u=U[i,j];s0=S[i,j][0].a
            if k==0:
                u0=inv(pow(r[i,j],3,p));u.append(D(u0,[u0*inv(s0)%p*(p-3)%p*inv(2)%p*y%p for y in s.d]))
            else:                      # u=s^(-3/2):  s u' = -3/2 s' u
                t=z()
                for l in range(1,k+1):t=t+S[i,j][l]*u[k-l]*((-3*inv(2)*l-(k-l))%p)
                is0=D(inv(s0),[(-y*inv(s0)**2)%p for y in S[i,j][0].d]);u.append(t*is0*inv(k))
            for c in range(dim):
                f=conv(d[c],U[i,j],k);acc[i][c]=acc[i][c]-m[j]*f;acc[j][c]=acc[j][c]+m[i]*f
        rows+=[acc[0][c].d for c in comps]
        for b in range(bodies):
            for c in range(dim):x[b][c].append(acc[b][c]*inv((k+1)*(k+2)))
    M=[r_[:] for r_ in rows];rk=0
    for c in range(N):
        q=next((i for i in range(rk,len(M)) if M[i][c]),None)
        if q is None:continue
        M[rk],M[q]=M[q],M[rk];iv=inv(M[rk][c])
        for i in range(rk+1,len(M)):
            if M[i][c]:
                f=M[i][c]*iv%p;M[i]=[(a-f*b)%p for a,b in zip(M[i],M[rk])]
        rk+=1
    return N,rk
if __name__=='__main__':
    for dim in(2,3):
        for b in(2,3,4):print('dim',dim,'bodies',b,'unknowns',b+2*dim*(b-1),'rank for k derivatives of acceleration:',[(k,run(dim,k,b,1)[1]) for k in range(3,12 if b<4 else 11)])
