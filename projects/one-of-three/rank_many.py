"""Exact ranks for 5, 6, 7 bodies in space: full path of one body, and line-of-sight velocity only."""
from rank import run
from multiprocessing import Pool
J=[(b,c) for b in(5,6,7) for c in(0,1)]
def f(j):
    b,c=j;n=7*(b-1)+1
    return (b,'line of sight' if c else 'path',n,n-1 if c else n)+((n-1,run(3,n-1,b,7,[2])[1]) if c else ((n+2)//3+1,run(3,(n+2)//3+1,b,7)[1]))
if __name__=='__main__':
    with Pool(6) as p:
        for r in p.imap(f,J):print('bodies %d, %s: unknowns %d, possible %d, derivatives %d, rank %d'%r,flush=True)
