"""As rank.py, but only the component of the acceleration along the line of sight (radial velocity) is known.
Rotations about the line of sight can never be seen, so at most unknowns - 1 in space."""
from rank import run
from multiprocessing import Pool
J=[(b,k) for b,ks in((2,(6,8,10,12)),(3,(12,13,14,15,16,18)),(4,(20,21,22,23))) for k in ks]
def f(j):return j,run(3,j[1],j[0],3,[2])
if __name__=='__main__':
    with Pool(14) as p:
        for (b,k),(n,r) in p.map(f,J,chunksize=1):print('bodies',b,'unknowns',n,'line-of-sight derivatives',k,'rank',r)
