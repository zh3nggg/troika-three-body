"""Coplanar systems seen from the side: exact rank of the line-of-sight velocity at coplanar states in space, and among coplanar states."""
import random
import rank
p=rank.p
def run(bodies,K,seed):
    """Plane motion, unknowns: masses, plane states (gauge: rotation in the plane allowed), sin i = s. Observed: s * y-acceleration."""
    N,r=rank.run(2,K,bodies,seed,[1]);return N,r
if __name__=='__main__':
    # s*y: with s known the map has rank r on N unknowns. The factor s adds one unknown and one tangent, the observed function itself.
    for b in(2,3,4,5):
        N=5*b-4;K=N+3
        print('bodies',b,'plane unknowns',N,'plus sin i; rank with sin i known:',run(b,K,1)[1])
