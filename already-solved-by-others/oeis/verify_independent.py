"""Independent checks for A400778.
(1) Brute force straight from the definition: geometric ray tracing on the n x k board for every
    mirror placement (no pairings, no transfer matrix).
(2) Comparison of transfer-matrix values T(n,k), n<=6, with the OEIS b-file (antidiagonals 1..16).
"""
import sys, itertools
from prove_rows import load, exact_matvec

def brute(n,k):
    # squares (r,c), 0<=r<n, 0<=c<k, unit squares; side midpoints have half-integer coordinates.
    # Use doubled coordinates: square (r,c) occupies x in [2c,2c+2], y in [2r,2r+2]; midpoints:
    # vertical side between columns c-1 and c at (2c, 2r+1); horizontal side between rows r-1,r at (2c+1, 2r).
    vs=[(2*c,2*r+1) for r in range(n) for c in range(1,k)]      # interior vertical sides
    hs=[(2*c+1,2*r) for r in range(1,n) for c in range(k)]      # interior horizontal sides
    sides=vs+hs
    allmid=[(2*c,2*r+1) for r in range(n) for c in range(k+1)]+[(2*c+1,2*r) for r in range(n+1) for c in range(k)]
    count=0
    for bits in itertools.product((0,1),repeat=len(sides)):
        mir={s for s,b in zip(sides,bits) if b}
        # a ray state: (point, direction) with direction (dx,dy) in {+-1}^2; it moves from midpoint to midpoint
        def nxt(pt,d):
            x,y=pt; dx,dy=d
            x+=dx; y+=dy     # next midpoint
            vertical = (x%2==0)       # midpoint on a vertical side
            border = (x==0 or x==2*k) if vertical else (y==0 or y==2*n)
            if border or (x,y) in mir:
                d=(-dx,dy) if vertical else (dx,-dy)
            return (x,y),d
        # count closed paths: orbits of states modulo reversal. every midpoint carries 2 undirected strands
        seen=set(); loops=0
        for m in allmid:
            x,y=m
            vertical=(x%2==0)
            for d in ((1,1),(1,-1),(-1,1),(-1,-1)):
                # valid outgoing directions must stay on the board
                if not (0<=x+d[0]<=2*k and 0<=y+d[1]<=2*n): continue
                if (m,d) in seen: continue
                # trace forward orbit
                st=(m,d); orb=[]
                while st not in seen:
                    seen.add(st); orb.append(st); st=nxt(*st)
                loops+=1
                if loops>2: break
            if loops>2: break
        # each undirected closed path is traversed in both directions -> 2 orbits
        if loops==2: count+=1
    return count

if __name__=='__main__':
    # (2) b-file
    b=[int(l.split()[1]) for l in open('cache/b400778.txt') if l.strip() and not l.startswith('#')]
    tri={}; i=0
    for d in range(1,17):
        for m in range(1,d+1): tri[(m,d+1-m)]=b[i]; i+=1
    assert i==len(b)==136
    assert all(tri[(a,c)]==tri[(c,a)] for a,c in tri)
    tm={}
    for n in range(2,7):
        M,v,u=load(n); w=v
        for kk in range(1,17-n+1):
            tm[(n,kk)]=sum(a*x for a,x in zip(u,w) if a); w=exact_matvec(M,w)
    bad=[key for key in tm if tm[key]!=tri[key]]
    print("transfer matrix vs b-file:",len(tm),"entries compared (rows 2..6), mismatches:",bad)
    # (1) brute force
    for (n,k) in [(1,1),(1,4),(2,2),(2,3),(2,4),(2,5),(3,2),(3,3),(3,4),(4,3),(2,6),(5,2),(3,5),(4,4)]:
        if 2*n*k-n-k>24: continue
        bf=brute(n,k); print((n,k),"brute force:",bf,"OEIS:",tri[(n,k)],"TM:",tm.get((n,k),tm.get((k,n),1)), "OK" if bf==tri[(n,k)] else "MISMATCH"); sys.stdout.flush()
