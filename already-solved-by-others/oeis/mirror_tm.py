"""Transfer matrix for A400778: single-loop mirror curves on an n x k grid of dots.
State = perfect matching (pairing) of the 2n strand ends on the right sides of a column.
End 2r  : strand in square (row r) arriving at its right-side midpoint heading SE (segment top->right)
End 2r+1: strand arriving heading NE (segment bottom->right).
"""
import itertools, sys
import numpy as np

def pairings(m):
    """all perfect matchings of range(m) as partner tuples"""
    def rec(rem):
        if not rem: yield []; return
        a=rem[0]
        for i in range(1,len(rem)):
            b=rem[i]
            for rest in rec(rem[1:i]+rem[i+1:]): yield [(a,b)]+rest
    out=[]
    for pm in rec(list(range(m))):
        p=[0]*m
        for a,b in pm: p[a]=b; p[b]=a
        out.append(tuple(p))
    return out

def column_tangle(n, vm, hm):
    """Wiring of one new column. vm[r]=1: mirror on the vertical side left of square r
    (shared with previous column). hm[r]=1 (r=0..n-2): mirror on horizontal side between
    squares r and r+1.  Ports: ('L',2r),('L',2r+1) = previous-column strand ends,
    ('R',2r),('R',2r+1) = new strand ends.  Returns dict port->port, or None if the
    column contains a closed loop by itself (cannot happen, but checked)."""
    # segment ends: (r, seg, which) seg in TL,TR,BR,BL ; each segment has two ends at midpoints
    # TL: ends at 'l' and 't'; TR: 't','r'; BR: 'r','b'; BL: 'b','l'
    adj={}
    def join(a,b):
        assert a not in adj and b not in adj
        adj[a]=b; adj[b]=a
    for r in range(n):
        # left midpoint: prev end 2r heads SE -> continues on BL ; prev end 2r+1 heads NE -> TL
        if vm[r]:
            join(('L',2*r),('L',2*r+1)); join((r,'TL','l'),(r,'BL','l'))
        else:
            join(('L',2*r),(r,'BL','l')); join(('L',2*r+1),(r,'TL','l'))
        # right midpoint: ports
        join((r,'TR','r'),('R',2*r)); join((r,'BR','r'),('R',2*r+1))
        # top
        if r==0: join((r,'TL','t'),(r,'TR','t'))
        # bottom
        if r==n-1: join((r,'BL','b'),(r,'BR','b'))
        else:
            if hm[r]:
                join((r,'BL','b'),(r,'BR','b')); join((r+1,'TL','t'),(r+1,'TR','t'))
            else:
                # BL of r heads SE at bottom -> TR of r+1 ; BR of r (NE/SW line) -> TL of r+1
                join((r,'BL','b'),(r+1,'TR','t')); join((r,'BR','b'),(r+1,'TL','t'))
    other={'TL':('l','t'),'TR':('t','r'),'BR':('r','b'),'BL':('b','l')}
    def far(e):
        r,s,w=e; a,b=other[s]; return (r,s,b if w==a else a)
    res={}
    seen=set()
    ports=[(s,i) for s in 'LR' for i in range(2*n)]
    for p in ports:
        x=adj[p]
        while x[0] not in ('L','R'):
            seen.add((x[0],x[1])); y=far(x); x=adj[y]
        res[p]=x
    assert len(seen)==4*n, "closed loop inside a column"
    return res

def build(n):
    """returns states, index, M (dict of dict: M[old][new]=count), v0 (dict), u (dict)"""
    S=pairings(2*n); idx={p:i for i,p in enumerate(S)}
    tangles=[]
    for vm in itertools.product((0,1),repeat=n):
        for hm in itertools.product((0,1),repeat=n-1):
            tangles.append(column_tangle(n,vm,hm))
    def compose(p,t):
        """p: partner tuple on L ports (or None for the left border). returns new pairing or None if closed loop"""
        new=[None]*(2*n); usedL=set()
        for i in range(2*n):
            x=t[('R',i)]
            while x[0]=='L':
                usedL.add(x[1]); j=p[x[1]]; usedL.add(j); x=t[('L',j)]
            new[i]=x[1]
        if len(usedL)<2*n: return None   # some previous strands closed up into a loop
        return tuple(new)
    return S,idx,tangles,compose

def initial(n,idx,tangles,compose):
    # left border = mirrors on all vertical sides, previous state arbitrary but must not be counted
    v={}
    for vm in [tuple([1]*n)]:
        for hm in itertools.product((0,1),repeat=n-1):
            t=column_tangle(n,vm,hm)
            new=[t[('R',i)][1] for i in range(2*n)]
            assert all(t[('R',i)][0]=='R' for i in range(2*n))
            k=idx[tuple(new)]; v[k]=v.get(k,0)+1
    return v

def final(n,S):
    # right border: join end 2r with 2r+1 ; single loop iff union with p is one cycle
    u={}
    for k,p in enumerate(S):
        x=0; cnt=0
        while True:
            x=p[x]; x^=1; cnt+=2
            if x==0: break
        if cnt==2*n: u[k]=1
    return u

def matrix(n):
    S,idx,tangles,compose=build(n)
    N=len(S)
    rows=[];cols=[]
    for j,p in enumerate(S):
        for t in tangles:
            q=compose(p,t)
            if q is not None: rows.append(idx[q]); cols.append(j)
    import scipy.sparse as sp
    M=sp.coo_matrix((np.ones(len(rows),dtype=np.int64),(rows,cols)),shape=(N,N)).tocsr()
    M.sum_duplicates()
    v=np.zeros(N,dtype=object); 
    for k,c in initial(n,idx,tangles,compose).items(): v[k]=c
    u=np.zeros(N,dtype=object)
    for k,c in final(n,S).items(): u[k]=c
    return S,M,v,u

def exact_terms(M,v,u,K):
    """exact integers T(n,1..K) with Python bigints"""
    Mc=M.tocsc(); N=M.shape[0]
    cols=[(Mc.indices[Mc.indptr[j]:Mc.indptr[j+1]].tolist(), Mc.data[Mc.indptr[j]:Mc.indptr[j+1]].tolist()) for j in range(N)]
    w={k:int(c) for k,c in enumerate(v) if c}
    ul=[k for k,c in enumerate(u) if c]
    out=[]
    for k in range(K):
        out.append(sum(w.get(i,0) for i in ul))
        nw={}
        for j,c in w.items():
            ri,rd=cols[j]
            for i,d in zip(ri,rd): nw[i]=nw.get(i,0)+c*d
        w=nw
    return out

if __name__=='__main__':
    n=int(sys.argv[1]); K=int(sys.argv[2])
    S,M,v,u=matrix(n)
    print(n,len(S),M.nnz,exact_terms(M,v,u,K))
