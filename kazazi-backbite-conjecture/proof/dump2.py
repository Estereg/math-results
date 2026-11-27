from prover import *
import prover
from prover2 import *
def nm(kinds,i): return ('v%d' if kinds[i]=='v' else 'S%d')%i
def pstr(kinds,p): return '('+' '.join(('-' if d<0 else '')+nm(kinds,i) for i,d in p)+')'
def trace(par,c):
    out=[]
    while par[c] is not None:
        p,desc=par[c]; out.append((desc,c)); c=p
    return list(reversed(out))
def goal_lines(w,cap=600):
    kinds,Xp,E,NE=w
    ok,r1,r2=goal(w,cap)
    if r2 is None:
        c=prover.cpath(Xp); return [" X ->"+' ; '.join('%s%d>%d:%s'%(d[0],d[1],d[2],pstr(kinds,q)) for d,q in trace(r1,c))]
    c=sorted(set(r1)&set(r2),key=lambda c:len(trace(r1,c))+len(trace(r2,c)))[0]
    return [" X ->"+' ; '.join('%s%d>%d:%s'%(d[0],d[1],d[2],pstr(kinds,q)) for d,q in trace(r1,c)),
            " X'->"+' ; '.join('%s%d>%d:%s'%(d[0],d[1],d[2],pstr(kinds,q)) for d,q in trace(r2,c))]
def dump(P,w,ind=0,out=None,seen=None):
    if seen is None: seen={}
    pr=P.proofs[w]; kinds,Xp,E,NE=w; pad='  '*ind
    if w in seen:
        print(pad+'[same as node #%d]'%seen[w]); return
    seen[w]=len(seen)+1
    print(pad+'#%d '%seen[w]+show(w))
    if pr[0]=='goal':
        for l in goal_lines(w,P.cap): print(pad+l)
        return
    _,Y,c,c2,ch=pr
    print(pad+' GO on Y=%s  c=%s c\'=%s'%(pstr(kinds,Y),c,c2))
    for d,cw in ch:
        print(pad+' case '+d)
        dump(P,cw,ind+2,out,seen)
if __name__=='__main__':
    w = make_world([('A','s'),('a','v'),('x','v'),('M','s'),('z','v'),('b','v'),('B','s')], ['A','a','z','-M','x','b','B'], [('a','z'),('x','b')])
    P=Prover2(maxunres=40)
    for d in range(4):
        if P.prove(w,d): break
    dump(P,w)
