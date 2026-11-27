import random
from prover import make_world
from prover2 import Prover2
from cert import *
rng=random.Random(11)
w = make_world([('A','s'),('a','v'),('x','v'),('M','s'),('z','v'),('b','v'),('B','s')], ['A','a','z','-M','x','b','B'], [('a','z'),('x','b')])
P=Prover2(maxunres=40)
for d in range(4):
    if P.prove(w,d): break
t=export(P,w)
L=(1,2,3,4,5,6)
print('full tree:', check_tree(t,rng,lengths=L,maxskel=None))
caught=0; total=0
for drop in range(len(t[5])):
    mut=('go',t[1],t[2],t[3],t[4],[c for i,c in enumerate(t[5]) if i!=drop])
    total+=1
    try:
        split_check(mut,L,rng,None); print('NOT caught: dropping case',t[5][drop][0])
    except ReplayError as e: caught+=1
print('dropped-case mutations caught by split_check: %d / %d'%(caught,total))
