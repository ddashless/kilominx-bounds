# Writes geometry as plain numbers for join.cpp.  usage: export.py out [random seed len | zero | P]
import sys,random
from geom import *
out=sys.argv[1]; mode=sys.argv[2]
Z=P
extra=''
if mode=='rand':                                  # planted: Z = random word of given length
    random.seed(int(sys.argv[3])); n=int(sys.argv[4]); w=[];last=-1
    while len(w)<n:
        f=random.randrange(12)
        if f!=last: w.append((f,random.randrange(1,5)));last=f
    Z=list(range(60))
    for f,k in w: Z=comp(Z,moves[f][k-1])         # Z = m1 o m2 o ... o mn
    r=random.choice([s for s in syms if s[0]==1]); Z=comp(Z,inv(r[2]))   # hidden whole rotation
    x=list(range(60))
    for f,k in w[:(n+1)//2]: x=comp(x,moves[f][k-1])
    extra=' '.join(map(str,inv(x)))
if mode=='id': Z=list(range(60))
if mode=='ud': Z=comp(moves[0][0],moves[3][1])
sym=[s for s in syms if comp(comp(s[2],Z),inv(s[2]))==Z and s[1][0]==0]   # commutes with Z and keeps face 0
if 'nosym' in sys.argv: sym=sym[:1]
T=[stk[(0,frozenset((0,nb[0][i],nb[0][(i+1)%5])))] for i in range(5)]     # ring of face 0
# ring of five corners that Z leaves in place, in the order of the 5-fold rotation about faces 0 and 3
g=[s for s in syms if s[0]==1 and s[1][0]==0 and s[1][nb[0][0]]==nb[0][1]][0][2]
T=[24]
for _ in range(4): T.append(g[T[-1]])
assert g[T[-1]]==24
T=[T[4],T[0],T[1],T[2],T[3]]
rest=[3*c for c in range(20) if c not in [t//3 for t in T]]
with open(out,'w') as o:
    pr=lambda *a:print(*a,file=o)
    for s in syms:
        if s[0]==1: pr(*s[2]); pr(*s[1])
    for f in range(12): pr(*[int(g!=f and g not in adj[f]) for g in range(12)])
    for f in range(12):
        for k in range(4): pr(*moves[f][k])
    pr(*Z); pr(*T,*rest)
    pr(len(sym))
    for s in sym: pr(*s[2])
    if extra: pr(extra)
print('symmetries used',len(sym))
