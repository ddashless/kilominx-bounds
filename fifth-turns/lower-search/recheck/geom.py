# Dodecahedron from face adjacency alone (no coordinates). Writes geom.txt: 48 turns and 120 symmetries as maps of 60 stickers.
import itertools,random
N,S=0,11;U=lambda i:1+i%5;L=lambda i:6+i%5
cyc={N:[U(i) for i in range(5)],S:[L(-i) for i in range(5)]}
for i in range(5):
    cyc[U(i)]=[N,U(i-1),L(i-1),L(i),U(i+1)]
    cyc[L(i)]=[S,L(i+1),U(i+1),U(i),L(i-1)]
nx={(f,cyc[f][j]):cyc[f][(j+1)%5] for f in cyc for j in range(5)}
for (f,a),b in nx.items(): assert nx[(a,b)]==f and nx[(b,f)]==a          # every corner is one consistent 3-cycle
cor=sorted({min([(f,a,b),(a,b,f),(b,f,a)]) for (f,a),b in nx.items()});assert len(cor)==20
st={}                                                                    # (corner set, face) -> sticker 3c+k
for c,t in enumerate(cor):
    for k in range(3): st[(frozenset(t),t[k])]=3*c+k
def turn(f):
    p=list(range(60));m={cyc[f][j]:cyc[f][(j+1)%5] for j in range(5)};m[f]=f
    for t in cor:
        if f in t:
            u=frozenset(m[x] for x in t)
            for x in t: p[st[(frozenset(t),x)]]=st[(u,m[x])]
    return p
def comp(a,b): return [a[x] for x in b]     # a after b
T=[]
for f in range(12):
    t=turn(f);q=t
    for w in range(1,5):
        T.append((f,w,q));q=comp(t,q)
    assert q==list(range(60))
adj={f:set(cyc[f]) for f in cyc};sym=[]
for a in range(12):
    for b in cyc[a]:
        for flip in (0,1):
            m={0:a,cyc[0][0]:b};todo=[0,cyc[0][0]];done=set()
            while todo:
                f=todo.pop()
                if f in done: continue
                done.add(f);g=m[f]
                r=next(x for x in cyc[f] if x in m);i=cyc[f].index(r);j=cyc[g].index(m[r])
                for d in range(5):
                    x=cyc[f][(i+d)%5];y=cyc[g][(j+(-d if flip else d))%5]
                    assert m.get(x,y)==y;m[x]=y;todo.append(x)
            assert len(set(m.values()))==12
            p=[0]*60
            for t in cor:
                u=frozenset(m[x] for x in t)
                for x in t:p[st[(frozenset(t),x)]]=st[(u,m[x])]
            sym.append((flip,p))
assert len({tuple(p) for _,p in sym})==120
turns={tuple(q) for _,_,q in T}
for fl,p in sym:                                                          # symmetries permute the turns
    inv=[0]*60
    for i,x in enumerate(p):inv[x]=i
    assert {tuple(comp(p,comp(q,inv))) for q in turns}==turns
with open('geom.txt','w') as o:
    for t in cor:o.write('%d %d %d\n'%t)
    for f,w,q in T:o.write('%d %d '%(f,w)+' '.join(map(str,q))+'\n')
    for fl,p in sym:o.write('%d '%fl+' '.join(map(str,p))+'\n')
try:
    from sympy.combinatorics import Permutation,PermutationGroup as G
    full=G([Permutation(q) for f,w,q in T if w==1]);import math
    print('group order ok',full.order()==math.factorial(20)//2*3**19)
except ImportError: print('no sympy')
