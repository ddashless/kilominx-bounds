# Independent check of the setup: no coordinates, no fixed corner. Uses face adjacency only,
# and removes whole-puzzle rotations by an explicit canonical form.
import itertools
adj={f:set() for f in range(12)}
def e(a,b): adj[a].add(b); adj[b].add(a)
for i in range(5):
    e(0,1+i); e(11,6+i); e(1+i,1+(i+1)%5); e(6+i,6+(i+1)%5); e(1+i,6+i); e(1+i,6+(i+1)%5)
assert all(len(v)==5 for v in adj.values())
# cyclic order of neighbours round each face, oriented consistently from face 0
def ring(f,a,b):
    r=[a,b]
    while len(r)<5:
        r.append(next(x for x in adj[f] if x in adj[r[-1]] and x not in r))
    return r
R={0:ring(0,1,2)}; todo=[0]
while todo:
    f=todo.pop()
    for i,a in enumerate(R[f]):
        if a not in R:           # clockwise f:(a,b) means clockwise a:(b,f)
            R[a]=ring(a,R[f][(i+1)%5],f); todo.append(a)
nx={f:{R[f][i]:R[f][(i+1)%5] for i in range(5)} for f in R}
for f in R:
    for a in R[f]: assert nx[a][nx[f][a]]==f
# a sticker is (face, next face clockwise); each corner has three
S=[(f,a) for f in range(12) for a in R[f]]; idx={s:i for i,s in enumerate(S)}
def corner(s):
    f,a=s; return frozenset((f,a,nx[f][a]))
corners=sorted({corner(s) for s in S},key=sorted); assert len(corners)==20
def turn(f):
    p=list(range(60))
    for i,(g,a) in enumerate(S):
        c=corner((g,a))
        if f in c:
            m=lambda x:x if x==f else nx[f][x]
            p[i]=idx[(m(g),m(a))]
    return p
def comp(p,q): return [q[x] for x in p]   # p first
moves={}
for f in range(12):
    t=turn(f); q=t
    for w in range(1,5): moves[f,w]=q; q=comp(q,t)
    assert q==list(range(60))
# 60 rotations: choose image of (0,1)
rots=[]
for s in S:
    m={0:s[0],1:s[1]}; todo=[(0,1)]; seen=set(todo)
    while todo:
        f,a=todo.pop(); b=nx[f][a]; v=nx[m[f]][m[a]]
        assert m.setdefault(b,v)==v
        for t in ((f,b),(a,f)):
            if t not in seen: seen.add(t); todo.append(t)
    assert sorted(m.values())==list(range(12)); rots.append([idx[(m[f],m[a])] for f,a in S])
assert len({tuple(r) for r in rots})==60
ref=[idx[next(s for s in S if corner(s)==c)] for c in corners]
def levels(track,ms,mod,n):
    st=tuple(ref[c] for c in track)
    if mod: # rotation carrying first tracked piece home
        home={x:r for x in range(60) for r in rots if r[x]==st[0]}
        canon=lambda t:tuple(home[t[0]][x] for x in t)
    else: canon=lambda t:t
    seen={st}; cur=[st]; out=[1]
    for _ in range(n):
        new=set()
        for t in cur:
            for m in ms:
                u=canon(tuple(m[x] for x in t))
                if u not in seen: seen.add(u); new.add(u)
        cur=list(new); out.append(len(cur))
    return out
two=[i for i,c in enumerate(corners) if 0 in c or 1 in c]; rest=[i for i in range(20) if i not in two]
assert len(two)==8
A=levels(two,list(moves.values()),True,4); print('A',A); assert A==[1,32,816,19752,458311]
fs=[f for f in range(12) if not any(f in corners[c] for c in two)]; assert len(fs)==4
K=[moves[f,w] for f in fs for w in range(1,5)]
print('K levels',levels(rest,K,False,5))
from sympy.combinatorics import Permutation,PermutationGroup
o=PermutationGroup([Permutation(moves[f,1]) for f in fs]).order(); print('|K|',o)
import math; assert o==math.factorial(12)//2*3**11==962280*44089920
o=PermutationGroup([Permutation(moves[f,1]) for f in range(12)]).order()
print('|G|/60',o//60); assert o==math.factorial(20)//2*3**19
