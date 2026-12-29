# independent check: is gA reachable? permutation parity even and twist sum 0 mod 3, geometry built from scratch
import math,itertools
p=(1+5**.5)/2
V=[(a,b,c) for a in(1,-1) for b in(1,-1) for c in(1,-1)]
for a in(1,-1):
  for b in(1,-1): V+=[(0,a/p,b*p),(a/p,b*p,0),(b*p,0,a/p)]
print(len(V))
L=[list(map(int,l.split())) for l in open('geo.txt')]
mt=L[:60];cor=L[60];R=L[61:73];inn=L[73:85]
home=[cor.index(c) for c in range(20)]
g=list(map(int,open('gA.txt').read().split()))
perm=[cor[x] for x in g];assert sorted(perm)==list(range(20))
seen=set();par=0
for i in range(20):
    if i in seen: continue
    n=0
    while i not in seen: seen.add(i);i=perm[i];n+=1
    par^=(n-1)&1
# stickers of corner c = rotations with cor==c; twist group by order-3 rotation about home
print('parity',par,'distinct',len(set(perm)))
# random-walk invariants: twist defined through any orientation frame invariant under moves up to sum
import random
def tw(s,frame): return sum(frame[x] for x in s)%3
frame=[0]*60
for c in range(20):
    xs=[x for x in range(60) if cor[x]==c]; h=home[c]
    # rotation t of order 3 with right-mult structure: x -> mt[x][r]
    r=None
    inv0=[k.index(0) for k in mt]
    for x in xs:
        frame[x]=None
    frame[h]=0
    # generator: third-turn about corner c, consistently oriented via mt conj from corner cor[0]
    k0=[x for x in range(60) if cor[x]==cor[0] and x!=0][0]
    y=h
    for j in(1,2):
        y=mt[y][k0]; assert cor[y]==c,(c,y); frame[y]=j
import functools
s=home[:]
bad=0
for _ in range(2000):
    f=random.randrange(12);i=random.randrange(1,5)
    s=[mt[R[f][i]][x] if inn[f][cor[x]] else x for x in s]
    if tw(s,frame)!=tw(home,frame): bad+=1
print('twist invariant violated',bad,'twist g',tw(g,frame),'home',tw(home,frame))
