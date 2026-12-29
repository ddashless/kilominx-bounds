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
import sys
two=[i for i,c in enumerate(corners) if 0 in c or 1 in c]; rest=[i for i in range(20) if i not in two]
assert len(two)==8
import random
fs=[f for f in range(12) if not any(f in corners[c] for c in two)]
loc=sorted(s for c in rest for s in range(60) if idx and corner(S[s])==corners[c])
# number stickers 3*corner+k, k following the twist direction
num={}
for i,c in enumerate(rest):
    a=ref[c]; g,b=S[a]; d=nx[g][b]
    for k,s in enumerate((a,idx[(b,d)],idx[(d,g)])): num[s]=3*i+k
assert sorted(num.values())==list(range(36))
my={(f,w):[0]*36 for f in fs for w in range(1,5)}
for k in my:
    for s in num: my[k][num[s]]=num[moves[k][s]]
D=[l.split() for l in open(sys.argv[1])]
th={}
for l in D:
    if l[0]=='M': th[int(l[1]),int(l[2])]=list(map(int,l[3:]))
tf=sorted({k[0] for k in th}); iso=None
for p in itertools.permutations(fs):
  for e in (1,4):   # turning direction convention
    for s0 in range(36):
        m={0:s0}; st=[0]; ok=True
        while st and ok:
            x=st.pop()
            for a,b in zip(tf,p):
                y=th[a,1][x]; v=my[b,e][m[x]]
                if y in m: ok&=m[y]==v
                else: m[y]=v; st.append(y)
        if ok and len(set(m.values()))==36: iso=iso or m
assert iso; print('models match under a relabelling',file=sys.stderr)
out=open(sys.argv[2],'w')
for (f,w),q in my.items(): print('M',f,w,*q,file=out)
for l in D:
    if l[0]!='M':
        W=list(map(int,l[1:])); T=[0]*36
        for i in range(36): T[iso[i]]=iso[W[i]]
        assert all(T[i]//3==T[i//3*3]//3 for i in range(36))
        print(l[0],*T,file=out)
random.seed(5)
for _ in range(int(sys.argv[3])):   # uniform even permutation, twist sum 0
    q=list(range(12)); random.shuffle(q)
    if sum(q[i]>q[j] for i in range(12) for j in range(i,12))%2: q[0],q[1]=q[1],q[0]
    t=[random.randrange(3) for _ in range(11)]; t.append(-sum(t)%3)
    print('R',*[3*q[i]+(k+t[i])%3 for i in range(12) for k in range(3)],file=out)
