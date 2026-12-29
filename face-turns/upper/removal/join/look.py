# Translate my stage 1 coset keys into the other program's key format and look them up in its leftover lists.
# usage: look.py samples.txt list files...      samples.txt lines: mykey status(1 safe, 0 open, 2 no 10-turn word)
import sys,itertools,random
import numpy as np
L=[list(map(int,l.split())) for l in open('geom.txt')]
MC=L[:20];MT=[x[2:] for x in L[20:68]];MS=[x[1:] for x in L[68:188]];MF=[x[0] for x in L[68:188]]
H=[list(map(int,l.split())) for l in open('theirs.txt')];TC=H[:20];TT=H[20:]
msid={(c,f):3*c+k for c in range(20) for k,f in enumerate(MC[c])};tsid={(c,f):3*c+k for c in range(20) for k,f in enumerate(TC[c])}
mset={frozenset(x):c for c,x in enumerate(MC)}
def adj(C):
    a=[[0]*12 for _ in range(12)]
    for x in C:
        for p in x:
            for q in x:
                if p!=q:a[p][q]+=1
    return [[v==2 for v in r] for r in a]
A,B=adj(TC),adj(MC)
# face map theirs -> mine, faces 0,1 -> 0,1
def ext(m):
    i=len(m)
    if i==12:
        if all(frozenset(m[f] for f in x) in mset for x in TC):yield list(m)
        return
    for v in range(12):
        if v in m or (i<2 and v!=i):continue
        if all(A[i][j]==B[v][m[j]] for j in range(i)):yield from ext(m+[v])
maps=list(ext([]));print('face maps',len(maps));assert maps
fm=maps[0]
to=[0]*60 # their sticker -> my sticker
for c in range(20):
    for k,f in enumerate(TC[c]):to[3*c+k]=msid[mset[frozenset(fm[f] for f in TC[c])],fm[f]]
fr=[0]*60
for i,x in enumerate(to):fr[x]=i
S1=[c for c in range(20) if 0 in MC[c] or 1 in MC[c]]
ref=[18,16,14,12,13,15,17]
Tset=[c for c in range(20) if 0 in TC[c] or 1 in TC[c]];assert sorted(ref+[19])==Tset
# whole-puzzle rotations and symmetries of their model, as sticker maps, through my model
sym=[[fr[s[to[x]]] for x in range(60)] for s in MS]
rots=[s for s,f in zip(sym,MF) if not f];rotTo={}
for r in rots:rotTo[next(x for x in range(60) if r[x]==57)]=r
assert len(rotTo)==60
keep=[s for s in sym if all(s[3*c]//3 in Tset for c in Tset)];assert len(keep)==4
def pack(g): # g: dict their sticker -> sticker on the 24 stickers of the eight corners
    b=None
    for s in keep:
        h={s[x]:s[y] for x,y in g.items()};r=rotTo[h[57]]
        k=0
        for c in ref:k=k<<6|r[h[3*c]]
        b=k if b is None else min(b,k)
    return b
def their(key):
    g={}
    for i,c in enumerate(S1):
        v=key>>6*i&63
        for t in range(3):g[fr[3*c+t]]=fr[v//3*3+(v+t)%3 if 0 else v//3*3+(v%3+t)%3]
    return pack(g)
# self test: random turn words in my model agree with the same words in theirs up to the choice of frame
random.seed(3)
def mult(a,b):return [a[x] for x in b]
for _ in range(200):
    g=list(range(60))
    for _ in range(9):g=mult(random.choice(MT),g)
    k=sum(g[3*c]<<6*i for i,c in enumerate(S1));gt={x:fr[g[to[x]]] for x in range(60) if x//3 in Tset}
    a=their(k);assert a==pack(gt)
    r=random.choice(rots);assert pack({x:r[y] for x,y in gt.items()})==a
# their turns are my turns up to a rotation
mt={tuple(fr[t[to[x]]] for x in range(60)) for t in MT};
for t in TT:assert any(tuple(r[y] for y in t) in mt for r in rots)
print('self test passed')
if len(sys.argv)>1:
    s=[tuple(map(int,l.split())) for l in open(sys.argv[1]) if len(l.split())==2];k=np.array([their(a) for a,_ in s],dtype=np.uint64);st=np.array([b for _,b in s]);f=np.zeros(len(s),bool)
    for p in sys.argv[2:]:
        a=np.sort(np.fromfile(p,dtype=np.uint64));i=np.minimum(np.searchsorted(a,k),len(a)-1);h=a[i]==k;f|=h;print(p,len(a),'hits',h.sum())
    for v,n in((1,'safe'),(0,'open'),(2,'no 10-turn word')):print(n,(st==v).sum(),'on list',(f&(st==v)).sum())
    print('NOT safe and NOT on list:',[int(x[0]) for x,q,h in zip(s,st,f) if q!=1 and not h])
