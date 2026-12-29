# Separate slow model: no geometry file. A dodecahedron is grown from the combinatorics "12 faces, 3 round each vertex";
# corners are 3-sticker sets, turning a face cycles stickers. States are frozen sticker tuples, minimised over rotations.
faces={0:[1,2,3,4,5]}
for i in range(5):
    a=1+i; l=1+(i-1)%5; r=1+(i+1)%5
    faces[a]=[0,l,6+(i-1)%5,6+i,r]          # neighbours in cyclic order
for i in range(5): faces[6+i]=[1+i,6+(i-1)%5,11,6+(i+1)%5,1+(i+1)%5]
faces[11]=[6,10,9,8,7]
for f,n in faces.items():
    for i,g in enumerate(n): 
        h=n[(i+1)%5]; assert f in faces[g] and h in faces[g] and f in faces[h]
st=[(f,frozenset((n[i],n[(i+1)%5]))) for f,n in faces.items() for i in range(5)]
ix={s:i for i,s in enumerate(st)}
def corner(f,g,h): return [ix[f,frozenset((g,h))],ix[g,frozenset((f,h))],ix[h,frozenset((f,g))]]
def turn(f):
    p=list(range(60)); n=faces[f]
    for i in range(5):
        a,b,c=n[i],n[(i+1)%5],n[(i+2)%5]
        for x,y in zip(corner(f,a,b),corner(f,b,c)): p[x]=y
    return p
def invp(p):
    q=[0]*60
    for i,x in enumerate(p): q[x]=i
    return q
T=[t for f in range(12) for t in (turn(f),invp(turn(f)))]
# rotations = automorphisms of the cyclic face structure
def ori(f,g,h): n=faces[f];i=n.index(g);return n[(i+1)%5]==h
rots=[]
for f0 in range(12):
    for g0 in faces[f0]:
        m={0:f0};i0=faces[f0].index(g0)
        for i in range(5): m[1+i]=faces[f0][(i0+i)%5]
        for k in (1,-1): pass
        for i in range(5):
            x,y=m[1+i],m[1+(i+1)%5]; c=[z for z in faces[x] if z in faces[y] and z!=f0]; assert len(c)==1; m[6+i]=c[0]
        m[11]=(set(range(12))-set(m.values())).pop()
        rots.append([ix[m[f],frozenset(m[z] for z in s)] for f,s in st])
assert len({tuple(r) for r in rots})==60
A,B=0,1
cs=[corner(f,n[i],n[(i+1)%5]) for f in (A,B) for n in [faces[f]] for i in range(5)]
seen=set();ref=[]
for c in cs:
    k=frozenset(c)
    if k not in seen: seen.add(k);ref.append(c[0])
assert len(ref)==8
R0=[None]*60
for r in rots: R0[r[ref[0]]]=r
def norm(s): r=R0b[s[0]]; return bytes(r[x] for x in s)
R0b=[None]*60
for r in rots:
    for x in range(60):
        if r[x]==ref[0]: R0b[x]=r
import sys
fr={norm(bytes(ref))};all_=set(fr);tot=1;print(0,1)
for d in range(1,int(sys.argv[1])+1):
    nx=set()
    for s in fr:
        for t in T:
            q=norm(bytes(t[x] for x in s))
            if q not in all_: nx.add(q);all_.add(q)
    tot+=len(nx);print(d,len(nx),tot,flush=True);fr=nx
