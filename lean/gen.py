#!/usr/bin/env python3
"""Writes the tables for the Kilominx proof.  Lean checks every table it uses."""
import itertools, random, sys
from math import factorial
P=(1+5**.5)/2
F=[(0,s,t*P) for s in(1,-1) for t in(1,-1)]+[(s,t*P,0) for s in(1,-1) for t in(1,-1)]+[(t*P,0,s) for s in(1,-1) for t in(1,-1)]
dot=lambda a,b:sum(x*y for x,y in zip(a,b))
cr=lambda a,b:(a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0])
# relabel: 0 top, 1-5 upper ring in order, 6-10 lower ring, 11 bottom
adj=lambda a,b:a!=b and dot(a,b)>0
def ringof(f):
    r=[next(g for g in F if adj(f,g))]
    while len(r)<5: r.append(next(g for g in F if adj(f,g) and adj(r[-1],g) and dot(cr(r[-1],g),f)<0))  # clockwise from outside
    return r
top=F[0]; up=ringof(top); anti=lambda f:min(F,key=lambda g:dot(f,g)); lab=[top]+up+[anti(g) for g in up]+[anti(top)]
ix={f:i for i,f in enumerate(lab)}; assert len(ix)==12
ring=[]
for f in lab:
    r=[ix[g] for g in ringof(f)]; k=r.index(min(r)); ring.append(r[k:]+r[:k])
rot=lambda p:p//5*5+(p%5+1)%5
def mate(p):
    f,i=divmod(p,5); a=ring[f][i]; b=ring[f][(i+1)%5]; return 5*a+ring[a].index(b)
assert all(mate(mate(mate(p)))==p for p in range(60))
def turn(f,p):
    if p//5==f: return rot(p)
    q=mate(p)
    if q//5==f: return mate(mate(rot(q)))
    q=mate(q)
    if q//5==f: return mate(rot(q))
    return p
T=[[turn(f,p) for p in range(60)] for f in range(12)]
I=[[t.index(p) for p in range(60)] for t in T]
# letters: code 2f, 2f+1 (inverse)
TT=[x for f in range(12) for x in(T[f],I[f])]
def act(w,p):
    for m in reversed(w): p=TT[m][p]
    return p
neg=lambda w:[m^1 for m in reversed(w)]
# rotations: a rotation is fixed by the image of sticker 0
def rotation(r):
    R={0:r}; st=[0]
    while st:
        p=st.pop()
        for g in(rot,mate):
            if g(p) not in R: R[g(p)]=g(R[p]); st.append(g(p))
            assert R[g(p)]==g(R[p])
    return [R[p] for p in range(60)]
ROT=[rotation(r) for r in range(60)]
# The class of positions with the fewest sequences, in the coordinates of ../count_a.cpp.
# There a piece state is a rotation g; it is the sticker g(base face) at corner g(base corner).
def states():
    nb=lambda a,b:dot(F[a],F[b])>0.3*dot(F[0],F[0])
    ver=[t for t in itertools.combinations(range(12),3) if all(nb(a,b) for a,b in itertools.combinations(t,2))]
    import math
    def R(ax,th):
        n=math.sqrt(dot(ax,ax)); x,y,z=[c/n for c in ax]; c,s=math.cos(th),math.sin(th); C=1-c
        M=[(c+x*x*C,x*y*C-z*s,x*z*C+y*s),(y*x*C+z*s,c+y*y*C,y*z*C-x*s),(z*x*C-y*s,z*y*C+x*s,c+z*z*C)]
        return tuple(max(range(12),key=lambda k:dot([dot(r,v) for r in M],F[k])) for v in F)
    gen=[R(f,2*math.pi/5) for f in F]; G=[tuple(range(12))]; seen={G[0]}
    for h0 in G:
        for h in gen:
            k=tuple(h[h0[i]] for i in range(12))
            if k not in seen: seen.add(k); G.append(k)
    vi={frozenset(v):i for i,v in enumerate(ver)}
    cor=[vi[frozenset(h[i] for i in ver[0])] for h in G]
    def stick(s):
        f=ix[F[G[s][ver[0][0]]]]; c={ix[F[G[s][i]]] for i in ver[0]}
        return next(5*f+i for i in range(5) if {f,ring[f][i],ring[f][(i+1)%5]}==c)
    return cor,stick
cor,stick=states()
slots=[stick(cor.index(j)) for j in range(5)]
target=[stick(s) for s in (0,12,43,19,13)]
def red(w):
    o=[]
    for m in w:
        if o and o[-1]==m^1: o.pop()
        elif len(o)>1 and o[-1]==o[-2]==m: o[-2:]=[m^1,m^1]
        else: o.append(m)
    return o
def chain():
    random.seed(3); base=list(slots); cs=lambda p:{p,mate(p),mate(mate(p))}
    for p in range(60):
        if all(p not in cs(q) for q in base): base.append(p)
    size=[60-3*i for i in range(18)]+[3]; base=base[:19]
    tab=[{b:[]} for b in base]
    def sift(w):
        for i,b in enumerate(base):
            w=red(w); x=act(w,b); u=tab[i].get(x)
            if u is None: tab[i][x]=w; return
            if len(w)<len(u): tab[i][x],w,u=w,u,w
            w=neg(u)+w
    for l in range(1,4):
        for w in itertools.product(range(24),repeat=l): sift(list(w))
    rw=lambda k:[random.randrange(24) for _ in range(k)]
    n=0
    while [len(t) for t in tab]!=size or n<150000:
        g=rw(random.randrange(4)); a,b=rw(random.randrange(1,4)),rw(random.randrange(1,3)); n+=1
        sift(red(g+a+b+neg(a)+neg(b)+neg(g)))
        if n%3==0:
            i=random.randrange(19); w=red(random.choice(list(tab[i].values()))+random.choice(list(tab[random.randrange(i,19)].values()))); sift(w)
    return base,tab
if __name__=='__main__':
    base,tab=chain()
    print('longest',[max(map(len,t.values())) for t in tab],file=sys.stderr)
    # g0 carries slots to target
    g=[];cur=list(target)      # find g0 with g0.slots=target: strip target
    for i in range(5):
        u=tab[i][cur[i]]; g=g+u; cur=[act(neg(u),x) for x in cur]
    assert cur==slots and [act(g,s) for s in slots]==target
    q0=target[0]
    spin=[next(R for R in ROT if R[s]==q0) for s in range(60)]
    pk=lambda R:sum(v<<(6*i) for i,v in enumerate(R))
    L=lambda l:'['+', '.join(map(str,l))+']'
    from functools import reduce
    print(f"""import Kilominx.Basic
/-! Tables written by gen.py.  Lean checks every table it uses. -/
namespace Kilominx

/-- Five tracked places: the corners of one face, and where the hardest class wants their pieces. -/
def slots : List Nat := {L(slots)}
def target : List Nat := {L(target)}

/-- Whole-puzzle rotations.  Entry `s` carries sticker `s` to sticker `{q0}`; digit `p` in base 64 is the image of sticker `p`. -/
def spins : List Nat := {L(map(pk,spin))}

/-- Moves are `2 * face + (1 if anticlockwise)`; digit `p` of entry `m` is where move `m` sends sticker `p`. -/
def moves : List Nat := {L(map(pk,TT))}

/-- A sequence that carries `slots` to `target`. -/
def setup : List Nat := {L(g)}

/-- For each further place `s`: sequences that fix `slots` and the earlier places, with the sticker they carry `s` to. -/
def levels : List (Nat × List (Nat × List Nat)) := [
"""+',\n'.join(f"  ({b}, [{', '.join(f'({x}, {L(w)})' for x,w in t.items())}])" for b,t in list(zip(base,tab))[5:])+"""]

end Kilominx""")
