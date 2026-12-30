# Is gA.txt the same position as pos.txt (up to whole-puzzle symmetry and inverse)?
R=[list(map(int,l.split())) for l in open('../../../face-turns/lower-face/geo.txt')];M=R[:60];P=R[60];F=R[61:73];I=R[73:85]
L=[list(map(int,l.split())) for l in open('geom.txt')];S=[l[1:] for l in L[68:]];T1=[l[2:] for l in L[20:68] if l[1]==1]
gA=list(map(int,open('../../../face-turns/lower-face/gA.txt').read().split()));g=list(map(int,open('pos.txt').readline().split()))
comp=lambda a,b:[a[x] for x in b]
def inv(a):
    r=[0]*60
    for i,x in enumerate(a):r[x]=i
    return r
print('places all different:',sorted(P[x] for x in gA)==list(range(20)))
z=[x for x in range(60) if P[x]==P[0]];assert len(z)==3
def closed(t):return all(t[M[x][a]]==M[t[x]][a] for x in range(60) for a in z)
print('right multiplication by the 3 keeps the place:',all(P[M[x][a]]==P[x] for x in range(60) for a in z))
turn=[[M[F[f][1]][s] if I[f][P[s]] else s for s in range(60)] for f in range(12)]
assert all(sorted(t)==list(range(60)) for t in turn)
rep=[min(x for x in range(60) if P[x]==c) for c in range(20)]
h=[0]*60
for c in range(20):
    for a in z:h[M[rep[c]][a]]=M[gA[c]][a]
assert sorted(h)==list(range(60))
# isomorphisms phi: their stickers -> mine, taking turns to turns
A={tuple(t) for t in T1}|{tuple(inv(t)) for t in T1};B=turn+[inv(t) for t in turn]
found=[]
for f0 in range(60):
    for pick in [t for t in A if t[0]!=0]:
        for pick2 in [t for t in A if t[0]!=0]: pass
import itertools
B0=[t for t in B]
def tryiso(im,assign):
    phi={0:im};todo=[0]
    while todo:
        x=todo.pop()
        for t,u in zip(B0,assign):
            y=t[x];v=u[phi[x]]
            if phi.get(y,v)!=v:return None
            if y not in phi:phi[y]=v;todo.append(y)
    return phi if len(phi)==60 else None
# face matching: their face f (corner set) -> my face; built from the adjacency by backtracking on corner sets
fs=[frozenset(c for c in range(20) if I[f][c]) for f in range(12)];ms=[frozenset(x//3 for x in range(60) if t[x]!=x) for t in T1]
iso=[]
def bt(m):
    k=len(m)
    if k==12:iso.append(m[:]);return
    for y in range(12):
        if y not in m and all(len(fs[k]&fs[j])==len(ms[y]&ms[m[j]]) for j in range(k)):bt(m+[y])
bt([]);print('face matchings',len(iso))
n=0;hit=0;hi=0;rot=[l[1:] for l in L[68:] if l[0]==0];canon=lambda a:min(tuple(comp(r,a)) for r in rot);cg=canon(g);ci=canon(inv(g))
for m in iso:
    for sg in (0,1):
        asg=[(T1[m[f]] if sg==0 else inv(T1[m[f]])) for f in range(12)];asg+=[inv(t) for t in asg]
        for im in range(60):
            phi=tryiso(im,asg)
            if not phi:continue
            n+=1;p=[phi[i] for i in range(60)];q=canon(comp(p,comp(h,inv(p))));hit+=q==cg;hi+=q==ci
print('model matchings',n,'position equal',hit,'inverse equal',hi)
