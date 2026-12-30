# Build the position in my own model (geom.txt) from the written table and from the 90-turn sequence, and compare with gA.txt.
import re,sys
L=[list(map(int,l.split())) for l in open('geom.txt')]
cor=[tuple(x) for x in L[:20]];T={(l[0],l[1]):l[2:] for l in L[20:68]};S=[(l[0],l[1:]) for l in L[68:]]
st={(frozenset(t),t[k]):3*c+k for c,t in enumerate(cor) for k in range(3)}
comp=lambda a,b:[a[x] for x in b]
def inv(a):
    r=[0]*60
    for i,x in enumerate(a):r[x]=i
    return r
txt=open('../../../face-turns/lower-face/recheck/position.md').read()
nb={int(a):list(map(int,b.split())) for a,b in re.findall(r'^- (\d+): ([\d ]+)$',txt,re.M)};assert len(nb)==12
# my cyclic orders: cyc[f] from the corner triples (f,a,b): b follows a around f
nx={}
for t in cor:
    for k in range(3):nx[(t[k],t[(k+1)%3])]=t[(k+2)%3]
m={0:0,nb[0][0]:cor[0][1]};todo=[0,nb[0][0]];done=set()
while todo:
    f=todo.pop()
    if f in done:continue
    done.add(f);i=next(i for i in range(5) if nb[f][i] in m);y=m[nb[f][i]]
    for d in range(5):
        x=nb[f][(i+d)%5];assert m.get(x,y)==y;m[x]=y;todo.append(x);y=nx[(m[f],y)]
assert len(set(m.values()))==12
rows=re.findall(r'^\| (\d+) = \((\d+), (\d+), (\d+)\) \| (\d+) = \((\d+), (\d+), (\d+)\) \| (\d) \|$',txt,re.M);assert len(rows)==20
sk=lambda t,j:st[(frozenset(m[x] for x in t),m[t[j]])]
g=[-1]*60
for r in rows:
    r=list(map(int,r));pl=r[1:4];co=r[5:8];tw=r[8]
    for j in range(3):g[sk(co,j)]=sk(pl,(tw+j)%3)
assert sorted(g)==list(range(60))
seq=re.findall(r'(\d+)\+(\d)',txt.split('## Sequence')[1]);assert len(seq)==90
ok=[]
for sign in (1,-1):
    h=list(range(60))
    for f,k in seq:h=comp(T[(m[int(f)],(sign*int(k))%5)],h)
    ok.append(h==g)
print('table equals sequence, by turn direction:',ok);assert any(ok)
rot=[p for f,p in S if not f]
canon=lambda a:min(tuple(comp(r,a)) for r in rot)
G=[i for i,(f,s) in enumerate(S) if canon(comp(s,comp(g,inv(s))))==canon(g)]
print('symmetries fixing it (up to rotation):',len(G),'mirrors',sum(S[i][0] for i in G))
print('fixed exactly:',sum(comp(s,comp(g,inv(s)))==g for f,s in S))
Gi=[i for i,(f,s) in enumerate(S) if canon(comp(s,comp(inv(g),inv(s))))==canon(g)];print('symmetries taking the inverse to it:',len(Gi))
open('pos.txt','w').write(' '.join(map(str,g))+'\n'+' '.join(map(str,G))+'\n')
