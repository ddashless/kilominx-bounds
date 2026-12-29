# 60 rotations of dodecahedron; writes tables
import numpy as np, itertools
p=(1+5**.5)/2
ico=[np.array(v,float) for v in [(0,s,t*p) for s in(1,-1) for t in(1,-1)]+[(s,t*p,0) for s in(1,-1) for t in(1,-1)]+[(t*p,0,s) for s in(1,-1) for t in(1,-1)]]
ico=np.array(ico)/np.linalg.norm(ico[0])           # 12 faces
nb=ico@ico.T>0.3
ver=[]
for t in itertools.combinations(range(12),3):
    if all(nb[a,b] for a,b in itertools.combinations(t,2)): ver.append(t)   # 20 corners as face triples
assert len(ver)==20
def rot(ax,th):
    K=np.array([[0,-ax[2],ax[1]],[ax[2],0,-ax[0]],[-ax[1],ax[0],0]]); return np.eye(3)+np.sin(th)*K+(1-np.cos(th))*K@K
def perm(R):
    q=ico@R.T; return tuple(int(np.argmax(ico@v)) for v in q)
gen=[perm(rot(ico[f],2*np.pi/5)) for f in range(12)]
G=[tuple(range(12))];ix={G[0]:0}
for g in G:
    for h in gen:
        k=tuple(h[g[i]] for i in range(12))
        if k not in ix: ix[k]=len(G);G.append(k)
assert len(G)==60
mul=lambda a,b:tuple(a[b[i]] for i in range(12))
mt=[[ix[mul(a,b)] for b in G] for a in G]
vi={frozenset(v):i for i,v in enumerate(ver)}
cor=[vi[frozenset(g[i] for i in ver[0])] for g in G]
R=[]
for f in range(12):
    r=[0];
    for i in range(4): r.append(mt[ix[gen[f]]][r[-1]])
    R.append(r)
with open('geo.txt','w') as o:
    for row in mt:o.write(' '.join(map(str,row))+'\n')
    o.write(' '.join(map(str,cor))+'\n')
    for f in range(12):o.write(' '.join(map(str,R[f]))+'\n')
    for f in range(12):o.write(' '.join(str(int(f in v)) for v in ver)+'\n')
    for f in range(12):o.write(' '.join('1' if nb[f,g] and f!=g else '2' if (ico[f]@ico[g])<-.9 else '0' for g in range(12))+'\n')
