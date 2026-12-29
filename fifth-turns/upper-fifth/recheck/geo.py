# Dodecahedron from coordinates only. flag = 3*vertex + o, o = clockwise index of a face round the vertex.
import itertools, numpy as np
f=(1+5**.5)/2
V=[np.array(v,float) for v in itertools.product((1,-1),repeat=3)]
for a,b in itertools.product((1,-1),repeat=2):
    V+= [np.array(v) for v in ((0,a/f,b*f),(a/f,b*f,0),(b*f,0,a/f))]
N=None
for x,y in ((1,f),(f,1)):
    n=[np.array(v) for a,b in itertools.product((1,-1),repeat=2) for v in ((0,a*x,b*y),(a*x,b*y,0),(b*y,0,a*x))]
    m=max(p@q for p in V for q in n); t=[[p@q>m-1e-6 for q in n] for p in V]
    if all(sum(r)==3 for r in t) and all(sum(c)==5 for c in zip(*t)): N=n;T=t
assert N and len(V)==20
FL=[]
for i,p in enumerate(V):
    fs=[j for j in range(12) if T[i][j]]
    a,b,c=fs
    if np.dot(p,np.cross(N[a],N[b]))>0: b,c=c,b      # one fixed sense at every vertex
    FL+= [(i,a),(i,b),(i,c)]
fi={x:k for k,x in enumerate(FL)}
def vid(p): r=[i for i,q in enumerate(V) if np.linalg.norm(p-q)<1e-6]; assert len(r)==1; return r[0]
def nid(p): r=[i for i,q in enumerate(N) if np.linalg.norm(p-q)<1e-6]; assert len(r)==1; return r[0]
def act(M,only=None): return [fi[vid(M@V[v]),nid(M@N[n])] if only is None or T[v][only] else k for k,(v,n) in enumerate(FL)]
def rotm(ax,t):
    x,y,z=ax/np.linalg.norm(ax);K=np.array([[0,-z,y],[z,0,-x],[-y,x,0]]);return np.eye(3)+np.sin(t)*K+(1-np.cos(t))*K@K
turn=[]
for n in range(12):
    for s in (1,-1): turn.append(act(rotm(N[n],s*2*np.pi/5),n))
gens=[act(rotm(N[n],2*np.pi/5)) for n in range(12)]
rot={tuple(range(60))};fr=list(rot)
while fr:
    nx=[]
    for r in fr:
        for g in gens:
            q=tuple(g[i] for i in r)
            if q not in rot: rot.add(q);nx.append(q)
    fr=nx
rot=sorted(rot);assert len(rot)==60
assert all(p[3*(k//3)+(k%3+1)%3]==3*(p[k]//3)+(p[k]%3+1)%3 for p in turn+rot for k in range(60))
U=0; F=[j for j in range(1,12) if N[0]@N[j]>0][0]
vU={i for i in range(20) if T[i][U]};vF={i for i in range(20) if T[i][F]}
c1,c2=sorted(vU&vF); assert len(vU|vF)==8
d=lambda i,j:np.linalg.norm(V[i]-V[j]); e=min(d(0,j) for j in range(1,20)); adj=lambda i,j:abs(d(i,j)-e)<1e-6
pick=lambda S,c:[i for i in S-{c1,c2} if adj(i,c)][0]
a,c,dd,ff=pick(vU,c1),pick(vU,c2),pick(vF,c1),pick(vF,c2)
b,=vU-{c1,c2,a,c}; ee,=vF-{c1,c2,dd,ff}
LAB=[c1,c2,a,c,dd,ff,b,ee]
refl=lambda n:np.eye(3)-2*np.outer(n,n)/(n@n)
mUF=act(refl(N[U]-N[F])); mLR=act(refl(V[c1]-V[c2]))
assert mUF[3*c1]//3==c1 and mUF[3*b]//3==ee and mLR[3*c1]//3==c2 and mLR[3*b]//3==b
# stage B: faces whose five corners avoid the eight
B=[j for j in range(12) if not any(T[i][j] for i in vU|vF)]; assert len(B)==4
rest=[i for i in range(20) if i not in vU|vF]
fc=lambda j:{i for i in range(20) if T[i][j]}
# K = a triple with a common corner; D = the other face
import itertools as it
tr=[t for t in it.combinations(B,3) if set.intersection(*map(fc,t))]
K=tr[0]; D,=set(B)-set(K); ks=sorted(set.union(*map(fc,K))); assert len(tr)==2 and len(ks)==10
outer=[i for i in rest if i not in ks]; order=ks+outer; pos={v:i for i,v in enumerate(order)}
r12=lambda p:[3*pos[p[3*v+o]//3]+p[3*v+o]%3 for v in order for o in range(3)]
mv=[r12(turn[2*j+s]) for j in list(K)+[D] for s in (0,1)]
ms=[m for m in (mUF,mLR,[mUF[i] for i in mLR]) if {m[3*i]//3 for i in ks}==set(ks)]; assert len(ms)==1
arr=lambda n,x:"static const unsigned char %s[%d][%d]={%s};\n"%(n,len(x),len(x[0]),",".join("{"+",".join(map(str,r))+"}" for r in x))
open("geo.h","w").write(arr("TURN",turn)+arr("ROT",rot)+arr("SYM",[list(range(60)),mUF,mLR,[mUF[i] for i in mLR]])+arr("LABS",[LAB])+arr("BMV",mv)+arr("BSYM",[r12(ms[0])]))
print("ok",LAB,"faces",U,F,"B",K,D)
