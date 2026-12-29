# checks that ../gA.txt and position.md are the same position, up to renaming the faces (rotation or mirror); needs numpy
from geom import syms,face,table,stk,P
src=open('../geo.py').read().split("with open('geo.txt'")[0]
g={}; exec(src,g); G,ver,cor,mt,nb2=g['G'],g['ver'],g['cor'],g['mt'],g['nb']
from geom import adj
home=[cor.index(c) for c in range(20)]; st=list(map(int,open('../gA.txt').read().split()))
move={}                                  # (corner, face) sticker -> where it is now
for c in range(20):
    a,b=G[st[c]],G[home[c]]; d={b[f]:a[f] for f in range(12)}   # rotation from home to the present place
    for f in ver[c]: move[frozenset(ver[c]),f]=(frozenset(d[x] for x in ver[c]),d[f])
# one renaming of the faces, then all 120 through the symmetries
near=[{y for y in range(12) if y!=x and nb2[x][y]} for x in range(12)]
def extend(m):
    if len(m)==12: return m
    f=next(f for f in range(12) if f not in m and any(h in m for h in adj[f]))
    for y in range(12):
        if y not in m.values() and all((m[h] in near[y])==(h in adj[f]) for h in m):
            r=extend({**m,f:y})
            if r: return r
m0=extend({0:0}); assert m0
n=0
for _,fm,_ in syms:
    m=[m0[fm[f]] for f in range(12)]; ok=True
    for s in range(60):
        a=(frozenset(m[x] for x in table[s//3]),m[face[s]]); t=P[s]
        ok&=move[a]==(frozenset(m[x] for x in table[t//3]),m[face[t]])
    n+=ok
print('renamings that match:',n); assert n
