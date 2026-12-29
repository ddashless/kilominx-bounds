# plain breadth-first check of the ud test: states within 3 turns of solved that are also within 3 turns of Z, modulo rotation
from geom import *
R=[s[2] for s in syms if s[0]==1]; tz={r.index(0):r for r in R}
def cls(ix): g=tz[ix[0]]; return bytes(g[a] for a in ix)          # x^-1 modulo rotation on the left
M=[m for f in moves for m in f]; I=list(range(60))
B={bytes(I)}; F=B
for d in range(3):
    F={cls(comp(list(x),m)) for x in F for m in M}-B; B|=F       # (m o x)^-1 = x^-1 o m^-1
Z=comp(moves[0][0],moves[3][1]); Zi=inv(Z)
print(len(B), len(B & {cls(comp(list(x),Zi)) for x in B}))
