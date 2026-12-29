# Geometry built only from position.md: neighbour lists, corner triples, p, t and the 90-turn sequence.
import re,sys
txt=open('position.md').read()
nb=[list(map(int,m.group(2).split())) for m in re.finditer(r'^- (\d+): ([\d ]+)$',txt,re.M)]
assert len(nb)==12
# clockwise corners of face f: (f, nb[i], nb[i+1]) read clockwise? decided by the table and checked
table=[tuple(map(int,m)) for m in re.findall(r'^\| \d+ = \((\d+), (\d+), (\d+)\)',txt,re.M)]
assert len(table)==20
stk={}                       # (face, unordered corner) -> sticker = 3*corner+j
for c,tr in enumerate(table):
    for j in range(3): stk[(tr[j],frozenset(tr))]=3*c+j
face=[tr[j] for tr in table for j in range(3)]
def cw3(s): return s-s%3+(s%3+1)%3
# check: triple (a,b,c) clockwise around corner <=> around face a, b is followed by... consistent for every corner
ors=set()
for tr in table:
    for j in range(3):
        a,b,c=tr[j],tr[(j+1)%3],tr[(j+2)%3]
        i=nb[a].index(b); ors.add((nb[a].index(c)-i)%5)
assert len(ors)==1 and ors<={1,4}
# Moves as maps place->place of stickers: turn f+1 = 72 deg CCW: sticker at place s goes to M[s]
def rot_face(f,k):           # sticker of corner between nb[i],nb[i+1] moves k steps ccw = index -k
    M=list(range(60))
    for i in range(5):
        A=(f,nb[f][i],nb[f][(i+1)%5]); B=(f,nb[f][(i-k)%5],nb[f][(i+1-k)%5])
        for x,y in zip(A,B): M[stk[(x,frozenset(A))]]=stk[(y,frozenset(B))]
    return M
moves=[[rot_face(f,k) for k in range(1,5)] for f in range(12)]
# whole symmetries: face perms preserving adjacency
adj=[set(x) for x in nb]
syms=[]
for f0 in range(12):
    for i in range(5):
        for d in (1,-1):
            m={0:f0}
            for j in range(5): m[nb[0][j]]=nb[f0][(i+d*j)%5]
            ch=True
            while len(m)<12:
                for f in range(12):
                    if f not in m:
                        S=[y for y in range(12) if y not in m.values() and all((m[g] in adj[y])==(g in adj[f]) for g in m)]
                        if len(S)==1: m[f]=S[0]
            fm=[m[f] for f in range(12)]
            assert all(fm[g] in adj[fm[f]] for f in range(12) for g in adj[f])
            syms.append((d,fm,[stk[(fm[face[s]],frozenset(fm[x] for x in table[s//3]))] for s in range(60)]))
assert len(syms)==120
def comp(a,b): return [a[x] for x in b]          # a after b
def inv(a):
    r=[0]*len(a)
    for i,x in enumerate(a): r[x]=i
    return r
p=eval(re.search(r'^p = (\[.*\])',txt,re.M).group(1)); t=eval(re.search(r'^t = (\[.*\])',txt,re.M).group(1))
# colour j of corner p[i] sits on sticker place (t[i]+j)%3 of place i : map solved place -> present place
P=[0]*60
for i in range(20):
    for j in range(3): P[3*p[i]+j]=3*i+(t[i]+j)%3
seq=[(int(a),int(b)) for a,b in re.findall(r'(\d+)\+(\d)',txt.split('not optimal:')[1])]
if __name__=='__main__':
    assert len(seq)==90
    W=list(range(60))
    for f,k in seq: W=comp(moves[f][k-1],W)      # turns act on places, applied one after another
    print('sequence gives position:',W==P)
    rots=[s for s in syms if s[0]==1]
    Z={tuple(comp(comp(h[2],P),inv(k[2]))):0 for h in [syms[0]] for k in [syms[0]]}
    H=[]
    idx={tuple(s[2]):n for n,s in enumerate(syms)}
    for n,h in enumerate(syms):
        k=comp(inv(P),comp(h[2],P))
        if tuple(k) in idx:
            m=idx[tuple(k)]
            def order(v):
                o=1;x=v
                while x!=list(range(60)): x=comp(x,v);o+=1
                return o
            H.append((n,m)); print(n,m,'det',h[0],syms[m][0],'orders',order(h[2]),order(syms[m][2]),'h faces',h[1],'k faces',syms[m][1])
    cyc=[];seen=set()
    for s in range(60):
        if s not in seen:
            c=[s];x=P[s]
            while x!=s: c.append(x);x=P[x]
            seen|=set(c);cyc.append(len(c))
    print(sorted(cyc))
    print('identity mod rotation inverse class:',any(comp(comp(a[2],P),inv(b[2]))==inv(P) for a in syms for b in syms))
