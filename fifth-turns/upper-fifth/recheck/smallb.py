import sys; sys.argv=['x','0']; exec(open('small.py').read())
g=[f for f in range(12) if not any(st[x][0]==f or f in st[x][1] for x in ref)]; print(g)
T4=[t for f in g for t in (turn(f),invp(turn(f)))]
prev=set();fr={bytes(range(60))};al=set(fr)
for d in range(1,7):
    nx={bytes(t[x] for x in s) for s in fr for t in T4}-al; al|=nx; fr=nx; print(d,len(nx),flush=True)
