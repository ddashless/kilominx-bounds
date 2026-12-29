# Number of reduced words of length <= 9, from the face adjacency alone; does not use join.cpp. Must equal wleft and wright summed over main.log.
from geom import adj
from itertools import combinations
I=[0]*13
for m in range(4096):
    S=[f for f in range(12) if m>>f&1]
    if all(b not in adj[a] for a,b in combinations(S,2)): I[len(S)]+=1
N=10
def mul(a,b):
    r=[0]*N
    for i,x in enumerate(a):
        for j,y in enumerate(b):
            if i+j<N: r[i+j]+=x*y
    return r
y=[0]+[(-1)**(k-1)*4**k for k in range(1,N)]          # y = 4x/(1+4x): each face is a group of order 5
D=[0]*N; pw=[1]+[0]*(N-1)
for k in range(13): D=[d+(-1)**k*I[k]*q for d,q in zip(D,pw)]; pw=mul(pw,y)
c=[1]+[0]*(N-1)
for n in range(1,N): c[n]=-sum(D[k]*c[n-k] for k in range(1,n+1))
print(c,sum(c)); assert sum(c)==16276412107825
