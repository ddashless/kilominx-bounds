import re,sys
# replay every printed word with plain list operations on the generated move table; check it gives the printed state, length<=21
t=open('geo.h').read();m=[[int(x) for x in r.split(',')] for r in re.findall(r'\{([\d,]+)\}',re.search(r'BMV.*',t).group(0))];assert len(m)==8
n=mx=0;S=set()
for l in open(sys.argv[1]):
    *g,w=l.split();s=[3*i for i in range(12)]
    for ch in w: s=[m[int(ch)][x] for x in s]
    assert s==[int(x) for x in g] and len(w)<=21;n+=1;mx=max(mx,len(w));S.add(tuple(s))
print('replayed',n,'distinct',len(S),'longest',mx)
