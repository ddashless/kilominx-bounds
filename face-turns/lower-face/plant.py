import random,sys
L=[list(map(int,l.split())) for l in open('geo.txt')]
mt=L[:60];cor=L[60];R=L[61:73];inn=L[73:85];ad=L[85:97]
inv=[r.index(0) for r in mt];home=[cor.index(c) for c in range(20)]
met,la,lb,seed=map(int,sys.argv[1:5]);random.seed(seed)
def word(n):
    w=[];c=0;forb=set()
    while c<n:
        f=random.randrange(12);i=random.randrange(1,5);k=2 if met and i in(2,3) else 1
        if f in forb or c+k>n: continue
        forb={a for a in range(12) if a!=f and ad[f][a]!=1 and (a in forb or a<f)}|{f};w.append((f,i));c+=k
    return w
ap=lambda w,s:[__import__('functools').reduce(lambda x,m:mt[R[m[0]][m[1]]][x] if inn[m[0]][cor[x]] else x,w,q) for q in s]
w1=word(la);w2=word(lb);mid=ap(w1,home);g=ap(w2,mid)
open(sys.argv[5],'w').write(' '.join(map(str,g)))
n=[mt[inv[mid[0]]][x] for x in mid]
print(((n[1]*60+n[2])*60+n[3])*60+n[4])
