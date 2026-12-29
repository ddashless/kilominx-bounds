# exact counts: graph-product growth, independence poly of icosahedron 1+12y+36y^2+20y^3, y=1/A-1
from math import factorial as f, comb
from fractions import Fraction as Fr
def Npos(n):
    C=f(20)//2*3**19; w=f(60)//2; c=f(60)//f(5)**12
    if n%2: k=(n-3)//2; return C*(f(30)//2*2**29)*w**k*c**(k*k+k)
    o=(n-2)//2; return Fr(C*w**o*c**(o*o),60)
def mul(p,q,D):
    r=[0]*min(D+1,len(p)+len(q)-1)
    for i,a in enumerate(p):
        if a:
            for j,b in enumerate(q):
                if i+j>D: break
                r[i+j]+=a*b
    return r
def words(face,D):
    # S = A^3/(A^3+12A^2(1-A)+36A(1-A)^2+20(1-A)^3)
    A=face; B=[-a for a in A]; B[0]+=1
    P=lambda i,j:__import__('functools').reduce(lambda x,y:mul(x,y,D),[A]*i+[B]*j,[1])
    den=[0]*(3*len(A))
    for co,i,j in((1,3,0),(12,2,1),(36,1,2),(20,0,3)):
        for t,v in enumerate(P(i,j)): den[t]+=co*v
    num=P(3,0)+[0]*(D+1); s=[]
    for d in range(D+1):
        s.append(num[d]-sum(den[t]*s[d-t] for t in range(1,min(d,len(den)-1)+1)))
    return s
def run(name,n,face,wiki,D):
    s=words(face,D); N=Npos(n); c=0
    for d in range(D+1):
        c+=s[d]
        if c>=N: print(f'{name:22} wiki {wiki:5} count {d:5} ratio {float(Fr(c)/N):10.4g}', '<<< BEATS WIKI' if d>wiki else ('below wiki' if d<wiki else ''),flush=True); return
F=lambda m:[comb(m,i)*4**i for i in range(m+1)]
if __name__=='__main__':
    print(words(F(1),4)) # 1,48,...
    for n,w in {2:18,3:48,4:95,5:152,6:217,7:299,8:383,9:487,10:589,11:715,13:982,15:1286,17:1628,19:2006,21:2420}.items():
        run(f'{n}-minx OBTM',n,F(n//2),w,w+60)
    run('kilominx 5th',2,[1,2,2],22,60); run('megaminx 5th',3,[1,2,2],59,90)
