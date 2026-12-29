import re
# Stage two totals: every part present once per pass, sizes right, no part ends with anything left
T=35712835200
def rd(fn):
    R={}
    for l in open(fn):
        m=re.match(r'orbit (\d+) .* w(\d).*?LEFT (\d+).*END',l);assert m,l
        v=re.findall(r'\|(\d+):(\d+)',l);i=int(m[1]);n=int(m[3]);assert i not in R and int(v[-1][0])<=21 and int(v[-1][1])+n==T,l
        R[i]=(int(m[2]),n)
    assert sorted(R)==list(range(609));W=sum(w for w,_ in R.values());assert W==1188
    L={i:n for i,(w,n) in R.items() if n};print(fn,'parts 609 weight',W,'states',W*T,'closed',609-len(L),'left',sum(L.values()),L if len(L)<9 else '')
    return L
for f in('b.log','b2.log','b3.log'):rd(f)
