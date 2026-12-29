# replay every word found by mitm on the target it claims to solve; mitm's words undo the target
import sys
mv=[];T=[]
for l in open(sys.argv[1]):
    l=l.split()
    if l[0]=='M': mv.append(list(map(int,l[3:])))
    else: T.append(list(map(int,l[1:])))
n=0
for l in open(sys.argv[2]):
    if l[0]=='#': continue
    l=l.split(); a=T[int(l[1])]
    if int(l[3])<0: print('UNSOLVED',l[:4]); continue
    w=list(map(int,l[4:])); assert len(w)==int(l[3])<=17
    for m in w: a=[mv[m][x] for x in a]
    assert a==list(range(36)); n+=1
print(n,'words replayed correctly of',len(T))
