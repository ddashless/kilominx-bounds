# every coset in the log: records at level L in the data files must equal the logged number left
import re,sys,numpy as np
L=int(sys.argv[1]);want={}
for l in open(sys.argv[2]):
    if l.startswith('coset'):
        m=re.search(r' %d:(\d+)'%L,l); want[int(l.split()[1])]=int(m[1]) if m else 0
ks=[]
for f in sys.argv[3:]:
    a=np.fromfile(f,dtype=np.uint32); a=a[:len(a)//4*4].reshape(-1,4); a=a[a[:,3]==L].astype(np.uint64)
    ks.append(a[:,0]<<np.uint64(36)|a[:,1]<<np.uint64(15)|a[:,2]); del a
k=np.unique(np.concatenate(ks)); c,n=np.unique(k>>np.uint64(36),return_counts=True); have=dict(zip(c.tolist(),n.tolist()))
bad=[(x,want[x],have.get(x,0)) for x in want if want[x]!=have.get(x,0)]
print('level',L,'cosets',len(want),'wanted',sum(want.values()),'mismatched',len(bad),bad[:8])
