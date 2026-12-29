# write the other program's leftover list and level 11 list as my states: 8 bytes = image of sticker 3c for the 8 stage 1 corners in increasing order
import sys;sys.argv=['look.py'];exec(open('look.py').read())
D='dn/L.'
L=np.concatenate([np.fromfile(D+str(i),dtype=np.uint64) for i in range(24)]);assert len(L)==5107980
def out(st,name): # st: dict their corner -> array of sticker location of 3*c
    G={3*c+t:v//3*3+(v%3+t)%3 for c,v in st.items() for t in range(3)};T=np.array(to,dtype=np.uint8)
    np.stack([T[G[fr[3*c]].astype(int)] for c in S1],1).astype(np.uint8).tofile(name)
st={c:(L>>np.uint64(6*(6-i))&np.uint64(63)).astype(np.uint8) for i,c in enumerate(ref)};st[19]=np.full(len(L),57,np.uint8);out(st,'S/L.my')
A=np.fromfile('A11.bin',dtype=np.uint8).reshape(-1,20);assert A[:,12:].max()<60 and (A[:,19]//3).max()<20
out({c:A[:,c] for c in Tset},'S/A11.my')
# the nine samples with no 10-turn word: compare with the level 11 list in my own key, minimum over rotations and symmetries
