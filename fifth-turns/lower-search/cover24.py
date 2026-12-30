# Coverage from the logs of both searches. It does not repeat a search. First search: every class has a finished run with 0 solutions.
# This does not see the gap of the first search in its 100 slow classes (see ../LOWER-24.md); the complete search is the second one.
import glob,os,re; os.chdir(os.path.dirname(os.path.abspath(__file__))+"/logs")
def chunks(f):
    d={}
    for l in open(f):
        p=l.split()
        assert p[2:4]==['sol','0'],(f,l)
        d[int(p[0])]=int(p[1])
    return d
N=754512
m=chunks('A23q.out.chunks'); assert set(m.values())=={64}
miss=set(range(0,N,64))-set(m); assert miss=={12864},miss
c=chunks('A23q_201.out.chunks'); assert set(range(12864,12928))-set(c)=={12864}
heavy={int(re.search(r'class (\d+)',l)[1]) for f in ('A23q.out','A23q_201.out') for l in open(f) if l.startswith('HEAVY')}
lst=[int(x) for x in open("../heavyall.txt")]; assert len(lst)==len(set(lst)) and set(lst)==heavy
h=chunks('A23q_heavy.out.chunks'); assert set(h)==set(range(len(lst))) and set(h.values())=={1}
assert chunks('A23q_201h.out.chunks')=={0:1}
for f in ('00_05','06_10','11_15'):
    s=chunks(f'A23s_{f}.out.chunks'); assert set(s)==set(range(0,N,64)),f
for f in glob.glob('A23*.out'): assert 'SOLUTION' not in open(f).read(),f
print('first search: all',N,'classes have a finished run;',len(lst)+1,'slow classes run separately, with a gap (see LOWER-24.md); 0 solutions')
import gzip
os.chdir('../recheck'); u=[l.split() for l in gzip.open('main.out.gz','rt')]
assert sorted(int(x[1]) for x in u)==list(range(11790)) and all(x[-1]=='OK' for x in u)
tot=lambda i:sum(int(x[i]) for x in u)
assert (tot(3),tot(5))==(N,7534944) and (tot(7),tot(8))==(90144*269867489,1280160*269867489) and tot(15)==0
assert 'position: 269867489 against 269867489 positions, repeated keys 0 0, common 0 ' in open('low.log').read()
print('second search: 11790 parts once each,',tot(3),'classes,',tot(13),'key matches, 0 solutions; costs 0 to 14: no common position')
