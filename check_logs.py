"""Fast check of the arithmetic in the saved logs: nothing missing, nothing counted twice. It does not rerun a search.
Run from this folder: python3 check_logs.py"""
import glob, lzma, struct
from math import factorial as f
N = f(20) // 2 * 3**19 // 60
A = 20 * f(19) // f(12) * 3**8 // 60                     # places and twists of 8 corners, up to rotation
B = f(12) // 2 * 3**11                                   # the other 12 corners
assert A * B == N == 23563902142421896679424000 and B == 962280 * 44089920
print('stage sizes multiply to the number of positions', N)
lev = [int(l.split()[1]) for l in open('face-turns/upper/logs/abfs.log') if l[0].isdigit()]
assert sum(lev) == A and len(lev) == 12
print('stage A: levels 0 to 11 add up to', A)
ids = [int(l.split()[0]) for l in open('face-turns/upper/logs/stageB.log')]
assert sorted(ids) == list(range(3769)); print('stage B, first program: each of 3,769 batches logged once')
print('  positions left at 17:', sum(int(l.split()[3]) for l in open('face-turns/upper/logs/stageB.log')), '; log of their rerun:', open('face-turns/upper/logs/reX.log').read().strip())
ids = [int(l.split()[0]) for l in open('face-turns/upper/logs/inv16.log')]
assert sorted(ids) == list(range(161)); print('  rerun for 16: each of 161 batches logged once')
w = [l.split() for l in open('face-turns/upper/logs/last.out') if l[0] in 'EL']
lens = [int(x[3]) for x in w if x[0] == 'L']; assert len(lens) == 98 and max(lens) <= 16
print('  98 last positions solved, longest', max(lens))
left = lzma.open('face-turns/upper/data/inv16_input.bin.xz').read(); assert len(left) == 8 * 625997
last = open('face-turns/upper/data/last.bin', 'rb').read()
S = {left[i:i+8] for i in range(0, len(left), 8)}; T = {last[i:i+8] for i in range(0, len(last), 8)}
assert len(S & T) == 98; print('  rerun left', len(T), 'positions, of which', len(S & T), 'were on the list of 625,997')
idx, rec = [], 0
for p in glob.glob('face-turns/upper/three-face/*_*.log'):
    for l in open(p):
        x = l.split(); idx.append(int(x[2])); rec += int(next((y for y in x if y.startswith('15:')), '15:0')[3:])
size = 0                                                 # a record is 4 numbers of 32 bits, the last is the level
for p in glob.glob('face-turns/upper/three-face/*.xz'):
    size += sum(x == 15 for x in memoryview(lzma.open(p).read()).cast('I')[3::4])
assert size == rec
assert sorted(idx) == list(range(609)); print('stage B, second program: each of 609 cosets logged once;', rec, 'left at 15 in the logs,', size, 'in the saved records')
h = [int(l.split()[3]) for l in open('face-turns/upper/three-face/open126_mitm.out') if l[0] == 'E']
print('  lengths of the 126 open classes:', {k: h.count(k) for k in sorted(set(h))})

# separate recheck of stage B
R = 'face-turns/upper/recheck/logs/'
b = [l.split() for l in open(R + 'full.log')]
assert sorted(int(x[1]) for x in b) == list(range(3769))
for x in b: assert x[0] == 'batch' and x[2] == 'end' and x[4] == 'cosets'
end = sorted(int(x[3]) for x in b)[-1]; assert end == 8 * 1027939149
t = open(R + 'post2.out').read(); assert 'batches 3769 of 3769, cosets covered with symmetry 962280 of 962280, list 1027939149' in t and 'COMPLETE' in t
n, blocks = {}, []
for l in open(R + 'solve9.done'):
    if l.startswith('block'):
        x = l.split(); blocks.append(int(x[1]))
        for y in x[2:]:
            if ':' in y: k, v = y.split(':'); n[int(k)] = n.get(int(k), 0) + int(v)
assert sorted(blocks) == list(range(2523)) and n == {14: 1801983, 15: 3243659, 99: 65} and sum(n.values()) == 5045707   # 99: the known classes at 16
print('stage B, separate recheck: each of 3,769 batches logged once; 5,045,707 classes solved, 65 at 16')

# separate recheck of the step from 26 to 25
import gzip, re
R = 'face-turns/upper-removal-recheck/'
assert 'ALL outside T10: classes 1662849904, cosets 6651197928' in open(R + 'last_list.log').read()
def passes(f): return [[int(v) for v in re.fullmatch(r'batch (\d+) classes (\d+) cosets (\d+) safe (\d+) open (\d+) level11 (\d+) \(cosets (\d+)\) routes \d+ noroute 0 .* OK', l.strip()).groups()] for l in open(R + f)]
p1, p2 = passes('last_p1.log'), passes('last_p2.log'); tot = lambda p, i: sum(x[i] for x in p)
assert [x[0] for x in p1] == list(range(10)) and all(x[1] == x[3] + x[4] + x[5] for x in p1 + p2)
assert tot(p1, 1) == 1662849904 and tot(p1, 2) == 6651197928 and tot(p1, 6) == lev[11] and tot(p2, 1) == tot(p1, 4)
sizes = [len(gzip.open(R + f).read()) // 8 for f in ('own_open.bin.gz', 'own_l11.bin.gz')]
assert sizes == [tot(p2, 4), tot(p1, 5)] and 'survivors that are real positions: 0' in open(R + 'reg25_own.log').read()
print('26 to 25, separate recheck:', tot(p1, 1), 'classes treated,', sizes[0], 'open and', sizes[1], 'at 11 turns go into the join, 0 real positions left')

# fifth turns, upper bound
t = open('fifth-turns/upper-fifth/logs/abfs5_first.log').read().split('\n') + open('fifth-turns/upper-fifth/logs/abfs5.log').read().split('\n')
lev = {int(l.split(':')[0]): int(l.split()[1]) for l in t if l[:1].isdigit()}
assert sorted(lev) == list(range(15)) and sum(lev.values()) == A
print('fifth turns, stage A: levels 0 to 14 add up to', A)
idx, left = [], {20: 0, 21: 0, 22: 0}
for l in open('fifth-turns/upper-fifth/logs/B3.log'):
    x = l.split(); idx.append(int(x[2]))
    for y in x[3:]:
        if ':' in y and int(y.split(':')[0]) in left: left[int(y.split(':')[0])] += int(y.split(':')[1])
assert sorted(idx) == list(range(609)) and left[21] == 26 and left[22] == 0
print('fifth turns, stage B: each of 609 cosets logged once; left at 20, 21, 22:', *left.values())
h = [int(l.split()[3]) for l in open('fifth-turns/upper-fifth/logs/m21chk.out') if l[0] == 'E']
assert len(h) == 26 and 0 <= min(h) and max(h) <= 21; print('  the 26 solved, longest', max(h))
import subprocess, sys
print('fifth turns, separate recheck:'); print(subprocess.run([sys.executable, 'tally.py'], cwd='fifth-turns/upper-fifth/recheck', check=True, capture_output=True, text=True).stdout.rstrip())
assert '26367506' in open('fifth-turns/upper-fifth/recheck/a2.log').read() and 'left 0 ' in open('fifth-turns/upper-fifth/recheck/a2.log').read().splitlines()[-1]
print(subprocess.run([sys.executable, 'rep.py', 'last26.txt'], cwd='fifth-turns/upper-fifth/recheck', check=True, capture_output=True, text=True).stdout.rstrip())
print('fifth turns, lower bound of 24:'); print(subprocess.run([sys.executable, 'cover24.py'], cwd='fifth-turns/lower-search', check=True, capture_output=True, text=True).stdout.rstrip())
