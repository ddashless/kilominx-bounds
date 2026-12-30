# Checks that the saved logs of the first search name every class once with no solution. It does not repeat the search.
# It does not see the gap in three classes that ../LOWER.md describes; the complete search is the one in recheck/.
import collections
N, CH = 754512, 64
T = (N + CH - 1) // CH
def rows(n): return [l.split() for l in open('logs/' + n + '.out.chunks')]
def covered(n):
    r = rows(n); c = collections.Counter(int(x[0]) // CH for x in r)
    assert all(x[1] == '64' and x[3] == '0' for x in r) and max(c.values()) == 1
    return set(c)
gap = {3499: ('A18x', 60), 7055: ('A18x7055', 31), 9733: ('A18x9733', 28)}   # chunk: (log name, place of the big class)
main = covered('A18')
assert set(range(T)) - main == set(gap)
for ch, (n, k) in gap.items():
    a, b = rows(n + '_a'), rows(n + '_b')
    parts = [n + f'_h{i}' for i in range(4)] if ch == 7055 else [n + '_heavy']
    assert sorted(int(x[0]) for x in a + b) == [ch * CH + i for i in range(64) if i != k]
    assert all(x[3] == '0' for x in a + b + sum(map(rows, parts), []))
    for p in parts: assert 'SOL 0' in open(f'logs/{p}.log').read()
print('13 to 18 turns:', len(main), 'chunks +', len(gap), 'chunks in parts =', T, ', 0 solutions')
for n, s in (('A18s_04341', '8 to 12'), ('A18s_02131', '4 to 7'), ('A18s_00030', '0 to 3')):
    assert covered(n) == set(range(T)); print(s, 'turns:', T, 'chunks, 0 solutions')
print('first search only; it has a gap in 3 classes, see ../LOWER.md. The complete search is in recheck/')
