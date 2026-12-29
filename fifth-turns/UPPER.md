# At most 34 fifth turns

A 72 degree turn costs 1 and a 144 degree turn costs 2. The two stages are the same as in [the face-turn proof](../face-turns/UPPER.md), now 13 + 21 = 34.

**Status.** Both stages were searched in full, and then repeated in full by separately written programs. Nothing was sampled. Nobody outside has reviewed this, and it is not in Lean.

## Stage A: solve the 8 corners of two adjacent faces, at most 13

- `abfs5.cpp` searches all 555,400,722,240 positions (`logs/abfs5_first.log`, then `logs/abfs5.log` after a restart at level 10). The maximum is 14, reached by 26,367,506 positions.
- `regions5.cpp` looks for a whole puzzle that needs 14 for every pair of adjacent faces. After 9 of the 30 pairs none is left (`logs/regions5.log`). So some pair can always be solved in 13.

## Stage B: solve the other 12 corners, at most 21

- The program is `../face-turns/upper/three-face/c3.cpp`, without `FTM=1`. It covers the 42,426,848,217,600 positions as 609 cosets of a three-face subgroup, one from each mirror pair (`logs/B3.log`). All 609 are logged once.
- It lists turn sequences up to cost 15 for 283 cosets and up to 17 for the other 326, then extends inside the subgroup. This can miss solutions but never invent them.
- Nothing is left at 22. At 21, 26 positions are left. `flt.cpp` found that each of them has an image under symmetry or inversion that was reached.
- `mitm5.cpp`, a separate meet-in-the-middle solver, also solves all 26 directly, in 20 or 21 (`logs/m21chk.out`). `verify5.py` replays the solutions.

Adding maxima on this split probably cannot give 33: of 202 classes left at 20, `mitm5.cpp` found no solution of cost 20 or less for 153 (`logs/m20try.out`).
That is not a proof that stage B needs 21, because its table stores 59-bit fingerprints of positions, and a clash could hide a solution. The 34 does not depend on this.

## Second run

`recheck/` repeats both stages with other code. Its geometry is computed from the coordinates of a dodecahedron (`geo.py`).

- **Stage A** (`a.cpp`): all 555,400,722,240 positions are reached by 14, and exactly 26,367,506 need 14, the same number as above. `j.cpp` finds no position that needs 14 for all 30 face pairs (`j.log`). It ignores the parity and twist rules, which can only make the test stricter.
- **Stage B** (`b.cpp`): the 42,426,848,217,600 positions are split into 1,188 parts, or 609 after using a mirror symmetry. Three passes with longer and longer turn sequences left 183,368, then 2,559, then 26 positions (`b.log`, `b2.log`, `b3.log`). Being left in a pass does not mean needing more than 21.
- `s.cpp` solved the last 26 directly: 1 in 19, 22 in 20 and 3 in 21 turns. `rep.py` replays them.
- **Checks:** a slow model with its own dodecahedron (`small.py`, `smallb.py`) gives the same counts for levels 1 to 5 of stage A and 1 to 6 of stage B. The face-pair search found all 200 planted positions. `tally.py` checks that each pass covers all 609 parts and that the sizes add up.

**How separate is it?** No code is shared, and the first program's code and method notes were not opened. Its author was given only the definitions of the two stages. A few facts about the first result still reached them: that it also used 609 cosets of a three-face subgroup, that stage B needs 21, and the counts left near the end. Both programs do use cosets of a three-face subgroup. The split into 13 + 21 comes from the first result. Both were written in the same project with the same AI system.

## What has not been checked

- The runs show that 21 is enough for stage B, not that it is needed.
- The first run's files of positions left at 20 and 21 are not included. `cov.py` compared them with the logged counts.
- For the first run, the coordinate-free model in `../face-turns/upper/check.py`, with this metric, gives the same counts for levels 0 to 5 of stage A and 0 to 7 of stage B.

## Running it

    g++ -O3 -march=native -pthread X.cpp -o X
    CAP=100000000 DL=20 NC=13 ./c3 22 17 0 609 4 out      # stage B; about 11 GB of memory, about 12 hours on 4 cores

Stage A needs about 54 GB of disk. To replay the last 26 solutions:

    cd upper-fifth
    python3 verify5.py logs/t21c.txt logs/m21chk.out 21

The second run needs AVX-512, 15 GB of memory and 55 GB of disk:

    cd upper-fifth/recheck
    for p in a b j s; do g++ -O3 -march=native -fopenmp -o $p $p.cpp; done
    ./a 6 > a.log; ./a 14 > a2.log                 # stage A; the second call continues the first
    ./j 0 > j.log; ./j 200 >> j.log                # face pairs, then with 200 planted positions
    ./b 8 14 15 21 b.log 0 609 6900                # stage B, pass 1; repeat until all 609 parts are logged
    grep "LEFT 0 " b.log > b2.log; ./b 8 13 16 21 b2.log 0 609 5400
    grep "LEFT 0 " b2.log > b3.log; ./b 9 14 17 21 b3.log 0 609 5400
    ./s b3.log.left 10 > last26.txt; python3 rep.py last26.txt; python3 tally.py

`b2.log` and `b3.log` start with the lines of the parts that the pass before had closed.
