# At most 26 face turns

One corner is held fixed to remove whole-puzzle rotations. The solution has two stages, 10 + 16 = 26.

## Stage A: solve the 8 corners of two adjacent faces, at most 10 turns

- All 12 faces may turn. There are 555,400,722,240 positions, and `abfs.cpp` searches all of them (`logs/abfs.log`). The maximum is 11, reached by 4,130,141 positions.
- There are 30 pairs of adjacent faces, and any pair will do. `regions.cpp` looks for a whole puzzle that needs 11 for all 30 pairs (`logs/regions.out`). Only one arrangement does, and it is an odd permutation of the corners. Every turn is an even permutation, so it cannot occur.
- So every position has some pair of adjacent faces that can be solved in at most 10 turns.

## Stage B: solve the other 12 corners, at most 16 turns

Only the 4 faces that miss the 8 solved corners turn. They reach every arrangement of the other 12 corners that is possible at all:
the group has 12!/2 x 3^11 = 42,426,848,217,600 elements, and the two stage sizes multiply to the number of positions.

**First program**
1. `stageB.cpp` runs 3,769 batches of cosets of a two-face subgroup, listing turn sequences up to length 12 and then extending inside the subgroup (`logs/stageB.log`). This can miss solutions but never invent them.
2. At 17 turns 1,199 positions were left. `b7.cpp` reran their cosets with sequences up to length 13 and left none (`logs/reX.log`).
3. At 16 turns 178,289,612 positions were left. A position and its inverse need the same number of turns, so `inv.cpp` keeps only those whose inverse was also left: 625,997, in 10,275 cosets (`data/inv16_input.bin.xz`).
4. `b7.cpp` reran these cosets, 161 batches (`logs/inv16.log`). Of the 625,997, 98 were left.
5. `mitm.cpp`, a meet-in-the-middle solver that uses no cosets, solved all 98 in 14 or 15 turns. `verify.py` replays every solution.

**Second program**
1. `three-face/c3.cpp` uses a three-face subgroup and 609 cosets, target 15 (`three-face/*.log`). It leaves 5,922,484 records (`three-face/*.xz`).
2. `tfilter.cpp` removes every position solved through its inverse or one of 4 symmetries. 126 classes are left (`open126.txt`). A separately written filter, `recheck/fin.cpp`, finds the same number.
3. `mitm.cpp` gives 14 turns for 1 class, 15 for 60 and exactly 16 for 65 (`open126_mitm.out`). `recheck/fin.cpp` agrees (`recheck/logs/fin_all.log`). The 65 are in `open16.txt`.

So stage B's maximum is exactly 16, and this split cannot give 25 by adding maxima. [UPPER-25.md](UPPER-25.md) gets to 25 in another way.

## Separate check

`recheck/` was written without reading the first program. Its model (`geom.py`) uses only which faces are adjacent, with no coordinates.
- Stage A in full (`stA.cpp`, `stA4.cpp`): the same count at every level from 0 to 11.
- The 30 face pairs (`reg.cpp`): the same single arrangement, again an odd permutation.
- Stage B in full (`stBr.cpp`): all 3,769 batches, which cover all 962,280 cosets (`recheck/logs/full.log`). Each position was tried with at most 13 turns followed by at most 2 turns of two fixed faces. 1,027,939,149 positions were left, because this misses some that need only 14 or 15.
  - `post2.cpp` settled 1,017,554,195 of them through their inverse and left 10,384,954, in 5,045,707 classes (`recheck/logs/post2.out`).
  - `solve9.cpp` solved each of those classes exactly: 1,801,983 need 14 and 3,243,659 need 15. The other 65 are the same 65 classes at 16 as above (`recheck/logs/solve9.out`, `solve9.done`).
  - The two lists of leftover positions are not included, because they take 8.2 GB and 160 MB.

`check.py` is a third model, also without coordinates. It confirms the group orders and the first levels of both stages.

## Running it

    g++ -O3 -march=native -pthread X.cpp -o X      # AVX-512 is needed for some programs
    xz -dk data/*.xz three-face/*.xz

Each program states its arguments in its first lines. `mitm.cpp`, `conv.py`, `dump.cpp` and `b7.cpp` keep some comments from the program they grew out of.
Stage A needs about 18 GB of disk per level. Both stages took hours on 4 cores.

To solve and replay the last 98 positions again (4 GB of memory, under a minute):

    cd upper
    ./mitm data/last98.txt 4 5 > solved.out && python3 verify.py data/last98.txt solved.out

To replay the 126 open classes:

    python3 conv.py three-face/open126.txt o.txt 0 && python3 verify.py o.txt three-face/open126_mitm.out
