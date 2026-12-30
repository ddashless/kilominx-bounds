# At least 19 face turns

The speedsolving wiki lists 18, from a count by xyzzy, confirmed by Herbert Kociemba ([thread](https://www.speedsolving.com/threads/kilominx-gods-number-bounds.67278/), posts 12 and 13). A move is any turn of one face.

**Evidence: one complete search**, the [second search](#second-search) below. The first search, by a separately written program, also found no solution but has a gap, described [here](#gap-in-the-first-search). Both programs were written with an AI system, and nobody outside has reviewed them.

Corrected on 30 December 2026: an earlier version of this page called both searches complete. The bound did not change.

## Result

The position in `lower-face/gA.txt` has no solution of 18 or fewer face turns, so God's number is at least 19.

The file gives, for each of the 20 corners, which of the 60 corner states (place and twist) it is in. `geo.py` writes the numbering.
The position can be reached: the arrangement is even and the twists sum to zero (`legal.py`).
It is unchanged by a group of 10 symmetries of the whole puzzle that keep one face in place.

## First search

1. A solution of d turns is split at a middle state: up to 9 turns from the position, and the rest from solved.
2. Middle states are sorted by the five corners of one face, 7,534,944 classes. The 10 symmetries leave 754,512 to search.
3. For each class, the sequences from both sides are matched on the other 15 corners. Every match is then checked exactly.

| Turns | Classes searched | Solutions | Logs in `lower-face/logs/` |
|---|---|---|---|
| 13 to 18 | all 754,512, but 3 of them in full only for 18 turns | 0 | `A18.*`, `A18x*` |
| 8 to 12 | all 754,512 | 0 | `A18s_04341.*` |
| 4 to 7 | all 754,512 | 0 | `A18s_02131.*` |
| 0 to 3 | all 754,512 | 0 | `A18s_00030.*` |

`python3 check_logs.py`, run inside `lower-face/`, checks that the logs of the first search name every class once with no solution. It does not see the gap described below. It does not repeat the search.

**The three largest classes.** Chunks 3499, 7055 and 9733 of the main run each hold one class that is thousands of times larger than usual.
Each was run by itself with the two sides swapped, and the largest was split into four parts. The other classes of those chunks were run as usual.
The logs of these runs do not name the class. They are the classes 3938656, 9986672 and 2858687, at places 223996, 451551 and 622940 in the program's order.
All six runs were repeated with the same program and these class numbers. Every count was identical to the first run, with 0 solutions (`logs/rerun_*.log`).

## Gap in the first search

The main run takes the middle state 9 turns from solved. The three largest classes were run with the two sides swapped, so there the middle state is 9 turns from the position. For a solution of 18 turns that is the same state. For 13 to 17 turns it is not. So a solution of 13 to 17 turns whose middle state (in the sense of the main run) lies in one of these three classes could have been missed.

The bound does not depend on this. The second search treats every class in the same way, at every length.

## How the main run was made

- All parts used `mitm.cpp`, but early parts used earlier builds of it. Options for logging, skipping chunks, swapping the sides and splitting a class were added between runs. The author reports that the matching code was not changed. Only the final version was kept.
- The run was stopped and continued several times. For the first 152 chunks the program had no chunk log, so their lines (marked `part1`) were added afterwards from its progress output.
- All but the last 358 chunks used other table lengths (`5 4 6 3`), which cover 12 to 18 turns.

## Tests of the program

- **Planted solutions.** Six positions were made from known 18-turn sequences (`plant.py`), and each was searched in the class of its known midpoint. A solution was found in all six (`logs/test_planted18.log`). One of the six was run with the sides swapped, after it hit the time limit in an earlier test.
- **Symmetry.** Classes that the symmetries turn into each other must give the same counts. In two groups of 10 such classes, all 10 agree on both sides (`logs/test_orbits.log`, groups listed by `orb.cpp`).
- These two tests use the same program and the same geometry files as the search.

## Second search

A second program, written without reading the first one, searched the whole claim again: every length from 0 to 18 turns, in all 60 orientations, with no sampling. It found no solution. It is in `lower-face/recheck/`.

- **Shared:** only `position.md`, which describes the faces, the corners and the position. No code, tables or logs. `same.py` checks that `position.md` and `gA.txt` are the same position. A 90-turn sequence from solved gives the position, so it can be reached.
- **Method:** any solution of at most 18 turns splits into two parts of at most 9. All 16,276,412,107,825 sequences of at most 9 turns are listed from each side, in 754,512 groups by where five corners go. Within a group the other 15 corners are compared through 64-bit hashes. Equal states always have equal hashes, so this cannot miss a solution.
- **Coverage:** all 26,912 jobs are in the log once. The sequences add up to exactly the number that `words.py` gets from a formula.
- **One hash match, not a solution.** Job 9 13 39 reports a match. The full states behind it differ (`hits.txt`), so it is a chance match. About 0.3 were expected.
- **Tests:** three positions made from 18-turn sequences were solved, each searched only in the group of its known midpoint. Complete searches of 3 + 3 turns give the same counts as a plain search. A control entry placed in both lists of every group was always found.
- **Interruptions:** the run was stopped and continued several times, and unfinished jobs were run again. Most jobs ran on a version before a change to the buffer check. One job, 52 17 27, was too large for the buffer and was run alone with a larger one.

## Running it

    cd lower-face
    python3 geo.py && python3 geo2.py          # needs numpy
    python3 legal.py
    g++ -O3 -march=native -fopenmp mitm.cpp -o mitm      # needs AVX-512 (VBMI)
    ./mitm 0 5 4 5 4 2 gA.txt out18.txt                  # 13 to 18 turns, all classes
    ./mitm 0 4 3 4 1 2 gA.txt out12.txt                  # 8 to 12
    ./mitm 0 2 1 3 1 2 gA.txt out7.txt                   # 4 to 7
    ./mitm 0 0 0 3 0 2 gA.txt out3.txt                   # 0 to 3
    SWAP=1 CLASS=2858687 ./mitm 0 5 4 5 4 2 gA.txt big.txt     # one large class

The numbers are: metric (0 = face turns), then the lengths from solved (5 + 4) and from the position (up to 5, + 4), then 2 for using the symmetries.
