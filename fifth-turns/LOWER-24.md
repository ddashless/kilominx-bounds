# At least 24 fifth turns

The speedsolving wiki lists 22, from Tomas Rokicki ([thread](https://www.speedsolving.com/threads/kilominx-gods-number-bounds.67278/), post 17). The count in [LOWER.md](LOWER.md) gives 23.
A move is a 72 degree turn of one face, so a 144 degree turn costs 2.

**Evidence: one complete search**, the [second search](#second-search) below. The first search, by a separately written program, also found no solution but has a gap, described [here](#gap-in-the-first-search). Both programs were written with an AI system, and nobody outside has reviewed them. The 24 is not in Lean; the 23 is.

Corrected on 30 December 2026: an earlier version of this page called both searches complete. The bound did not change.

## Result

The position in `face-turns/lower-face/gA.txt` has no solution of cost 23 or less, so God's number is at least 24.
It is the position used for the 19 in face turns, described in [../face-turns/LOWER.md](../face-turns/LOWER.md): it can be reached, and a group of 10 symmetries of the puzzle that keep one face in place leaves it unchanged.

## First search

A solution of cost d is split at a middle state. Middle states are sorted by the five corners of one face: 7,534,944 classes, of which the 10 symmetries leave 754,512 to search.
For each class, the sequences from both sides are matched on the other 15 corners, and every match is checked exactly.

| Total cost | Run, in `lower-search/logs/` | Classes |
|---|---|---|
| 16 to 23 | `A23q` (12 from solved, 4 to 11 from the position) | all except those in the next two rows |
| 16 to 23 | `A23q_heavy` (11 from the position, 5 to 12 from solved) | 99 very large classes, listed in `heavyall.txt` |
| 16 to 23 | `A23q_201` (63 classes) and `A23q_201h` (class 684068: 10 from solved, 6 to 13 from the position) | the 64 classes of chunk 201 |
| 11 to 15, 6 to 10, 0 to 5 | `A23s_11_15`, `A23s_06_10`, `A23s_00_05` | all |

Every run reports 0 solutions.

- The main run was made in many sessions and was killed several times by time or memory limits. A chunk of 64 classes is logged only when it is finished, and unfinished chunks were run again in full.
- `mitm5s.cpp` made most of the runs. `mitm5m.cpp`, used for the slow classes, accepts a list of classes and estimates their size exactly instead of by sampling. The matching code is the same.
- **Tests:** positions made from known sequences of cost 19, each searched only in the class of its known midpoint. `mitm5m` solved all eight (four with the sides swapped), and `mitm5s` solved all six, run after the search (`test_planted24.log`).

### Gap in the first search

The main run takes the middle state at cost 12 from solved. The slow classes were run with another middle state: 99 of them at cost 11 from the position, and class 684068 at cost 10 from solved. The first is the same state only for a total cost of 23, and the second never is. So a solution whose middle state (in the sense of the main run) lies in a slow class could have been missed: at cost 16 to 22 for the 99 classes, and at cost 16 to 23 for class 684068.

The bound does not depend on this. The second search treats every group in the same way, at every cost.

## Second search

It is in `lower-search/recheck/`, has its own puzzle model and its own code, and found no solution either. Nothing was sampled.

- **Costs 0 to 14** (`low.cpp`): the 269,867,489 positions within cost 7 of solved have none in common with those within cost 7 of the position.
- **Costs 9 to 23** (`mm.cpp`): a solution has a middle position at cost 5 to 12 from solved and 4 to 11 from the position. Middle positions are grouped by where corners 7, 8, 10, 12 and 14 sit, again 7,534,944 groups, 754,512 after the symmetries. In each group both sides are listed in full and compared by two filters, a 62-bit key, and then all 20 corners.
- **Coverage:** all 11,790 parts are logged once. The rows add up to exactly 90,144 and 1,280,160 times 269,867,489, as they must.
- **17 key matches, no solution.** The full positions behind them differ. About 20 were expected by chance.
- **Tests:** in 14 finished tests with planted solutions, all 14 were found: 8 at cost 23, of which 3 with an earlier build, and 6 at cost 17. A further batch at cost 17 was stopped after those 6 because it was slow. `plant.log` holds five of the eight tests at cost 23, and all six at cost 17. `low.cpp` found both planted positions at cost 14.

**What the two share:** the written description of the position (`face-turns/lower-face/recheck/position.md`) and the general idea of meeting in the middle. The author of the second search had seen a short summary of the method and coverage of the first, but had not opened its code. The corner groups and the cost split differ.

## Checking and running it

`python3 cover24.py`, in `lower-search/`, checks from the logs that the second search covers everything, and that the first one names every class. It does not see the gap in the first search, and it repeats neither.

First search, after `python3 geo.py && python3 geo2.py` in `face-turns/lower-face/` (needs numpy). Copy `geo.txt`, `geo2.txt` and `gA.txt` from there into `lower-search/`:

    g++ -O3 -march=native -fopenmp -DFIFTH mitm5s.cpp -o mitm5s
    g++ -O3 -march=native -fopenmp -DFIFTH mitm5m.cpp -o mitm5m
    ./short24.sh        # costs 0 to 15
    ./loop24.sh         # main run, stops after about 2 hours; repeat until CHUNKS LEFT is 1 (chunk 201)
    HEAVY=4 ./mitm5s 1 7 5 7 4 2 gA.txt A23q_201.out 12864 64
    ./late24.sh         # the slow classes, repeat until all are done

Second search (needs a processor with AVX-512; about 13 hours on 4 cores with 15 GB of memory):

    python3 geom.py                      # writes geom.txt
    python3 pos.py                       # builds pos.txt and checks the position
    for f in gen low mm; do g++ -O3 -march=native -pthread $f.cpp -o $f; done
    ./gen ball.bin 7 pos.txt             # 4.3 GB
    ./low pos.txt                        # costs 0 to 14
    ./go.sh                              # costs 9 to 23; repeat until main.log ends in DONE

`same.py` checks that `pos.txt` and `gA.txt` are the same position. It reads `geo.txt` in `face-turns/lower-face/`.
For this repository, file paths were changed in both sets of programs, and a step that copied logs was removed from `step.sh`. The search code was not changed. After the change all programs compile, and `geom.py`, `pos.py` and `same.py` give the same results. The searches were not run again.

## Sources

The bound of 22 is by Tomas Rokicki, as above. Meeting in the middle is a known technique, here in the style of Richard Schroeppel and Adi Shamir. The position came from our own search.
