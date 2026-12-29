# At most 25 face turns

This goes one step below the 10 + 16 = 26 of [UPPER.md](UPPER.md) and uses the same two stages.

**Status.** Every part of the search was run in full by two separately written sets of programs, and nothing rests on a sample. See [What was repeated](#what-was-repeated). Nobody outside has reviewed this, and the step from 26 to 25 is not in Lean.

## Argument

1. **Stage A** solves the 8 corners of two adjacent faces. A "coset" is one arrangement of those 8 corners. Every position is within 10 turns for at least one of the 30 pairs of adjacent faces.
2. **Stage B** solves the other 12 corners in at most 16 turns. Exactly 288 of its positions need 16 (65 classes, `three-face/open16.txt`).
3. If stage A takes at most 9 turns, the total is at most 9 + 16 = 25.
4. A coset at 10 is called **safe** if each position in it has some 10-turn route that does not end in one of the 288. Then the total is at most 10 + 15 = 25.
5. So a position could need 26 only if its coset is unsafe for every one of the 30 face pairs. The search below leaves no such position.

## Search

Files are in `upper/removal/`.

| Part | Program | Coverage | Log |
|---|---|---|---|
| Safe cosets up to level 7 | `safe.cpp` | full | `logs/safe7.log` |
| Spread the safety up to level 10 | `spread.cpp`, `sparse.cpp` | full, 9,558,147,450 of 555,400,722,240 cosets left | `logs/spread7.log` |
| Tables of cosets within 8 and 9 turns | `spread.cpp` | full | `logs/mk9.log` |
| Try up to 8 more starting routes for each of those | `down.cpp` | full, all 24 chunks, 2,409,308,336 classes under symmetry. 5,107,980 left | `logs/down.log`, list in `data/` |

Two different finishes then show that nothing is left:

- **Join** (`join/reg25.cpp`): take the leftover cosets and those at 11 turns, and look for a whole puzzle that is on that list for all 30 face pairs. One arrangement is, and it is an odd permutation of the corners, so it cannot occur (`join/reg25.log`).
- **Every route, then 60 views** (`left.cpp`, `views.cpp`): trying every 10-turn route leaves 4,760,646 classes, with 1,371,013,586 positions that could still need 26. Each was tested from the 30 face pairs, on the position and on its inverse. Every one has a view within 9 turns (`logs/left.log`, `logs/views.log`).

## What was repeated

The second set of programs has its own puzzle model and its own tables. It was written in the same project with the same AI system, so it is not an outside review.

- **Stage A, the face-pair step and stage B**: see "Separate check" in [UPPER.md](UPPER.md#separate-check). The second program for stage B finds the same 65 classes at 16 and nothing else above 15, which is what this argument needs.
- **The leftover cosets** (`upper-removal-recheck/`): its own table of safe cosets leaves 6,651,197,928 of the 555,400,722,240 cosets, in 1,662,849,904 classes. `last.cpp` then treats every one of them:

| Pass | Classes | Safe | At 11 turns | Still open | Log |
|---|---|---|---|---|---|
| 1, two starting routes each | 1,662,849,904 | 1,605,174,510 | 1,033,867 | 56,641,527 | `last_p1.log` |
| 2, eight starting routes each | 56,641,527 | 51,893,767 | 0 | 4,747,760 | `last_p2.log` |

- **The join**: with the 4,747,760 open classes and the 1,033,867 at 11 turns, the search over all 30 face pairs leaves only the same odd permutation, so no real position (`reg25_own.log`).

The two final lists are not the same. They share 4,705,206 classes, 42,554 are only on the second and 344,900 only on the first. They need not match: each program tries a limited number of routes, and "open" only means that no safe pair was found.

**What is shared.** The join program `reg25.cpp` was run on both lists. The "60 views" finish of the first set does not use it. The text file with the 65 classes is shared too, but both programs for stage B find the same 65. An earlier sample (`join/samp.cpp`) of 8,080 cosets also agreed.

Early builds of `safe.cpp` and `down.cpp` ran only tests. The saved sources are reported to be the ones used, but this was not checked by hash.

## Checks

- The logged numbers add up: the coset counts of the spread, the 24 chunks (whose level 11 count is 4,130,141, as in `UPPER.md`), and the number of positions viewed.
- `views.cpp` was tested on random positions made with at most 9 turns, and all of them passed.

## Running it

Build each program with `g++ -O3 -march=native X.cpp -o X -lpthread` (add `-fopenmp` where it is used). A bitmap of all cosets takes 18 GB of disk.

    ./safe 4 open16.txt 7 safe7.bin 12
    ./spread 4 3 sp safe7.bin && ./sparse sp/lev1 U.sp 1        # sp/lev0 = cosets within 6 turns, from abfs
    ./down 4 open16.txt 6 dn/L 1 24 0 24                        # needs t/le8, t/le9, L7.sp and U.sp
    ./left 4 open16.txt 6 left.out 1 1000000 dn/L.*
    ./views 4 t/le9 open16.txt left.out

`data/down_left.bin.xz` holds the 24 lists `dn/L.0` to `dn/L.23` in that order; `key-format.md` describes it.
The output of `left.cpp` is not included (285,638,760 bytes, sha256 2cbf113f0ecb475a93cef9fc4ee1d234da24f59dfa989593a87af9aa27facfc2).

The second set, in `upper-removal-recheck/` (`stC.cpp` is built as `stCr`, `last.cpp` with `-std=c++20`). `r8.sh` spreads its safe cosets, `prep.sh` lists what is left and builds the tables, and `last.sh` and `last2.sh` are the two passes. They work in the folder named by `WORK` and expect `geom.txt` and `hard65.txt` from `upper/recheck/` there. The log of the level 8 step of `r8.sh` is not included. `own_open.bin.gz` and `own_l11.bin.gz` are the final lists, 8 bytes per class.
