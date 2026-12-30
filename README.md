# Kilominx: God's number is 19 to 25 face turns, and 24 to 34 fifth turns

The Kilominx is the 2x2x2-style Megaminx: 20 corners, no edges, 23,563,902,142,421,896,679,424,000 positions.

| Metric | Bound | Previously listed | Here | Proof | In Lean 4 |
|---|---|---|---|---|---|
| Face turns (FTM): any turn of a face counts as 1 | lower | 18 | **19** | [face-turns/LOWER.md](face-turns/LOWER.md) | no |
| Face turns | upper | 31 | **25** | [face-turns/UPPER-25.md](face-turns/UPPER-25.md), on top of [face-turns/UPPER.md](face-turns/UPPER.md) | no, only the weaker 26, with both searches assumed |
| Fifth turns (5thTM): each 72 degree turn counts as 1 | lower | 22 | **24** | [fifth-turns/LOWER-24.md](fifth-turns/LOWER-24.md) | no, only the weaker 23, with no count assumed ([fifth-turns/LOWER.md](fifth-turns/LOWER.md)) |
| Fifth turns | upper | 42 | **34** | [fifth-turns/UPPER.md](fifth-turns/UPPER.md) | no |

Listed bounds: [speedsolving wiki](https://www.speedsolving.com/wiki/index.php/God%27s_Algorithm), read on 26 December 2026.
They come from [this thread](https://www.speedsolving.com/threads/kilominx-gods-number-bounds.67278/): the 18 is by xyzzy, and the 31, 22 and 42 are by Tomas Rokicki. See [Credits](#credits).

**Status.** These are computer proofs. Nobody outside has reviewed them. The programs, the Lean files and this text were written with an AI system.
What each step rests on is stated below and in the proof files.

## What is where

- `face-turns/`: `upper/removal/` has the 25 and `upper-removal-recheck/` its recheck. The rest of `upper/` is the earlier 26. `lower-face/` has the 19
- `fifth-turns/`: `lower-search/` has the 24, `lower/` the earlier 23 and `upper-fifth/` the 34. Some of its programs use `face-turns/upper/geo.h`, and stage B uses `face-turns/upper/three-face/c3.cpp`
- [lean/README.md](lean/README.md): the Lean files for both metrics

## How sure is each part?

| Step | Evidence |
|---|---|
| Upper, from 26 to 25 | Run in full by two separately written sets of programs, nothing sampled. They share the join program (`reg25.cpp`), but the first set also reaches 25 by a second finish that does not use it |
| Upper, stage A at most 10 | Complete search. A second program, with its own puzzle model, gives the same count at every level and the same result for the face-pair step |
| Upper, stage B at most 16 | Two complete searches by different programs, but **both use the same geometry file** (`face-turns/upper/geo.h`). That file's turns were checked against two separate models |
| Upper, fully separate second run of stage B | Done. A third program with its own puzzle model covered all 42,426,848,217,600 positions and found the same maximum of 16 and the same 65 classes |
| Upper in fifth turns (34) | Both stages searched in full by two separately written sets of programs. Both use cosets of a three-face subgroup. See [fifth-turns/UPPER.md](fifth-turns/UPPER.md) for what the second one knew about the first |
| Lower in face turns (19) | One complete search (`lower-face/recheck/`). An earlier, separately written search also found no solution, but it missed some cases in 3 of its 754,512 classes. They share only the description of the position |
| Lower in fifth turns (24) | One complete search (`lower-search/recheck/`), nothing sampled. An earlier, separately written search also found no solution, but it missed some cases in 100 of its 754,512 classes. They share only the description of the position |
| Lower in fifth turns (23, by counting) | Two programs with different methods agree on the total and, modulo a prime, on the complete list of class counts |
| Lower, fifth turns (23), in Lean 4 | **Proved in Lean with no count or search assumed.** The count runs as compiled code through `native_decide`, so the proof also trusts Lean's compiler. It gives the same number as `fifth-turns/lower/count_a.cpp`, 2520312076132642840 |
| Upper, face turns (26, not 25), in Lean 4 | **Conditional.** Lean checks that the two stages add up to 26 for any of the 30 face pairs. Both searches are assumed. The step to 25 is not in Lean |
| Lower, face turns (19), lower, fifth turns (24), and upper, fifth turns (34), in Lean 4 | Not done |

## Quick check

`python3 check_logs.py` checks the arithmetic in the saved logs in under a minute: stage sizes, every batch present once, leftovers accounted for.
It does not repeat the searches.

Checksums and the three large files that are not included are in [DATA.md](DATA.md).

## Credits

Names are the ones shown on the posts. None of these people took part in this work or has reviewed it.

- **xyzzy**: the previous lower bound of 18 face turns ([thread](https://www.speedsolving.com/threads/kilominx-gods-number-bounds.67278/), post 12, February 2018). **Herbert Kociemba** confirmed it with his own count (post 13). xyzzy's first upper bound (post 1, December 2017) already used the group that turns three faces, as the searches here do. **Ben Whitmore** solved that group in full, as **qqwref** reports in post 8.
- **Tomas Rokicki** (rokicki): the previous bounds of 31 face turns, and 22 and 42 fifth turns (post 17, May 2021). His way of solving in stages with one corner held fixed was the starting point for the upper bounds here.
- **Ethan Stanwood** and **Chi-Hsuan Lee**: the method behind the 23, counting sequences separately for each arrangement of a few corners. It comes from Stanwood's [Counting lower bounds for God's number of the 4x4x4 Rubik's Cube](https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds) (December 2026), which says that Lee [announced the same kind of count first](https://github.com/0xseanlee/rubik-4x4-lower-bounds). New here is its use on the Kilominx.
- **Tomas Rokicki, Herbert Kociemba, Morley Davidson and John Dethridge**: searching whole cosets at a time and extending them by the moves of the subgroup, known from their [proof for the 3x3x3](https://www.cube20.org/).

The split into 8 and 12 corners, the way the last hard cases are avoided to reach 25, and the position behind the 19 and the 24 were worked out for this project without a source. Someone may have published them before. All programs were made for this project. No code or tables were copied.
