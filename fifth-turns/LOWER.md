# At least 23 fifth turns

A stronger bound of 24 is in [LOWER-24.md](LOWER-24.md). This page is the count behind the 23, which is also proved in Lean.

The speedsolving wiki lists 22, from Tomas Rokicki's plain count ([thread](https://www.speedsolving.com/threads/kilominx-gods-number-bounds.67278/), post 17, May 2021).
A move is a 72 degree turn of one face, so a 144 degree turn costs 2.

## Argument

Counting by classes of corner arrangements is not our idea. It comes from Ethan Stanwood's [work on the 4x4x4](https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds), which says that Chi-Hsuan Lee [announced such counts first](https://github.com/0xseanlee/rubik-4x4-lower-bounds).

1. **Positions.** Hold one corner fixed to remove whole-puzzle rotations. There are 20!/2 * 3^19 / 60 =
   23563902142421896679424000 positions.
2. **Classes.** Take the held corner and the other four corners of one face. Sort positions by where those four
   corners are and how they are twisted. There are 57*54*51*48 = 7534944 classes. The other 15 corners are free
   apart from parity and total twist, so every class holds exactly
   F = 15!/2 * 3^14 = 3127282982119296000 positions.
3. **Move sequences.** Every position solvable in cost d is reached by a sequence of cost d in which turns of the
   same face are merged and commuting turns (non-adjacent faces) are put in a fixed order. Counting each such
   sequence once gives 53171113504031975210699825 of cost at most 22, matching
   5.317111350403234e25 in Rokicki's post to double precision. That is 2.256 times the number of positions, so the plain count
   stops at 22.
4. **Uneven spread.** Count the same sequences separately by the class they end in. The least-hit class receives
   W = 2520312076132642840 sequences of cost at most 22, and W / F = 0.8059.
5. W < F, so at least F - W = 606970905986653160 positions of that class need more than 22. The bound is 23.

27046 of the 7534944 classes have fewer sequences than positions.

## How the count is made

Let u_f be the operator that applies the turns of face f, weighted by cost. The generating function of the sequences
is the inverse of the sum, over sets K of pairwise commuting faces, of the product of (E_f^-1 - 1) for f in K, with
E_f = 1 + u_f. There are 12 single faces, 36 commuting pairs and 20 commuting triples. Clearing denominators
gives a linear recurrence that acts on the vector of class counts.

## Programs

- `count_a.cpp`: the recurrence above, in 128-bit integers, which cannot overflow because all counts are below 2^128.
  Reads `geo.txt`, written by `geo.py`.
- `count_b.cpp`: a different method. It tracks which faces could be turned last (69 sets), uses its own corner model
  and works modulo the prime 2147483647.

```
cd lower
python3 geo.py
g++ -O3 -march=native -fopenmp -DEXACT count_a.cpp -o count_a
g++ -O3 -march=native -fopenmp count_b.cpp -o count_b
PR=2147483647 ./count_a 1 22 1 2 3 4          # corners 0 (held) to 4 share a face
FACE=1 FIND=720852238 ./count_b 1 22 1 1 1 1  # 720852238 = W mod 2147483647
```

Each took 5 to 12 minutes on 4 cores and up to about 8 GB of memory.

## Checks

- Both programs give the same total number of sequences, and it matches an exact count that ignores classes (`minx.py`).
- With four corners tracked instead of five, the full sorted lists of class counts agree modulo 2147483647, in both metrics.
- With five corners, the case used here, both programs print the same 64-bit fingerprint of the full sorted list of class counts modulo 2147483647
  (149896e86269b7dc, see `logs/`). So the complete lists agree modulo that prime. W modulo the prime occurs in 10 classes.
- Nobody outside has reviewed this.
