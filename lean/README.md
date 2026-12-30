# Lean proofs: Kilominx bounds

The Kilominx is the 2×2×2 Megaminx: 12 faces, 20 corner pieces.

| Bound | Status in Lean |
|---|---|
| At least 23 fifth turns (the 24 in `fifth-turns/LOWER-24.md` is not in Lean) | **proved, with no count or search assumed**; trusts Lean's compiler as well as its kernel |
| At most 26 face turns | conditional: how the two stages fit together is proved, **both searches are assumed** |

# At least 23 fifth turns

One move is a fifth turn (72 degrees) of one face, either way.

    theorem Kilominx.at_least_23 : GodsNumberAtLeast 23

The theorem has no hypotheses. It says that some position needs at least 23 moves.

## What has to be trusted

The count is too large for Lean's kernel, so this is **not** a kernel-only proof.
It is checked with `native_decide`: Lean compiles the program, runs it, and accepts the answer. Some small tables are checked the same way.

So the result relies on Lean's kernel and also on Lean's compiler, its runtime (with the GMP number library), and the C compiler that comes with Lean.
Lean reports this as the axiom `Lean.ofReduceBool`. The other axioms are the three standard ones: `propext`, `Classical.choice` and `Quot.sound`.
There is no `sorry` and no axiom of our own.

That the counting program is right is proved in Lean: `lower_bound` says that if the program answers yes for `d`, some position needs more than `d` moves. This proof uses the small tables, but not the count.

A reader also has to check that `Kilominx/Defs.lean` describes the real puzzle. The file is short and written to be read.

## The argument

1. Track five corner pieces. Positions fall into classes by where these five are, up to rotating the whole puzzle.
2. The class chosen here has at least `15!/2 · 3^14 = 3127282982119296000` different reachable positions (`Class.lean`).
3. Every sequence of moves can be put in a normal form of layers of commuting turns that is no longer than the sequence (`Layers.lean`).
4. The program counts the normal forms of at most 22 moves that solve the five pieces from the chosen class (`Engine.lean`). There are 2520312076132642840, or fewer than there are positions. So some position needs 23.

The program never lists the sequences. It keeps a table of counts for each number of moves, and gets the next table from the last six.
Rotating the puzzle, and turning the solved face with its five pieces, leave the counts unchanged. That leaves about 1.5 million arrangements of the five pieces.

The C++ program `fifth-turns/lower/count_a.cpp` gives the same number, and a second one with a different method agrees modulo the prime 2147483647. Lean's proof uses neither.

# At most 26 face turns

One move is a turn of one face by any amount.

**The bound of 26 is not proved outright in Lean.** It rests on two large searches, and both are hypotheses.

| Theorem | Statement |
|---|---|
| `Kilominx.stages_add` | if `StageA a` and `StageB b`, then every position can be solved in at most `a + b` face turns |
| `Kilominx.at_most_26` | the same with `a = 10` and `b = 16` |

## What is assumed

- **`StageA 10`**: from every position, at most 10 face turns solve the 8 corners of some pair of adjacent faces, relative to each other.
- **`StageB 16`**: if the 8 corners of faces 0 and 1 are solved, at most 16 face turns solve the puzzle.

These are the results of the searches described in `face-turns/UPPER.md`. The searches did not use Lean.
That the searches looked at every position these two statements speak about is part of what is assumed.
In particular, Lean does not check that the other 12 corners always have an even arrangement and total twist zero.

## What Lean checked

Stage A may end with any of the 30 pairs of adjacent faces, but stage B was searched for one pair only.
`Upper.lean` proves that this is enough: a rotation of the whole puzzle carries turns to turns and solved positions to solved positions.

# Credits

- **Tomas Rokicki** (rokicki) gave the previous lower bound of 22 fifth turns, by counting sequences: [Kilominx God's number bounds](https://www.speedsolving.com/threads/kilominx-gods-number-bounds.67278/), post 17.
- Counting separately for each arrangement of a few corners is an idea from **Ethan Stanwood**: [Counting lower bounds for God's number of the 4x4x4 Rubik's Cube](https://github.com/jamf999/rubik-4x4-gods-number-lower-bounds). That text says that **Chi-Hsuan Lee** [announced the same kind of count first](https://github.com/0xseanlee/rubik-4x4-lower-bounds).

# Files

| File | Content |
|---|---|
| `Defs.lean` | the puzzle, and what the bounds mean |
| `Lists`, `Basic`, `Data` | small facts and tables |
| `Layers.lean`, `Count.lean` | normal forms |
| `Class.lean`, `Spin.lean`, `SpinTables.lean` | the chosen class, and rotations of the puzzle |
| `Fast.lean`, `Engine.lean` | the counting program |
| `Sound.lean`, `Main.lean` | the program is right |
| `Runs/Count22.lean` | the count |
| `Upper.lean` | the two stages of the upper bound |
| `Final.lean` | the final theorems, and the axioms they use |
| `lakefile.lean` | build settings; the count is kept uncompiled there, because loading a compiled run would repeat it |

# Build

Install [Lean](https://lean-lang.org) through `elan`, then:

    lake build

The whole build took 73 minutes on 4 processors with 15 GB of memory; almost all of it is the count. No library is needed.
The version is fixed in `lean-toolchain` (4.10.0); newer versions have not been tried.
`gen.py` writes `Kilominx/Data.lean` (`python3 gen.py > Kilominx/Data.lean`). It is not trusted: Lean checks every entry it uses.
