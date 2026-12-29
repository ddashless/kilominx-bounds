# Second search for the bound of 19

A separately written program searched the whole claim again and found no solution of 18 or fewer turns.
The full text is in [../../LOWER.md](../../LOWER.md).

    python3 same.py                     # same position as ../gA.txt; needs numpy
    python3 geom.py                     # the 90-turn sequence gives the position
    python3 words.py                    # number of sequences, from a formula
    xz -dk main.log.xz && bash check_log.sh
    g++ -O3 -march=native -pthread -o join join.cpp        # needs AVX-512BW and 15 GB of memory
    python3 export.py gP.txt P
    ./join gP.txt 5 4 new.log 4 99999999                   # about 5 hours on 4 cores

Job 52 17 27 needs a larger buffer: build with `-DLGCAP=30` and run it again on the same log, which skips finished jobs.
`tests/r1.txt` to `r3.txt` are positions made from known 18-turn sequences: `./join tests/r1.txt 5 4 t.log 1 plant`.
