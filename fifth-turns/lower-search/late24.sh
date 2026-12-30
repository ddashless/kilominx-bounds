#!/bin/bash
# classes marked HEAVY in A23q.out: sides swapped, split 11 + (5..12), same totals 16 to 23. Resumes from the chunk log.
# class 684068 (q 12864, chunk 201) is the other way round: split 10 + (6..13), not swapped.
T0=$SECONDS; left(){ echo $((6200-(SECONDS-T0))); }
SWAP=1 CLASS=$(paste -sd, heavyall.txt) TLIM=$(left) ./step.sh A23q_heavy timeout $(($(left)+700)) ./mitm5m 1 7 4 7 5 2 gA.txt A23q_heavy.out
echo "heavy done $(sort -u -k1,1n A23q_heavy.out.chunks|wc -l) of $(wc -l < heavyall.txt)"
[ $(left) -gt 2400 ] && [ ! -s A23q_201h.out.chunks ] && CLASS=684068 ./step.sh A23q_201h timeout $(left) ./mitm5m 1 7 3 7 6 2 gA.txt A23q_201h.out
