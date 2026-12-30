#!/bin/bash
# totals 0 to 15: 0+(0..5), 4+(2..6), 8+(3..7)
export OMP_NUM_THREADS=3
./step.sh A23s_00_05 ./mitm5s 1 0 0 5 0 2 gA.txt A23s_00_05.out
./step.sh A23s_06_10 ./mitm5s 1 4 0 4 2 2 gA.txt A23s_06_10.out
./step.sh A23s_11_15 ./mitm5s 1 5 3 4 3 2 gA.txt A23s_11_15.out
