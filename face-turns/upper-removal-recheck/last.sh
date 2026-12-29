#!/bin/bash
# pass 1: two level 9 neighbours per case; resumable by batch
cd "${WORK:-.}"; mkdir -p W/p1; L=(); for c in $(seq 0 21); do for k in 0 1 2 3; do L+=(X/x.$c.$k); done; done
./last d D/L1.bin D/L0.bin D/f7.bin S/l6.bin hard65.txt W/p1 2 180000000 1000 "${L[@]}" >> W/p1.out 2>&1; echo "exit $?"; tail -2 W/p1.out
