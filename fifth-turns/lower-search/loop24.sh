#!/bin/bash
# one 2 h session of the A23q run; restarts after an out-of-memory kill with the time that is left
export SKIPCH=,201, HEAVY=4; T0=$SECONDS
while :; do L=$((6300-(SECONDS-T0))); [ $L -lt 300 ] && break
 TLIM=$L ./step.sh A23q timeout $((L+700)) ./mitm5s 1 7 5 7 4 2 gA.txt A23q.out
 tail -3 A23q.log | grep -q 'CHUNKS LEFT\|SOL' && break
 echo "restart after kill at $SECONDS"; sleep 5; done
