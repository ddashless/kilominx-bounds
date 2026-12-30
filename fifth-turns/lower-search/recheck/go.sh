#!/bin/bash
# resumable: finished units are skipped; stops itself before the 2 hour job limit
./mm pos.txt "7 8 10 12 14" run main.out 0 99999 6700 >> main.log 2>&1; echo "exit $?"; tail -2 main.log; grep -c '^unit' main.out; grep SOLUTION main.out | head
