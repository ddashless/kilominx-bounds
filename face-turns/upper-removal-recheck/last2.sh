#!/bin/bash
# pass 2: eight level 9 neighbours for the cases pass 1 left open
cd "${WORK:-.}"; ./last d D/L1.bin D/L0.bin D/f7.bin S/l6.bin hard65.txt W/p2 8 57000000 10 W/p1/open.{0..9} >> W/p2.out 2>&1; echo "exit $?"; tail -2 W/p2.out
