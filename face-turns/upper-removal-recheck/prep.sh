#!/bin/bash
# lists the leftover cosets, then rebuilds my own tables: within 8 (D/L0.bin), within 9 (D/L1.bin), filter for within 7
cd "${WORK:-.}"; set -e
if ! grep -q "^ALL" X/x.log 2>/dev/null; then ./last x S/L0.bin X > X/x.log 2>&1; fi
grep -q "cosets 6651197928," X/x.log || { echo WRONG COUNT; exit 4; }
rm -f S/L0.bin
[ -f D/a.ok ] || { ./stCr D 4 0 8 > D/a.log 2>&1; touch D/a.ok; }
[ -f D/f.ok ] || { ./last f D/L1.bin D/f7.bin > D/f.log 2>&1; grep -q "^ALL" D/f.log; touch D/f.ok; }
./stCr D 4 8 9 > D/b.$(date +%s).log 2>&1
echo PREP DONE
