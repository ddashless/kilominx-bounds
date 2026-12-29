#!/bin/bash
# resumable: level 8 search in units of 16 parts, merged into the level 8 table (S/L0.bin) every 64 parts, then spread to level 10
cd "${WORK:-.}"; exec 8>lock8; flock -n 8 || exit 0
[ -f S/t8.ok ] || exit 1
touch S/units
for u in $(seq 0 15); do
  grep -qx "u$u" S/units && continue
  for f in S/e8.*; do [ -f $f ] && truncate -s $(( $(stat -c %s $f)/5*5 )) $f; done
  ./rem8 hard65.txt 2 4 256 $((u*16)) $((u*16+16)) S/l6.bin S/e8 >> S/rem8.log 2>&1 || exit 2
  echo u$u >> S/units
  if [ $((u%4)) = 3 ]; then ./merge S/L0.bin S/e8 >> S/merge.log 2>&1 && rm -f S/e8.* || exit 3; fi
done
if ls S/e8.* >/dev/null 2>&1; then ./merge S/L0.bin S/e8 >> S/merge.log 2>&1 && rm -f S/e8.* || exit 3; fi
if [ ! -f S/t9.ok ]; then rm -f S/prog; touch S/t9.ok; fi
./stCr S 4 $([ "$(grep -c '^9 ' S/prog 2>/dev/null)" = 22 ] && echo 9 || echo 8) 10 > S/dil8.$(date +%s).log 2>&1
