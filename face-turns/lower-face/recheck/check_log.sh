#!/bin/bash
# Final totals of the search log. Expect: 26912 jobs, 26912 distinct, 754512 buckets, both sums 16276412107825, 1 hit, 0 sides-differ.
awk '/^job/{n++;k=$2" "$3" "$4; if(!(k in s)){s[k]=1;d++} f+=$6;l+=$12;r+=$14;h+=$16; if($8!=$10||$12!=$14)x++} END{printf "jobs %d distinct %d buckets %d left %.0f right %.0f hits %d sides-differ %d\n",n,d,f,l,r,h,x+0}' "$(dirname "$0")/main.log"
