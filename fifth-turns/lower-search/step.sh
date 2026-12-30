#!/bin/bash
# step.sh NAME BIN args... : run and append to NAME.log; the program resumes from NAME.out.chunks
N=$1; shift
"$@" >> $N.log 2>&1; tail -4 $N.log
