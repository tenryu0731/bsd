#!/bin/bash
# D-03 search stage 2 (resumable): s>0 curves all, s=0 curves with prob 0.1
cd /home/user/d03
for s in 301 302 303; do python3 search2.py $s 1000 30000 2000 500000 10000000000 0.1 > log.$s 2>&1 & done
python3 search2.py 401 3000 100000 2000 500000 100000000000 0.1 > log.401 2>&1 &
wait
