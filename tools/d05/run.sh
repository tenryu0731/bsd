#!/bin/bash
# restart gen3.py after every MAXC curves (works around cypari2 memory growth)
s=$1
while true; do QS=0.005 MAXC=30000 python3 gen3.py $s 20 150 1e8 1e11 G >> out/log.G$s 2>&1; done
