#!/bin/bash
cd /home/user/b16
while IFS='|' read lab ai p gens; do
  [ "$p" = 3 ] || continue
  o=out/B.$lab.$p.json; [ -s $o ] && continue; while [ ! -s tabs/T${lab}_${p}_4.txt ]; do sleep 20; done
  timeout 3600 python3 runB3.py $lab "$ai" "$gens" 3 7 > $o.tmp 2> $o.err && mv $o.tmp $o
done < jobsA.txt
echo BDONE
