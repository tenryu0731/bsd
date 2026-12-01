#!/bin/bash
IFS='|' read lab ai p gens <<< "$1"
o=/home/user/b16/out/A.$lab.$p.json
[ -s $o ] && exit 0
while [ ! -s /home/user/b16/tabs/T${lab}_${p}_4.txt ]; do sleep 20; done
cd /home/user/b16 && timeout 2400 python3 runA3.py $lab "$ai" "$gens" $p 7 > $o.tmp 2> $o.err && mv $o.tmp $o
