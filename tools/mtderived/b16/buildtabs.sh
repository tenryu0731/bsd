#!/bin/bash
cd /home/user/b16
while read lab ai ps; do MEM=13 python3 mktabs.py $lab "$ai" $ps 2>&1 | grep -v Warn; done < tabjobs.txt
echo ALLDONE
