#!/bin/bash
# copy local outputs to the project mount every 5 min
while true; do mkdir -p /mnt/project-files/bsd-research/trackD/d05/out; cp /home/user/d05/out/*.tsv /home/user/d05/out/*.out /mnt/project-files/bsd-research/trackD/d05/out/ 2>/dev/null; sleep 300; done
