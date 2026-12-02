import json,sys
from collections import Counter
c=Counter()
for l in open(sys.argv[1]):
    r=json.loads(l); c[(r['ring'],'adm' if r['adm'] else ('noN' if r['admNoN'] else '-'),'H' if r['H'] else '-','H2' if r['H2'] else '-',r['x']['r'],str(r['x']['e']))]+=1
for k,v in sorted(c.items()): print(k,v)
