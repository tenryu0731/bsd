import json,glob,sys
res=[]
for f in sorted(glob.glob(sys.argv[1])): res+=json.load(open(f))
bad_h=0; tot_h=0; bad_R=0; tot_R=0; div=[]; byN={}
for r in res:
    p=r['p']; mine=r['mine']
    if None in mine: continue
    for a,b in zip(r['hp'],mine):
        tot_h+=1
        if (a+2*b)%p: bad_h+=1
    h1,h2,h3=mine; b12=(h3-h1-h2)*pow(2,-1,p)%p
    det=(h1*h2-b12*b12)%p
    Rn=r['Rn'] if r['vR']==2 else 0
    tot_R+=1
    if (Rn-4*det)%p: bad_R+=1
    if r['vR']>=3: div.append((r['N'],p,r['vR']))
    byN.setdefault(r['N'],[0,0.0]); byN[r['N']][0]+= (r['vR']>=3); byN[r['N']][1]+=1/p
print('curves',len(byN),'heights: mismatches',bad_h,'/',tot_h,'  regulators: mismatches',bad_R,'/',tot_R)
print('p | Reg/p^2 cases (N,p,vR):',div)
print('observed',len(div),'expected sum 1/p over tested (N,p):',round(sum(v[1] for v in byN.values()),2))
print('per curve observed/expected:',{N:(v[0],round(v[1],2)) for N,v in byN.items()})
