import json, cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9)
rows=[]
for s in [25,49]:
    d=json.load(open(f'lmfdb_sha{s}_rank0.json'))['data']
    rows+=[dict(x,sha=s) for x in d if x['conductor']<=5000]
seen=set(); out=[]
for x in rows:
    iso=x['lmfdb_iso']
    if iso in seen: continue
    seen.add(iso)
    p=int(round(x['sha']**0.5))
    E=pari.ellinit(x['ainvs'])
    M=pari.ellisomat(E,0,1)  # list of curves
    curves=M[0]
    degs=[]
    for c in curves:
        Ec=pari.ellinit(pari.ellinit(c[:5] if len(c)>=5 else c))
        degs.append(int(pari.ellmoddegree(Ec)))
    dmin=min(degs)
    out.append(dict(iso=iso,sha=x['sha'],p=p,degs=degs,dmin=dmin,p_divides=(dmin%p==0)))
    print(iso,x['sha'],degs,dmin,dmin%p==0,flush=True)
json.dump(out,open('moddeg.json','w'),indent=1)
