import glob,re,collections
T=collections.Counter(); mins=[]; bad=[]
for f in sorted(glob.glob('/home/user/b13/outB/*.txt')):
    nm=f.split('/')[-1]; e1=None; vx=[]
    for l in open(f):
        m=re.match(r'e1 (\d+) vdet (\d+)',l)
        if m: e1,vd=int(m[1]),int(m[2])
        m=re.search(r'cyc_pval \((\d+), (\d+)\) lam (\S+, \S+|None) v_lam (\S+) v_H\(w,w\) (\S+) xy \d+ v\[xy\] (\d)',l)
        if m:
            a2=int(m[2]); vxy=int(m[6]); vx.append(vxy)
            if m[3]=='None': T['noncyclic', vxy]+=1; continue
            vl,vh=int(m[4]),int(m[5])
            if vl==0:
                ok = vxy==vh; T['cyclic_vlam0', ok]+=1
                if not ok: bad.append((nm,l.strip()))
            else: T['vlam>0', vxy]+=1
    if e1 is not None and vx: mins.append((nm,e1,vd,min(vx), min(vx)==min(e1,2)))
print(T); print('bad',bad)
for m in mins: print(m)
print('Q4 curves ok',sum(m[4] for m in mins),'/',len(mins))
