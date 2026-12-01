import glob,re,collections
tot=collections.Counter(); bad=[]
for f in sorted(glob.glob('/home/user/b13/outA/*.txt')):
    tag=f.split('/')[-1].split('.')[0]; ratios=[]; vH=None
    for l in open(f):
        if l.startswith('vH'): vH=l.strip()
        m=re.search(r'xy%p (\d+) Rmix (\d+) ratio (\S+)',l)
        if m:
            xy,R,r=int(m[1]),int(m[2]),m[3]
            if r=='z': tot[(tag,'bothzero')]+=1
            elif r=='Z!': tot[(tag,'xy!=0,R=0')]+=1; bad.append((f,l.strip()))
            else: ratios.append(int(r)); tot[(tag,'nonzero')]+=1
    if len(set(ratios))>1: tot[(tag,'curve_inconsistent')]+=1; bad.append((f,ratios))
    elif ratios: tot[(tag,'curve_consistent')]+=1
    print(f.split('/')[-1],vH,'ratios',ratios)
print(tot); print(bad[:20])
