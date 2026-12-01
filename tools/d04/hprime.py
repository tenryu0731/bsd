# H' test on fresh data only (rows written after 10:03Z, split_1005.txt): e = v3(det G) - 2, Sha9 < Sha1 one-sided MWU
import glob
from scipy.stats import mannwhitneyu
exec(open('ana.py').read().split("pad={}")[0].split("rows={}")[0])
cut={}
for l in open('split_1005.txt'):
    a=l.split()
    if a[1]!='total': cut[a[1]]=int(a[0])
old=set(); fresh={}
for fn in glob.glob('out/t.*.tsv')+glob.glob('old/out0/t.*.tsv')+glob.glob('out/old/t.*.tsv'):
    c=cut.get(fn,0)
    for i,l in enumerate(open(fn)):
        f=l.rstrip('\n').split('\t')
        if len(f)<14: continue
        k=(f[1],'%.6g'%float(f[7]))
        if i<c: old.add(k)
        else: fresh.setdefault(k,f)
pad={}
for l in open('padic.out'):
    f=l.rstrip('\n').split('\t')
    if len(f)>3: pad[f[0]]=f
res={}
for k,f in fresh.items():
    if k in old or f[0] not in pad: continue
    if int(f[3])!=0 or int(f[5])%3==0: continue
    P=pad[f[0]]; e=int(P[9])-2
    F='i' if iso3(f[11]) else 'g'
    sh=9 if round(float(f[9]))%3==0 else 1
    res.setdefault((F,sh),[]).append(e)
for F in 'gi':
    a=res.get((F,9),[]); b=res.get((F,1),[])
    if a and b:
        print(F,'fresh Sha9 n=%d mean e=%.2f | Sha1 n=%d mean e=%.2f | MWU(less) p=%.3g'%(len(a),sum(a)/len(a),len(b),sum(b)/len(b),mannwhitneyu(a,b,alternative='less').pvalue))
a=res.get(('g',9),[])+res.get(('i',9),[]); b=res.get(('g',1),[])+res.get(('i',1),[])
print('both fresh MWU(less) p=%.3g'%mannwhitneyu(a,b,alternative='less').pvalue)
