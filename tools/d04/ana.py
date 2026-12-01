# D-04 analysis: 3-adic Gram mod 3 degeneracy, Sha_an=9 vs Sha_an=1 controls (same family, s=0, 3∤∏c)
import glob, math, sys, os, cypari2
pari=cypari2.Pari()
ISO={}
if os.path.exists('iso3.cache'):
    for l in open('iso3.cache'): a,b=l.split(); ISO[a]=int(b)
fiso=open('iso3.cache','a')
def iso3(ainv):
    if ainv not in ISO:
        E=pari.ellinit(eval('['+ainv+']')); ISO[ainv]=int(any(int(x)%3==0 for x in pari.ellisomat(E)[1][0])); fiso.write(f'{ainv} {ISO[ainv]}\n')
    return ISO[ainv]
from scipy.stats import fisher_exact, binomtest
rows={}
for fn in glob.glob('out/t.*.tsv')+glob.glob('old/out0/t.*.tsv')+glob.glob('out/old/t.*.tsv'):
    for l in open(fn):
        f=l.rstrip('\n').split('\t')
        if len(f)<14: continue
        F='i' if iso3(f[11]) else 'g'
        rows[(F,f[1],'%.6g'%float(f[7]))]=f   # dedupe isogenous twists (same N and L*)
pad={}
for l in open('padic.out'):
    f=l.rstrip('\n').split('\t')
    if len(f)>3: pad[f[0]]=f
def fam(k): return 'i' if k.startswith('s3') else 'g'
tab={}
for (F,_n,_l),f in rows.items():
    k=f[0]
    if k not in pad: continue
    sha=round(float(f[9])); s=int(f[3]); c=int(f[5])
    if s!=0 or c%3==0: continue
    P=pad[k]; z=int(P[4]); kk=int(P[8]); dv=int(P[9]); deg=int(P[10]); ker=P[11]
    tab.setdefault((F,9 if sha%3==0 else 1),[]).append((deg,kk,dv-2*kk,ker,z))
for key in sorted(tab):
    L=tab[key]; n=len(L); d=sum(x[0] for x in L)
    kd={};  
    for x in L: kd[x[1]]=kd.get(x[1],0)+1
    ex={}
    for x in L: ex[min(x[2],3)]=ex.get(min(x[2],3),0)+1
    kers={}
    for x in L:
        if x[0]: kers[x[3]]=kers.get(x[3],0)+1
    print(key,'n=',n,'deg=',d,'rate=%.3f'%(d/n if n else 0),'binom vs 4/13 p=%.3g'%binomtest(d,n,4/13).pvalue if n else '', 'k:',dict(sorted(kd.items())),'v(det)-2k:',dict(sorted(ex.items())),'ker:',kers)
for F in 'gi':
    a=tab.get((F,9),[]); b=tab.get((F,1),[])
    if a and b:
        t=[[sum(x[0] for x in a),len(a)-sum(x[0] for x in a)],[sum(x[0] for x in b),len(b)-sum(x[0] for x in b)]]
        print(F,'Sha9 vs Sha1 Fisher',t,'p=%.3g'%fisher_exact(t)[1])
