# D-05 analysis: rank-3 Sha=4 vs Sha=1 (family G). input: padic.out (padic3.py over all t.G*.tsv rows, deduped by ainv)
# usage: python3 ana3.py padic.out
import sys, math, itertools, collections
import numpy as np
from scipy.stats import fisher_exact, mannwhitneyu, chisquare
from statsmodels.stats.contingency_tables import StratifiedTable
import statsmodels.api as sm
rows=[]
for l in open(sys.argv[1]):
    f=l.rstrip('\n').split('\t')
    sha=float(f[2])
    if abs(sha-round(sha))>0.01 or round(sha)<1: continue
    d={'key':f[0],'N':int(f[1]),'sha':int(round(sha)),'s':int(f[3]),'T':int(f[4]),'c':int(f[5]),'Reg':float(f[6]),'s1':float(f[7]),'od':float(f[8]),'pp':{}}
    for x in f[9:]:
        t=x.split(':')
        if len(t)==5: d['pp'][int(t[0])]=(int(t[1]),int(t[2]),int(t[3]),t[4])
    rows.append(d)
cnt=collections.Counter(r['sha'] for r in rows); print('Sha counts',dict(cnt),'| s>0 with Sha!=4:',sum(1 for r in rows if r['s']>0 and r['sha']!=4),'| s=0 with Sha>1:',sum(1 for r in rows if r['s']==0 and r['sha']>1))
def stratum(r): return 'lo' if r['N']<1e10 else 'hi'
A=[r for r in rows if r['sha']==4]; B=[r for r in rows if r['sha']==1]
def nullsing(q): return (q**5+q**3-q*q-1)/(q**6-1)
def lines(q):
    L=[]
    for v in itertools.product(range(q),repeat=3):
        if any(v):
            i=next(j for j in range(3) if v[j]); inv=pow(v[i],-1,q)
            if v[i]==1: L.append(v)
    return L
def kheight(v,q):
    best=99
    for lam in range(1,q):
        w=[(lam*x)%q for x in v]; w=[x-q if x>q//2 else x for x in w]; best=min(best,max(abs(x) for x in w))
    return best
tabs=[]
for p in (3,5,7,11,13):
    print(f'--- p={p}  uniform singular {nullsing(p):.3f}, rank1 {1/(p**3+1):.4f}')
    for h in ('lo','hi'):
        a=[r['pp'][p] for r in A if p in r['pp'] and stratum(r)==h]; b=[r['pp'][p] for r in B if p in r['pp'] and stratum(r)==h]
        if not a or not b: continue
        da=sum(x[2]<3 for x in a); db=sum(x[2]<3 for x in b)
        t=[[da,len(a)-da],[db,len(b)-db]]; tabs.append(t)
        ea=[x[1] for x in a]; eb=[x[1] for x in b]
        print(f' {h}: Sha4 n={len(a)} deg={da/len(a):.3f} r1={sum(x[2]==1 for x in a)} | Sha1 n={len(b)} deg={db/len(b):.3f} r1={sum(x[2]==1 for x in b)} | Fisher p={fisher_exact(t)[1]:.3g} | v(det)-3k mean {np.mean(ea):.2f} vs {np.mean(eb):.2f} MWU p={mannwhitneyu(ea,eb).pvalue:.3g} | k>1 {sum(x[0]>1 for x in a)} vs {sum(x[0]>1 for x in b)}')
    ka=[kheight(tuple(int(c) for c in r['pp'][p][3]),p) for r in A if p in r['pp'] and r['pp'][p][2]==2]
    kb=[kheight(tuple(int(c) for c in r['pp'][p][3]),p) for r in B if p in r['pp'] and r['pp'][p][2]==2]
    kn=[kheight(v,p) for v in lines(p)]
    if ka and kb: print(f' kernel-line height mean: Sha4 {np.mean(ka):.2f} (n={len(ka)}) Sha1 {np.mean(kb):.2f} (n={len(kb)}) uniform {np.mean(kn):.2f} | MWU p={mannwhitneyu(ka,kb).pvalue:.3g}; Sha1 vs uniform MWU p={mannwhitneyu(kb,kn).pvalue:.3g}')
tabs=[t for t in tabs if min(sum(t[0]),sum(t[1]))>0]
st=StratifiedTable([[[x+0.5 for x in rr] for rr in t] for t in tabs])
print('pooled MH over (p,stratum): OR=%.3f p=%.3g, n strata %d'%(st.oddsratio_pooled, st.test_null_odds().pvalue, len(tabs)))
# real shape: log s1, log od regressed on covariates + Sha4 indicator, per stratum and pooled
for y in ('s1','od'):
    for h in ('lo','hi','all'):
        R=[r for r in A+B if h=='all' or stratum(r)==h]
        X=np.array([[math.log(r['Reg']),math.log(r['N']),math.log(r['c']),r['T']>1,1.0*(r['sha']==4)] for r in R],dtype=float)
        Y=np.array([math.log(r[y]) for r in R])
        m=sm.OLS(Y,sm.add_constant(X)).fit()
        raw=np.mean([math.log(r[y]) for r in R if r['sha']==4])-np.mean([math.log(r[y]) for r in R if r['sha']==1])
        print(f'shape {y} {h}: n={len(R)} raw diff {raw/np.std(Y):+.3f} sd | adjusted Sha4 coef {m.params[-1]/np.std(m.resid):+.3f} sd  p={m.pvalues[-1]:.3g}')
