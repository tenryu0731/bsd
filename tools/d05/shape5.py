# D-05 shape test with full covariates (no L*, no point heights): y in {log s1, log od}; X = log Reg, log N, log c, T even, feat5 columns except hmin, Sha4.
# usage: python3 shape5.py padic.out feat5.out [keyfilter-file: only keys listed]
import sys, math, numpy as np, statsmodels.api as sm
F={}
for l in open(sys.argv[2]):
    f=l.rstrip('\n').split('\t'); F[f[0]]=[float(x) for x in f[1:]]
keep=set(open(sys.argv[3]).read().split()) if len(sys.argv)>3 else None
R=[]
for l in open(sys.argv[1]):
    f=l.rstrip('\n').split('\t'); sha=float(f[2])
    if f[0] not in F or abs(sha-round(sha))>0.01 or round(sha) not in (1,4): continue
    if keep is not None and f[0] not in keep: continue
    R.append(dict(key=f[0],N=int(f[1]),sha=round(sha),T=int(f[4]),c=int(f[5]),Reg=float(f[6]),s1=float(f[7]),od=float(f[8]),F=F[f[0]]))
print('n',len(R),'Sha4',sum(r['sha']==4 for r in R))
names=['logReg','logN','logc','T2','logD','logOm','logj','sgnD','nbad','nadd','hnaive','noff','loghmin','Sha4']
for y in ('s1','od'):
    for h in ('lo','hi','all'):
        S=[r for r in R if h=='all' or (h=='lo')==(r['N']<1e10)]
        X=np.array([[math.log(r['Reg']),math.log(r['N']),math.log(r['c']),r['T']%2==0]+r['F'][:-1]+[math.log(r['F'][-1]),r['sha']==4] for r in S],dtype=float)
        Y=np.array([math.log(r[y]) for r in S])
        for cols,lab in ((list(range(4))+[13],'base'),(list(range(12))+[13],'full')):
            m=sm.OLS(Y,sm.add_constant(X[:,cols]),hasconst=True).fit()
            print(f'{y} {h} {lab}: n={len(S)} Sha4 coef {m.params[-1]/np.std(m.resid):+.3f} sd p={m.pvalues[-1]:.3g} R2={m.rsquared:.3f}')
        if h=='all':
            m=sm.OLS(Y,sm.add_constant(X[:,list(range(12))+[13]])).fit()
            print('   ', ' '.join(f'{n}:{t:+.1f}' for n,t in zip(['c']+names[:12]+['Sha4'],m.tvalues)))
