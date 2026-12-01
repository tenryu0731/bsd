# D-03 analysis: does Sha (genuine, isogeny class size 1) see MW shape beyond Reg/size/local/internal data?
import glob, sys, numpy as np, pandas as pd
from scipy import stats
from sklearn.ensemble import HistGradientBoostingRegressor as HGB
from sklearn.model_selection import cross_val_score, cross_val_predict, KFold
F=pd.concat([pd.read_csv(f,sep='\t') for f in sorted(glob.glob('/home/user/d03/feat/f.*.tsv'))],ignore_index=True).drop_duplicates('key')
F=F[(F.Sha-F.Sha.round()).abs()<1e-3].copy(); F['Sha']=F.Sha.round().astype(int)
print('curves',len(F),'Sha counts',F.Sha.value_counts().sort_index().to_dict(),'s counts',F.s.value_counts().to_dict())
for c in ['Reg','cprod','Om','Lst','lam1']: F['log'+c]=np.log(F[c])
F['lsy']=np.log(F.sy); F['logSha']=np.log(F.Sha); F['big']=(F.Sha>1).astype(int)
aps=[c for c in F.columns if c.startswith('a') and c[1:].isdigit()]
red=[c for c in F.columns if (c.startswith('lm') or (c.startswith('z') and c[1:].isdigit()))]
for c in red: F[c]=pd.to_numeric(F[c],errors='coerce')
size=['logReg','logN','logD','logj','hF']; local=['logcprod','T','nbad','nadd','sgnD']; internal=['negg','noff']
M={'B0 size':size,'B1 +local+internal':size+local+internal,'B2 +reduction':size+local+internal+red}
shaG=['logSha','big','s']
print('== raw (Q2): lsy mean by Sha>1:',F.groupby('big').lsy.agg(['mean','std','count']).round(4).to_dict())
d=(F[F.big==1].lsy.mean()-F[F.big==0].lsy.mean())/F.lsy.std(); print('   effect size (sd units)',round(d,3),' MWU p',stats.mannwhitneyu(F[F.big==1].lsy,F[F.big==0].lsy).pvalue)
print('   sx by Sha>1:',F.groupby('big').sx.mean().round(4).to_dict(),'KS p',stats.ks_2samp(F[F.big==1].sx,F[F.big==0].sx).pvalue)
for tgt in ['lsy','sx']:
    print('== target',tgt)
    for name,cols in M.items():
        r0=[];r1=[]
        for seed in range(3):
            kf=KFold(5,shuffle=True,random_state=seed)
            r0.append(cross_val_score(HGB(max_iter=200,learning_rate=0.05,random_state=0),F[cols],F[tgt],cv=kf,scoring='r2').mean())
            r1.append(cross_val_score(HGB(max_iter=200,learning_rate=0.05,random_state=0),F[cols+shaG],F[tgt],cv=kf,scoring='r2').mean())
        inc=np.array(r1)-np.array(r0)
        print(f'  {name:22s} R2={np.mean(r0):.4f}  +Sha={np.mean(r1):.4f}  inc={inc.mean():+.4f} ± {inc.std():.4f}')
    # residual test: out-of-fold residual of richest base, compare Sha>1 vs Sha=1
    cols=M['B2 +reduction']; kf=KFold(5,shuffle=True,random_state=0)
    pr=cross_val_predict(HGB(max_iter=200,learning_rate=0.05,random_state=0),F[cols],F[tgt],cv=kf)
    res=F[tgt]-pr; a,b=res[F.big==1],res[F.big==0]
    print(f'  residual Sha>1 vs =1: mean {a.mean():+.4f} vs {b.mean():+.4f} (sd {res.std():.4f}), effect {(a.mean()-b.mean())/res.std():+.3f}, MWU p={stats.mannwhitneyu(a,b).pvalue:.3g}, KS p={stats.ks_2samp(a,b).pvalue:.3g}; Spearman(res,logSha)={stats.spearmanr(res,F.logSha)[0]:+.4f}')
# p-adic Gram mod p degeneracy (Q4), p not dividing cprod
for p in (3,5,7):
    c=f'pd{p}'
    if c not in F: continue
    G=F[(pd.to_numeric(F[c],errors='coerce').notna())&(pd.to_numeric(F[f'pc{p}'],errors='coerce')==0)]
    for lab,g in [('Sha=1',G[G.Sha==1]),('Sha>1',G[G.Sha>1]),(f'{p}|Sha',G[G.Sha%p==0])]:
        n=len(g); k=int(pd.to_numeric(g[c]).sum()) if n else 0
        print(f'  p={p} {lab:7s} n={n:5d} degenerate={k:4d} rate={k/max(n,1):.4f} (uniform {1/p:.4f}) binom p={stats.binomtest(k,n,1/p).pvalue if n else float("nan"):.3g}')
# replication across conductor halves (residual of richest base, out-of-fold within each half)
med=F.logN.median()
for lab,H in [('low N',F[F.logN<=med]),('high N',F[F.logN>med])]:
    cols=M['B2 +reduction']; kf=KFold(5,shuffle=True,random_state=1)
    for tgt in ['lsy','sx']:
        pr=cross_val_predict(HGB(max_iter=200,learning_rate=0.05,random_state=0),H[cols],H[tgt],cv=kf)
        res=H[tgt]-pr; a,b=res[H.big==1],res[H.big==0]
        print(f'  [{lab}] {tgt}: nSha>1={len(a)} effect {(a.mean()-b.mean())/res.std():+.3f} MWU p={stats.mannwhitneyu(a,b).pvalue:.3g}')
