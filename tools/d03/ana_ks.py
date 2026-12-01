# D-03: is the KS difference of residuals (Sha>1 vs =1) a variance effect explained by where Sha>1 curves sit (small Reg, large N)?
import glob,numpy as np,pandas as pd
from scipy import stats
from sklearn.ensemble import HistGradientBoostingRegressor as HGB
from sklearn.model_selection import cross_val_predict, KFold
from sklearn.neighbors import NearestNeighbors
F=pd.concat([pd.read_csv(f,sep='\t') for f in sorted(glob.glob('/home/user/d03/feat/f.*.tsv'))],ignore_index=True).drop_duplicates('key')
F=F[(F.Sha-F.Sha.round()).abs()<1e-3].reset_index(drop=True); F['big']=(F.Sha>1.5).astype(int)
for c in ['Reg','cprod']: F['log'+c]=np.log(F[c])
F['lsy']=np.log(F.sy)
red=[c for c in F.columns if (c.startswith('lm') or (c.startswith('z') and c[1:].isdigit()))]
for c in red: F[c]=pd.to_numeric(F[c],errors='coerce')
cols=['logReg','logN','logD','logj','hF','logcprod','T','nbad','nadd','sgnD','negg','noff']+red
pr=cross_val_predict(HGB(max_iter=200,learning_rate=0.05,random_state=0),F[cols],F.lsy,cv=KFold(5,shuffle=True,random_state=0))
F['res']=F.lsy-pr; F['pred']=pr
# local scale of |res| as function of features (out-of-fold)
sc=cross_val_predict(HGB(max_iter=200,learning_rate=0.05,random_state=0),F[cols],np.abs(F.res),cv=KFold(5,shuffle=True,random_state=1))
F['z']=F.res/np.clip(sc,1e-3,None)
a,b=F[F.big==1],F[F.big==0]
print('raw residual sd: Sha>1',round(a.res.std(),4),'Sha=1',round(b.res.std(),4),' KS p',stats.ks_2samp(a.res,b.res).pvalue)
print('scaled residual: KS p',stats.ks_2samp(a.z,b.z).pvalue,' MWU p',stats.mannwhitneyu(a.z,b.z).pvalue,' sd',round(a.z.std(),3),round(b.z.std(),3))
# matched control: 5 nearest Sha=1 neighbours in (logReg, logN, logD, hF) standardized
X=F[['logReg','logN','logD','hF']].values; X=(X-X.mean(0))/X.std(0)
nn=NearestNeighbors(n_neighbors=5).fit(X[F.big.values==0]); d,idx=nn.kneighbors(X[F.big.values==1])
ctrl=b.iloc[idx.ravel()]
for t in ['lsy','sx','res']:
    print(f'matched ({t}): Sha>1 mean {a[t].mean():+.4f} sd {a[t].std():.4f} | matched Sha=1 mean {ctrl[t].mean():+.4f} sd {ctrl[t].std():.4f} | KS p {stats.ks_2samp(a[t],ctrl[t]).pvalue:.3g} MWU p {stats.mannwhitneyu(a[t],ctrl[t]).pvalue:.3g}')
