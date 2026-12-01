# D-04 final tables: by family (g: E[3] irreducible, i: rational 3-isogeny) and conductor half; Sha9 vs Sha1 (s=0, 3∤∏c)
exec(open('ana.py').read().split("for key in sorted(tab)")[0].replace("tab.setdefault((F,9 if sha%3==0 else 1),[]).append((deg,kk,dv-2*kk,ker,z))",
 "tab.setdefault((F,9 if sha%3==0 else 1,'lo' if int(f[1])<1e10 else 'hi'),[]).append((deg,kk,dv-2*kk,ker,z,float(f[8]),int(f[1])))"))
from scipy.stats import fisher_exact, mannwhitneyu, chisquare
from statsmodels.stats.contingency_tables import StratifiedTable
import math
for F in 'gi':
    tables=[]
    for h in ('lo','hi'):
        a=tab.get((F,9,h),[]); b=tab.get((F,1,h),[])
        if not a or not b: continue
        t=[[sum(x[0] for x in a),len(a)-sum(x[0] for x in a)],[sum(x[0] for x in b),len(b)-sum(x[0] for x in b)]]
        tables.append(t)
        ex_a=[x[2] for x in a]; ex_b=[x[2] for x in b]
        print(F,h,'Sha9 n=%d deg=%.3f | Sha1 n=%d deg=%.3f | Fisher p=%.3g | v(det)-2k mean %.2f vs %.2f MWU p=%.3g | k>1: %d/%d vs %d/%d'%(len(a),t[0][0]/len(a),len(b),t[1][0]/len(b),fisher_exact(t)[1],sum(ex_a)/len(a),sum(ex_b)/len(b),mannwhitneyu(ex_a,ex_b).pvalue,sum(x[1]>1 for x in a),len(a),sum(x[1]>1 for x in b),len(b)))
    if len(tables)==2:
        st=StratifiedTable([[[x+0.0 for x in r] for r in t] for t in tables])
        print(F,'pooled MH OR=%.2f p=%.3g'%(st.oddsratio_pooled, st.test_null_odds().pvalue))
    a=[x for h in ('lo','hi') for x in tab.get((F,9,h),[]) if x[0]]
    kc={}
    for x in a: kc[x[3]]=kc.get(x[3],0)+1
    obs=[kc.get(k,0) for k in ('10','01','11','12')]
    if sum(obs)>0: print(F,'Sha9 kernel lines <v1>,<v2>,<v1+v2>,<v1+2v2>:',obs,'chi2 p=%.3g'%chisquare(obs).pvalue)
