# B-51 段階 2：Fermat 曲面 X_m（x0^m+..+x3^m=0）で、CM 持ち上げが与える ℚ 構造と偶奇を数える。
# 予測（計算前、B621）：
#  N1 b2 - rho_C は全ての m で偶数（a -> -a の対、CM 体の作用）：100%
#  N2 p ≡ 1 mod m（通常）なら rho_p = rho_C（Stickelberger＝志村–谷山）：95%
#  N3 rho_p - rho_C は常に偶数：90%
#  N4 自己対（a ≡ -a）の非 Hodge 指標は 0 個：100%
#  N5 p ≡ -1 mod m（超特異）なら rho_p = b2：100%
from itertools import product
from math import gcd
def chars(m):
    return [a for a in product(range(1,m),repeat=4) if sum(a)%m==0]
def norm(a,m): return sum(x%m for x in a)//m
def mul(t,a,m): return tuple((t*x)%m for x in a)
def units(m): return [t for t in range(1,m) if gcd(t,m)==1]
def rho_C(m,A):
    U=units(m); return 1+sum(1 for a in A if all(norm(mul(t,a,m),m)==2 for t in U))
def order(p,m):
    f,x=1,p%m
    while x!=1: x=(x*p)%m; f+=1
    return f
def rho_p(m,p,A):
    U=units(m); f=order(p,m); P=[pow(p,j,m) for j in range(f)]
    return 1+sum(1 for a in A if all(sum(norm(mul(s*t,a,m),m) for s in P)==2*f for t in U))
bad=[]
for m in range(4,15):
    A=chars(m); b2=len(A)+1; rc=rho_C(m,A)
    pg=(m-1)*(m-2)*(m-3)//6
    selfpair=sum(1 for a in A if mul(m-1,a,m)==a and norm(a,m)!=2)
    if (b2-rc)%2: bad.append(('N1',m))
    if selfpair: bad.append(('N4',m))
    rows=[]
    for p in [q for q in range(2,200) if all(q%r for r in range(2,int(q**.5)+1)) and m%q]:
        rp=rho_p(m,p,A)
        if p%m==1 and rp!=rc: bad.append(('N2',m,p,rp,rc))
        if p%m==m-1 and rp!=b2: bad.append(('N5',m,p))
        if (rp-rc)%2: bad.append(('N3',m,p,rp,rc))
        rows.append((p,order(p,m),rp))
    seen={}
    for p,f,rp in rows: seen.setdefault((p%m),rp)
    print(f"m={m} p_g={pg} b2={b2} rho_C={rc} b2-rho_C={b2-rc} rho_p by p mod m: {dict(sorted(seen.items()))}")
print("outliers:",bad if bad else 0)
