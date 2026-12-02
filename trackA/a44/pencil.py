# A-44: D_p 値の正則化子を ellpadicheight から自前で組む。
# 道具の注意（X-18 X261 と同じ欠陥）：pari 2.19.1 の ellpadicheight の第 1 成分 h0（h_eta）は、入力モデルを内部で
# 簡約最小モデルに移す平行移動 r について符号が合わず、tau について連続でない。簡約最小モデルで計算し、
# 与えたモデルの h_eta へ h0_given = h0_min - r*h1 で戻す（この符号で tau について連続になることを cont3.py で確認）。
import cypari2
pari=cypari2.Pari(); pari.allocatemem(8*10**8)
def v(x,p): return 999 if x==0 else int(pari.valuation(x,p))
def hp(E,p,n,P):
    ch=pari.ellglobalred(E)[1]; u,r=ch[0],ch[1]
    assert u in (1,-1)
    Em=pari.ellchangecurve(E,ch); Pm=pari.ellchangepoint(P,ch)
    h=pari.ellpadicheight(Em,p,n,Pm)
    return h[0]-r*h[1], h[1]
def pencil(E,p,n,Ps):
    """X = h_eta の行列, L = h1 成分の行列（ランク 1）。(D,C) = (det X, det(X+L)-det X)。
    D_p 値の正則化子は D*omega + C*eta に比例し、(D,C)=(0,0) ⇔ Reg_p = 0（モデルに依らない）。"""
    r=len(Ps); X=[[0]*r for _ in range(r)]; L=[[0]*r for _ in range(r)]
    H=[hp(E,p,n,P) for P in Ps]
    for i in range(r):
        X[i][i],L[i][i]=H[i]
        for j in range(i+1,r):
            S=pari.elladd(E,Ps[i],Ps[j]); h=hp(E,p,n,S)
            X[i][j]=X[j][i]=(h[0]-H[i][0]-H[j][0])/2
            L[i][j]=L[j][i]=(h[1]-H[i][1]-H[j][1])/2
    MX=pari.matrix(r,r,[X[i][j] for i in range(r) for j in range(r)])
    ML=pari.matrix(r,r,[L[i][j] for i in range(r) for j in range(r)])
    D=pari.matdet(MX); C=pari.matdet(MX+ML)-D
    return D,C
