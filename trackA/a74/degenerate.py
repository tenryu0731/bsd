# A-74 E7: degenerate heights in the relaxed 2/3-direction model
import sys; sys.argv=[sys.argv[0],'3']
exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'relaxed_lines.py')).read().split('out=[]')[0])
def lowrank_sym(n,k):
    V=[[rnd() for _ in range(k)] for _ in range(n)]; D=[rnd() for _ in range(k)]
    return [[sum(V[i][t]*D[t]*V[j][t] for t in range(k))%q for j in range(n)] for i in range(n)]
def lowrank_alt(n,k):  # sum of k rank-2 blocks
    A=[[0]*n for _ in range(n)]
    for _ in range(k):
        a=[rnd() for _ in range(n)]; b=[rnd() for _ in range(n)]
        for i in range(n):
            for j in range(n):
                A[i][j]=(A[i][j]+a[i]*b[j]-a[j]*b[i])%q
    return A
for s in range(3,10):
    res=[]
    for kH in (s-1,1):
        for kW in (0,1,s//2):
            H=lowrank_sym(s,kH); W=lowrank_alt(s,kW) if kW else [[0]*s for _ in range(s)]
            res.append((kH,2*kW,U_dim([restrict(H),restrict(W)],s)[0],U_dim([restrict(H),restrict(W),third(s)],s)[0]))
    print(f"s={s}: (rankH,rankW,dimU_2dir,dimU_3dir) =",res)
