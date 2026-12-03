# A-74 Lemma Krylov check: for H invertible, U = span{(H^-1 W)^k H^-1 l} (relaxed cyc+wt), and
# 3 directions: U = span of words in T2=H^-1 W, T3=H^-1 C (C = third, only rows Sel_str defined; we use
# a full alt C, i.e. one extension) applied to H^-1 l.
exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'degenerate.py')).read().split('for s in range(3,10)')[0])
def inv(M):
    n=len(M); A=[r[:]+[int(i==j) for j in range(n)] for i,r in enumerate(M)]
    for c in range(n):
        p=next(i for i in range(c,n) if A[i][c]%q); A[c],A[p]=A[p],A[c]
        iv=pow(A[c][c],q-2,q); A[c]=[x*iv%q for x in A[c]]
        for i in range(n):
            if i!=c and A[i][c]:
                f=A[i][c]; A[i]=[(a-f*b)%q for a,b in zip(A[i],A[c])]
    return [r[n:] for r in A]
def mv(M,v): return [sum(a*b for a,b in zip(r,v))%q for r in M]
def mm(A,B): return [[sum(A[i][k]*B[k][j] for k in range(len(B)))%q for j in range(len(B[0]))] for i in range(len(A))]
ok=tot=0
for s in range(2,10):
    for kW in range(0,s//2+1):
        for kH in (s,):
            H=lowrank_sym(s,kH); W=lowrank_alt(s,kW) if kW else [[0]*s for _ in range(s)]
            Hi=inv(H); l=[1]+[0]*(s-1); v=mv(Hi,l); T=mm(Hi,W); K=[v]
            for _ in range(s): K.append(mv(T,K[-1]))
            dk=rank(K); du=U_dim([restrict(H),restrict(W)],s)[0]
            tot+=1; ok+=(dk==du)
print('Krylov dim == dim U :',ok,'/',tot)
