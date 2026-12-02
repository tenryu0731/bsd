import cypari2
pari=cypari2.Pari(); pari.allocatemem(4*10**8)
E=pari.ellinit([0,1,1,-2,0]); P=[[0,0],[-1,1]]; p=107; n=20
R=pari.ellpadicregulator(E,p,n,P)
H=[pari.ellpadicheight(E,p,n,x) for x in P]
print('heights',[[pari.valuation(c,p) for c in h] for h in H])
for r in [1,2,5]:
    ch=[1,r,0,0]; E2=pari.ellchangecurve(E,ch); P2=[pari.ellchangepoint(x,ch) for x in P]
    R2=pari.ellpadicregulator(E2,p,n,P2)
    print('r',r,'diff0/(r*B)=',(R2[0]-R[0])/(r*R[1]), ' diff1', R2[1]-R[1])
    H2=[pari.ellpadicheight(E2,p,n,x) for x in P2]
    for h,h2 in zip(H,H2): print('   height diff0/(r*h1)', (h2[0]-h[0])/(r*h[1]), 'diff1',h2[1]-h[1])
