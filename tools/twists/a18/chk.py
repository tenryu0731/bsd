import cypari2,sys; P=cypari2.Pari(); P.allocatemem(4*10**9); P('default(realprecision,38)')
ai,q,k=sys.argv[1],int(sys.argv[2]),int(sys.argv[3])
P(f'E=ellinit({ai}); G=znstar({q},1); c=G.cyc[1]; L0=lfuncreate(E);')
for s in range(1,k):
    from math import gcd
    if gcd(s,k)!=1: continue
    P(f'L=lfuntwist(L0,[G,[{s}*c/{k}]]); Li=lfuninit(L,[1,0,0],1);')
    print(k,q,s, P('lfun(Li,1)'), P('lfun(Li,1,1)'), P('lfun(Li,1,2)'))
