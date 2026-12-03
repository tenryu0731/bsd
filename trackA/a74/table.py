exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'degenerate.py')).read().split('for s in range(3,10)')[0])
for s in range(2,10):
    line=[]
    for kH in range(1,s+1):
        cells=[]
        for kW in range(0,s//2+1):
            H=lowrank_sym(s,kH); W=lowrank_alt(s,kW) if kW else [[0]*s for _ in range(s)]
            d,ks=U_dim([restrict(H),restrict(W)],s)
            cells.append(f"{d}" if ks==[1] else f"({d},g{ks[0]})")
        line.append(f"rkH={kH}:"+"/".join(cells))
    print(f"s={s}  [rkW=0/2/4/..]  "+"  ".join(line))
