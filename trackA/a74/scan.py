# A-74 E8: scan dim U (relaxed cyc+wt) over rank H, rank W; test rule dim U = min(s, 1+rank W) when kernel generic dim 1
exec(open(__import__('os').path.join(__import__('os').path.dirname(__file__),'degenerate.py')).read().split('for s in range(3,10)')[0])
bad=0; tot=0; rows=[]
for s in range(2,10):
    for kH in range(1,s+1):
        for kW in range(0,s//2+1):
            for trial in range(2):
                H=lowrank_sym(s,kH); W=lowrank_alt(s,kW) if kW else [[0]*s for _ in range(s)]
                d,ks=U_dim([restrict(H),restrict(W)],s)
                if ks!=[1]: rows.append((s,kH,2*kW,d,ks,'g>1')); continue
                tot+=1; pred=min(s,1+2*kW)
                if d!=pred: bad+=1; rows.append((s,kH,2*kW,d,ks,'pred',pred))
print('generic-kernel cases',tot,'rule violations',bad)
for r in rows: print(r)
