# A223: for each hit (E,q,k), compute L^(d)(E,chi^s,1), d=0,1,2, for all s in (Z/k)^x, plus lfuncheckfeq
import cypari2,sys,ast,time; from math import gcd
P=cypari2.Pari(); P.allocatemem(6*10**9); P('default(realprecision,38)')
out=open('verify.out','a')
for line in open('hits.out'):
    if line.startswith('#'): continue
    N,ai,q,k,ev=ast.literal_eval(line.strip())
    t=time.time()
    P(f'E=ellinit({ai}); G=znstar({q},1); c=G.cyc[1]; L0=lfuncreate(E);')
    row=[]
    for s in range(1,k):
        if gcd(s,k)!=1: continue
        P(f'L=lfuntwist(L0,[G,[{s}*c/{k}]]); Li=lfuninit(L,[1,0,0],2);')
        v=[float(P(f'abs(lfun(Li,1,{d}))')) for d in range(3)]
        fe=int(P('lfuncheckfeq(Li)')) if s==1 else None
        row.append((s,v,fe))
    ords=[min([d for d in range(3) if v[d]>1e-15],default=3) for s,v,fe in row]
    out.write(f"N={N} ai={ai} q={q} k={k} even={ev} feq={row[0][2]} ords={ords} vals={[[f'{x:.3e}' for x in v] for s,v,fe in row]} {time.time()-t:.0f}s\n"); out.flush()
