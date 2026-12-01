import json,sys,cypari2,itertools
P=cypari2.Pari()
r=json.load(open(sys.argv[1])); p=r['p']
def dl(a,l): g=P.znprimroot(l); return int(P.znlog(P.Mod(a,l),g))%p
def jc(l): # cyclotomic coordinate of l: log_p(l)/log_p(1+p) mod p
    return int(P.lift(P.Mod(P.truncate(P(f'log({l}+O({p}^6))/log(1+{p}+O({p}^6))')),p)))
L=r['L']
for l in L:
    t=r['single'][str(l)]; print('single',l,'j',jc(l),{k:t[k]%p for k in ['300','201','102']})
for a,b in itertools.combinations(L,2):
    t=r['pair'][f'{a},{b}']
    print('pair',a,b,'u(b in a)',dl(b,a),'u(a in b)',dl(a,b),{k:t[k]%p for k in ['210','120','111']})
