# D-03: for curves with Sha_an>1, compute Sha_an of every curve in the isogeny class (transport gens, saturate) -> genuine vs isogeny-born Sha
import sys, cypari2
pari=cypari2.Pari(); pari.allocatemem(2*10**9, silent=True); pari.set_real_precision(38)
def bsd(E, pts, Lst):
    S=pari.ellsaturation(E,pts,100); R=pari.matdet(pari.ellheightmatrix(E,S))
    T=int(pari.elltors(E)[0]); c=int(pari.ellglobalred(E)[2]); om=E.omega()[0]*(2 if E.disc()>0 else 1)
    return float(Lst*T*T/(om*R*c))
for l in open(sys.argv[1]):
    t=l.rstrip('\n').split('\t')
    if len(t)<11 or t[2]!='2' or float(t[9])<1.5: continue
    a=[int(v) for v in t[0].strip('[]').split(',')]; E=pari.ellinit(a)
    P=[[pari(u) for u in g.split(',')] for g in t[10].split(';')]
    if len(P)<2: continue
    # short model
    c4,c6=pari("(e)->e.c4")(E),pari("(e)->e.c6")(E); Es=pari.ellinit([-27*c4,-54*c6])
    # map points E -> Es : x' = 36x+3(a1^2+4a2), y' = 108(2y+a1x+a3)
    a1,a2,a3=a[0],a[1],a[2]
    Ps=[[36*Q[0]+3*(a1*a1+4*a2), 108*(2*Q[1]+a1*Q[0]+a3)] for Q in P]
    assert all(pari.ellisoncurve(Es,Q) for Q in Ps)
    L=pari.ellisomat(Es)[0]
    Lst=pari(t[7]); shas=[]
    for tr in L:
        Ei=pari.ellinit(tr[0]); f=tr[1]
        Qi=[pari.ellisogenyapply(f,Q) for Q in Ps]
        Qi=[Q for Q in Qi if len(Q)==2]
        # also include images of pullbacks? saturation at primes<=100 recovers index from isogeny
        try: shas.append(round(bsd(Ei,Qi,Lst),4))
        except Exception as e: shas.append(repr(e)[:30])
    print(t[0], t[1], t[3], round(float(t[9]),4), len(L), shas, flush=True)
