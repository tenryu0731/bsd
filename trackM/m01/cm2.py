import cypari2, math
P = cypari2.Pari(); P.allocatemem(4*10**9)
exec(open('u_test.py').read().split("for name, ps in cases:")[0].split("cases =")[0].split("AINV=")[0].replace("P = cypari2.Pari(); P.allocatemem(4*10**9)",""))
exec("def test"+open('u_test.py').read().split("def test")[1].split("for name, ps in cases:")[0])
curves = {'49a1':([1,-1,0,-2,-1],[11,23,29,37]), '256a?':([0,1,0,-3,1],[3,11,17,19]), '121b?':([0,-1,1,-7,10],[3,5,23,31])}
for name,(a,ps) in curves.items():
    E=P.ellinit(a); print(name, 'cond', P.ellglobalred(E)[0], 'j', P.member_j(E) if hasattr(P,'member_j') else E[12], flush=True)
    for p in ps:
        ap=int(P.ellap(E,p))
        if ap%p==0: print(' p',p,'supersingular'); continue
        N=math.ceil(150/math.log10(p)); s2=P.ellpadics2(E,p,N)
        print(' p=',p,'a_p',ap,'val',P.valuation(s2,p),'->',test(s2,p,N), flush=True)
