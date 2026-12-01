# A-17: G*_p (pure p-adic) vs H* (complex) right-hand sides, per E and d.
import cypari2, sys
pari=cypari2.Pari(); pari.allocatemem(4*10**9); pari.set_real_precision(60)
ai=eval(sys.argv[1]); p=int(sys.argv[2]); n=int(sys.argv[3]); ds=[int(x) for x in sys.argv[4].split(',')]
E=pari.ellinit(ai); gr=pari.ellglobalred(E); N=int(gr[0]); Dl=int(E[11]); cp=int(pari.valuation(Dl,p))
pts=pari.ellsaturation(E,pari.ellrank(E)[3],100)
A=pari(gr[2])/pari(pari.elltors(E)[0])**2
bsd=pari.ellpadicbsd(E,p,n)
qp=bsd[1]/pari.ellpadicregulator(E,p,n,pts)*A
ar=pari.ellanalyticrank(E); Reg=pari.matdet(pari.ellheightmatrix(E,pts)); w=pari('(e)->e.omega')(E)
Om=w[0]*(2 if Dl>0 else 1); Cinf=ar[1]/(2*Om*Reg)
Ep=pari.ellinit(ai,pari('O(%d^%d)'%(p,n+6))); tate=pari('(e)->e.tate')(Ep); q=tate[2]
lq=pari.log(q*pari('%d^%d'%(p,-int(pari.valuation(q,p)))))
print('N',N,'p',p,'cp',cp,'A',A,'bsd',bsd,'Cinf/A',float(Cinf/A))
print('qp/A',qp/A, ' v_p(qp/A-1)=',pari.valuation(qp/A-1,p))
print('u_T^2 mod p^4', pari.lift(pari.Mod(pari.truncate(tate[0]),p**4)))
for d in ds:
    Et=pari.ellinit(pari.ellminimalmodel(pari.elltwist(E,d)))
    v=pari.lfun(pari.lfuncreate(Et),1)*pari.sqrt(-d)/pari.imag(w[1]); vprime=v/2 if Dl<0 else v
    vr=pari.bestappr(vprime,10**6)
    Lt1=pari.ellpadicL(E,p,n,0,1,d)
    YG=qp*(-Lt1/lq); YH=A*vr/cp
    gs=-Lt1*cp/(lq*vr) if vr!=0 else None
    print('d',d,"v'",vr,'(err %.1e)'%abs(float(vprime-vr)),'GSfactor',gs,'YG',YG,'YH',YH)
