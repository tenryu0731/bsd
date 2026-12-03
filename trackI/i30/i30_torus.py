# I-30 段階 2：実 2 次体 K=Q(sqrt d) (h=1) の Arakelov トーラス値の非対角の片 I(P,Q') の反証試験
# 予測（計算前、log/I.md I261）：(T1) 双線形性の差は Q*log eps（分母<=4）95%、(T2) E(Q)xE(Q) で phi=0 99%、(T3) 小係数の関係なし 90%
import cypari2, sys
pari=cypari2.Pari(); pari.allocatemem(4*10**9); pari.set_real_precision(80)
G=lambda s: pari(s)
G(r''' lamarch(E,R)=my(z=ellpointtoz(E,R),w=E.omega,et=elleta(E),M,ab,etz);   M=[real(w[1]),real(w[2]);imag(w[1]),imag(w[2])]; ab=matsolve(M,[real(z);imag(z)]);   etz=ab[1,1]*et[1]+ab[2,1]*et[2]; -log(abs(ellsigma(E,z)))+real(z*etz)/2; ''')
G(r''' avec(bnf,E,R)=my(nf=bnf.nf,x=R[1],den,fa,a1,a2,pr,v,lam,pi,emb,Rs,er);   er=[0,0];   for(s=1,2, Rs=[nfeltembed(nf,R[1],s),nfeltembed(nf,R[2],s)]; er[s]=lamarch(E,Rs));   a1=er[1];a2=er[2];   den=idealfactor(nf,x);   for(i=1,#den~, pr=den[i,1]; v=den[i,2]; if(v<0, lam=-v/2;       pi=bnfisprincipal(bnf,pr)[2]; emb=nfeltembed(nf,pi);       a1+=lam*log(abs(emb[1])); a2+=lam*log(abs(emb[2]))));   [a1,a2]; ''')
G(r'''phi(bnf,E0,R)=my(a=avec(bnf,E0,R)); (a[1]-a[2])/2''')
G(r'''Ipair(bnf,EK,P,Q)=(phi(bnf,E,elladd(EK,P,Q))-phi(bnf,E,ellsub(EK,P,Q)))/4''')
cases=[("37a1",[0,0,1,-1,0],41),("37a1",[0,0,1,-1,0],53),("43a1",[0,1,1,0,0],13),("43a1",[0,1,1,0,0],17),("53a1",[1,-1,1,0,0],13),("389a1",[0,1,1,-2,0],29)]
for lab,c,d in cases:
  G(f'''E=ellinit({c}); Ed=ellinit(elltwist(E,{d})); bnf=bnfinit(y^2-{d},1); EK=ellinit({c},bnf.nf);
  EdK=ellinit(Ed[1..5],bnf.nf); iso=ellisisom(EdK,EK);
  eps=bnf.fu[1]; leps=abs(log(abs(nfeltembed(bnf.nf,eps)[1])));
  gE=ellrank(E)[4]; gE=ellsaturation(E,gE,100); gd=ellheegner(Ed);''')
  print("==",lab,d,"iso",G('iso'),"rkE",G('#gE'),"log eps",G('leps').precision(20) if False else str(G('leps'))[:20],flush=True)
  G('Qp=ellchangepoint(EK, [gd[1],gd[2]], iso); Qp=Mod(1,1)*Qp;')
  # map Ed point to EK via iso: ellchangepoint expects [u,r,s,t] with EK= EdK changed; check on curve
  G('Qp=ellchangepoint([gd[1],gd[2]], ellchangeinvert? 0:0);') if False else None
  ok=G('my(v=iso, Q=ellchangepoint([gd[1],gd[2]],v)); Qp=Q; ellisoncurve(EK,Qp)')
  if not ok:
     G('my(v=ellchangeinvert(iso), Q=ellchangepoint([gd[1],gd[2]],v)); Qp=Q')
     ok=G('ellisoncurve(EK,Qp)')
  print(" Q' on EK:",ok, "Q'=",G('Qp'))
  # anti-invariance check: tau(Q') = -Q'
  print(" tau Q' == -Q':", G('my(t=[nfgaloisapply(bnf.nf,-y,Qp[1]),nfgaloisapply(bnf.nf,-y,Qp[2])]); t==ellneg(EK,Qp)'))
  P=G('gE[1]')
  I1=G('Ipair(bnf,EK,gE[1],Qp)'); I2P=G('Ipair(bnf,EK,ellmul(E,gE[1],2),Qp)'); I2Q=G('Ipair(bnf,EK,gE[1],ellmul(EK,Qp,2))')
  le=G('leps')
  print(" I(P,Q')/log eps =",(I1/le).__str__()[:30])
  print(" T1a (I(2P,Q')-2I)/log eps =",(G('Ipair(bnf,EK,ellmul(E,gE[1],2),Qp)-2*Ipair(bnf,EK,gE[1],Qp)')/le).__str__()[:30])
  print(" T1b (I(P,2Q')-2I)/log eps =",(G('Ipair(bnf,EK,gE[1],ellmul(EK,Qp,2))-2*Ipair(bnf,EK,gE[1],Qp)')/le).__str__()[:30])
  print(" T1c (I(3P,Q')-3I)/log eps =",(G('Ipair(bnf,EK,ellmul(E,gE[1],3),Qp)-3*Ipair(bnf,EK,gE[1],Qp)')/le).__str__()[:30])
  if G('#gE')>=2:
    print(" T1d (I(P1+P2)-I(P1)-I(P2))/log eps =",(G('Ipair(bnf,EK,elladd(E,gE[1],gE[2]),Qp)-Ipair(bnf,EK,gE[1],Qp)-Ipair(bnf,EK,gE[2],Qp)')/le).__str__()[:30])
    print(" T2 phi on E(Q)xE(Q): I(P1,P2) =",G('Ipair(bnf,EK,gE[1],gE[2])').__str__()[:30])
  # T3 lindep on I mod Q log eps
  G(f'hP=ellheight(E,gE[1]); hQ=ellheight(Ed,gd); Iv=Ipair(bnf,EK,gE[1],Qp);')
  v=G(f'lindep([Iv,leps,hP,hQ,log(2),log(3),log({d}),Pi,log(5),log(7),log(11)])')
  print(" T3 lindep:",v)
