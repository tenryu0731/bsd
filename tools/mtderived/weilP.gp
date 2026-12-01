\\ B_W(P,Q) = e_p(kappa(P), (Frob-1) kappa(Q)), kappa(X) = (Frob-1)(X/p), computed in F_{l^p}; returns log_eta mod p
divp(Ep,a,X,p,l)={if(X==[0],return([0])); my(gx=lift(X[1])*a^0,gy=lift(X[2])*a^0,P0=[gx,gy],xn=ellxn(Ep,p),f,xs,R=0);
 f=subst(xn[1],'x,'X)-gx*subst(xn[2],'x,'X); xs=polrootsmod(f,a);
 foreach(xs,x1, my(yy=ellordinate(Ep,x1)); foreach(yy,y1, my(Rr=[x1,y1]); if(ellmul(Ep,Rr,p)==P0,R=Rr;break)); if(R,break)); R}
kap(Ep,R,l)=if(R==[0],[0],elladd(Ep,[R[1]^l,R[2]^l],ellneg(Ep,R)));
bwPQ(l,p,P,Q)={my(a=ffgen(l^p,'a),Ep=ellinit(E,a),RP,RQ,kP,kQ,NkQ,w,e=znprimroot(l));
 RP=divp(Ep,a,P*Mod(1,l),p,l); RQ=divp(Ep,a,Q*Mod(1,l),p,l); if(RP==0||RQ==0,return(-1));
 kP=kap(Ep,RP,l); kQ=kap(Ep,RQ,l); NkQ=kap(Ep,kQ,l);
 if(kP==[0]||NkQ==[0],return(0)); w=ellweilpairing(Ep,kP,NkQ,p); w=polcoef(w.pol,0);
 lift(Mod(znlog(Mod(w,l),e),p))}
