\\ Kurihara numbers vs local Kummer invariants
init(ai)={E=ellinit(ai);[M,xp]=msfromell(E,1);}
ms(r)=-mseval(M,xp,[r,oo]);
\\ Kurihara prime test for p: returns 0 or the lambda-data
kp(l,p)={my(N=ellglobalred(E)[1],ap,G,m);
 if(N%l==0||l%p!=1||(l-1)%(p^2)==0,return(0));
 ap=ellap(E,l); if((ap-2)%p,return(0));
 m=l+1-ap; if(m%(p^2)==0,return(0)); 1}
\\ lambda: E(Q)->Z/p at l, for points list Ps
lam(l,p,Ps)={my(El=ellinit(E,l),m=ellcard(El),G,g,T,res=vector(#Ps));
 G=ellgroup(El,,1); \\ [n,cyc,gens]
 \\ find T generating m/p * E(F_l)
 T=0; foreach(G[3],g, my(t=ellmul(El,g,m/p)); if(t!=[0],T=t;break));
 for(i=1,#Ps, my(Q=ellmul(El,Ps[i]*Mod(1,l),m/p),k=-1);
   if(Q==[0],k=0, for(j=1,p-1, if(ellmul(El,T,j)==Q,k=j;break)));
   res[i]=k);
 res}
\\ Kurihara number of depth 2 at n=l1 l2
dk2(l1,l2,p)={my(n=l1*l2,e1=znprimroot(l1),e2=znprimroot(l2),s=0);
 for(a=1,n-1, if(gcd(a,n)==1, s+=ms(a/n)*znlog(a,e1)*znlog(a,e2)));
 Mod(s,p)}
dk1(l1,p)={my(e1=znprimroot(l1),s=0);
 for(a=1,l1-1, s+=ms(a/l1)*znlog(a,e1)); Mod(s,p)}
\\ beta' = log_eta of Tate pairing t(T,G) where G generator with (m/p)G=T, as in lam()
betaT(l,p)={my(El=ellinit(E,l),m=ellcard(El),G=ellgroup(El,,1),g0,T,v,e=znprimroot(l));
 foreach(G[3],g, my(t=ellmul(El,g,m/p)); if(t!=[0],T=t;g0=g;break));
 v=elltatepairing(El,T,g0,p); lift(Mod(znlog(lift(v),e),p))}
dk3(l1,l2,l3,p)={my(n=l1*l2*l3,e1=znprimroot(l1),e2=znprimroot(l2),e3=znprimroot(l3),s=0);
 for(a=1,n-1, if(gcd(a,n)==1, s+=ms(a/n)*znlog(a,e1)*znlog(a,e2)*znlog(a,e3)));
 Mod(s,p)}
