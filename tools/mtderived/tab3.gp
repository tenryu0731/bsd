\\ Manin-symbol table over P^1(Z/N), N squarefree, values mod q (q = p^K); same indexing as tab2.gp
mktab3(q,fn)={my(N=ellglobalred(E)[1],F=factor(N)[,1]~,k=#F,sz=prod(i=1,k,F[i]+1),v=vector(sz),c,d,g,idx,rad);
 if(!issquarefree(N),error("N not squarefree"));
 forvec(X=vector(k,i,[0,F[i]]),
   my(cc=vector(k),dd=vector(k));
   for(i=1,k, if(X[i]<F[i], cc[i]=Mod(1,F[i]);dd[i]=Mod(X[i],F[i]), cc[i]=Mod(0,F[i]);dd[i]=Mod(1,F[i])));
   c=lift(chinese(cc)); d=lift(chinese(dd)); if(d==0,d=N);
   while(gcd(c,d)!=1, c+=N);
   g=gcdext(d,-c);
   idx=0; rad=1; for(i=1,k, idx+=X[i]*rad; rad*=F[i]+1);
   v[idx+1]=lift(Mod(-mseval(M,xp,[g[1],g[2];c,d]),q)));
 write(fn,Str(k)); write(fn,Str(F)); for(i=1,sz,write1(fn,Str(v[i]," "))); write(fn,"");}
