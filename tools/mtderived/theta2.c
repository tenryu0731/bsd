// 2-variable Mazur–Tate coefficients: M = l * p^(n+1); G = (Z/l)^x / p^Nl  x  (1+pZ)/(1+p^(n+1)Z)
// output [1] [x] [y] [x^2] [xy] [y^2] mod q=p^K
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static ll inv(ll a, ll m){ll t=0,nt=1,r=m,nr=((a%m)+m)%m;while(nr){ll q=r/nr,x;x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;}return r==1?((t%m)+m)%m:-1;}
int K; ll F[16],RAD[16]; ll *QI[16]; ll *T;
static inline ll cls(ll c, ll d){ ll idx=0; for(int i=0;i<K;i++){ ll q=F[i], cq=((c%q)+q)%q, dq=((d%q)+q)%q; ll x = cq? dq*QI[i][cq]%q : q; idx+=x*RAD[i]; } return idx; }
int main(int argc,char**argv){
  ll p=atoll(argv[1]); int KK=atoi(argv[2]); FILE*f=fopen(argv[3],"r"); ll l=atoll(argv[4]), g=atoll(argv[5]); int Nl=atoi(argv[6]), n=atoi(argv[7]);
  ll q=1; for(int i=0;i<KK;i++) q*=p;
  if(fscanf(f,"%d",&K)!=1) return 2; fscanf(f," [");
  for(int i=0;i<K;i++){ if(fscanf(f," %lld ,",&F[i])!=1) return 3; }
  fscanf(f," ]"); ll sz=1; for(int i=0;i<K;i++){RAD[i]=sz; sz*=F[i]+1; QI[i]=malloc(sizeof(ll)*F[i]); for(ll c=1;c<F[i];c++) QI[i][c]=inv(c,F[i]);}
  T=malloc(sizeof(ll)*sz); for(ll i=0;i<sz;i++) if(fscanf(f,"%lld",&T[i])!=1) return 4; fclose(f);
  ll pN=1; for(int i=0;i<Nl;i++) pN*=p;
  ll pn=1; for(int i=0;i<n;i++) pn*=p; ll P1=pn*p; // p^(n+1)
  // tame dlog mod p^Nl
  int *dl=malloc(sizeof(int)*(l+1)); if(l==1){dl[0]=0;} else { ll x=1; for(ll e=0;e<l-1;e++){dl[x]=(int)(e%pN); x=x*g%l;} dl[0]=-1; }
  // cyclotomic: j(a) = dlog_{1+p}(a^(p-1)) / (p-1) mod p^n
  int *dp=malloc(sizeof(int)*P1); for(ll a=0;a<P1;a++) dp[a]=-1;
  { ll ip=inv((p-1)%pn,pn); ll x=1; for(ll e=0;e<pn;e++){ // x = (1+p)^e mod p^(n+1)
      // all a with a^(p-1) = x
      dp[x] = (int)(e%pn); x=x*(1+p)%P1; }
    for(ll a=1;a<P1;a++) if(a%p){ ll y=1; for(int t=0;t<p-1;t++) y=y*a%P1; ll e=dp[y]; } // placeholder (unused)
    // build properly: map a -> e*ip
    int *tmp=malloc(sizeof(int)*P1); for(ll a=0;a<P1;a++) tmp[a]=-1;
    for(ll a=1;a<P1;a++) if(a%p){ ll y=1; for(int t=0;t<p-1;t++) y=y*a%P1; tmp[a]=(int)((dp[y]*ip)%pn); }
    dp=tmp; }
  ll M=l*P1; ll c[6]={0,0,0,0,0,0};
  for(ll a=1;a<M;a++){
    if(a%p==0) continue; int i=dl[a%l]; if(i<0) continue; ll j=dp[a%P1];
    ll pm1=1,qm1=0,p0=0,q0=1; ll v=T[cls(1,0)]; ll A=M,B=a; int kk=0;
    while(B){ ll qq=A/B, r=A%B; ll q1=qq*q0+qm1; qm1=q0;q0=q1; kk++; v+=T[cls(q0,(kk&1)?qm1:-qm1)]; A=B;B=r; }
    v%=q; if(v<0) v+=q;
    ll ii=i, jj=j;
    c[0]=(c[0]+v)%q; c[1]=(c[1]+v*ii)%q; c[2]=(c[2]+v*jj)%q;
    c[3]=(c[3]+v*((ii*(ii-1)/2)%q))%q; c[4]=(c[4]+v*((ii*jj)%q))%q; c[5]=(c[5]+v*((jj*(jj-1)/2)%q))%q;
  }
  printf("%lld %lld %lld %lld %lld %lld\n",c[0],c[1],c[2],c[3],c[4],c[5]); return 0;
}
