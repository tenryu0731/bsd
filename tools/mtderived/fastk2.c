#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static ll inv(ll a, ll m){ll t=0,nt=1,r=m,nr=((a%m)+m)%m;while(nr){ll q=r/nr,x;x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;}return r==1?((t%m)+m)%m:-1;}
int K; ll F[16],RAD[16]; ll *QI[16]; int *T;
static inline ll cls(ll c, ll d){ ll idx=0; for(int i=0;i<K;i++){ ll q=F[i], cq=((c%q)+q)%q, dq=((d%q)+q)%q; ll x = cq? dq*QI[i][cq]%q : q; idx+=x*RAD[i]; } return idx; }
int main(int argc,char**argv){
  ll p=atoll(argv[1]); FILE*f=fopen(argv[2],"r"); int k=atoi(argv[3]);
  if(fscanf(f,"%d",&K)!=1) return 2; char buf[4096]; fscanf(f," [");
  for(int i=0;i<K;i++){ if(fscanf(f," %lld ,",&F[i])!=1) return 3; }
  fscanf(f," ]"); ll sz=1; for(int i=0;i<K;i++){RAD[i]=sz; sz*=F[i]+1; QI[i]=malloc(sizeof(ll)*F[i]); for(ll c=1;c<F[i];c++) QI[i][c]=inv(c,F[i]);}
  T=malloc(sizeof(int)*sz); for(ll i=0;i<sz;i++) if(fscanf(f,"%d",&T[i])!=1) return 4; fclose(f);
  ll l[8],n=1; int *dl[8];
  for(int i=0;i<k;i++){ l[i]=atoll(argv[4+2*i]); ll g=atoll(argv[5+2*i]); n*=l[i];
    dl[i]=malloc(sizeof(int)*l[i]); ll x=1; for(ll e=0;e<l[i]-1;e++){dl[i][x]=(int)(e%p); x=x*g%l[i];} dl[i][0]=-1; }
  ll S=0;
  for(ll a=1;a<n;a++){
    ll prod=1; int ok=1;
    for(int i=0;i<k;i++){int d=dl[i][a%l[i]]; if(d<0){ok=0;break;} prod=prod*d%p; if(!prod){ok=0;break;}}
    if(!ok) continue;
    ll pm1=1,qm1=0,p0=0,q0=1; ll v=T[cls(1,0)]; ll A=n,B=a; int kk=0;
    while(B){ ll q=A/B, r=A%B; ll q1=q*q0+qm1; qm1=q0;q0=q1; kk++;
      v+=T[cls(q0,(kk&1)?qm1:-qm1)]; A=B;B=r; }
    S=(S+(v%p)*prod)%p;
  }
  printf("%lld\n",(S%p+p)%p); return 0;
}
