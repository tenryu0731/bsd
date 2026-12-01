// 3-variable Mazur–Tate coefficients: M = l1*l2*p^(n+1);
// G = (Z/l1)^x/p^N1 x (Z/l2)^x/p^N2 x (1+pZ)/(1+p^(n+1)Z), x_i = sigma_i - 1, y = gamma - 1
// output: coefficients of x1^a x2^b y^c (a+b+c<=3) mod q = p^KK, binomial basis
// usage: theta3 p KK tab l1 g1 N1 l2 g2 N2 n     (l2=1 => 2-variable with l1 only; l1=l2=1 => theta_{p^{n+1}})
#include <stdio.h>
#include <stdlib.h>
typedef long long ll;
static ll inv(ll a, ll m){ll t=0,nt=1,r=m,nr=((a%m)+m)%m;while(nr){ll q=r/nr,x;x=t-q*nt;t=nt;nt=x;x=r-q*nr;r=nr;nr=x;}return r==1?((t%m)+m)%m:-1;}
int K; ll F[16],RAD[16]; ll *QI[16]; ll *T;
static inline ll cls(ll c, ll d){ ll idx=0; for(int i=0;i<K;i++){ ll q=F[i], cq=((c%q)+q)%q, dq=((d%q)+q)%q; ll x = cq? dq*QI[i][cq]%q : q; idx+=x*RAD[i]; } return idx; }
static int *mkdl(ll l, ll g, ll pN){ int *dl=malloc(sizeof(int)*(l+1)); if(l==1){dl[0]=0;return dl;} ll x=1; for(ll e=0;e<l-1;e++){dl[x]=(int)(e%pN); x=x*g%l;} dl[0]=-1; return dl; }
static ll binom(ll i,int k,ll q){ // C(i,k) mod q exactly (i small)
  __int128 v=1; for(int t=0;t<k;t++) v*= (i-t); for(int t=2;t<=k;t++) v/=t; ll r=(ll)(v%q); return r<0?r+q:r; }
int main(int argc,char**argv){
  if(argc<11){fprintf(stderr,"usage\n");return 1;}
  ll p=atoll(argv[1]); int KK=atoi(argv[2]); FILE*f=fopen(argv[3],"r"); if(!f) return 9;
  ll l1=atoll(argv[4]), g1=atoll(argv[5]); int N1=atoi(argv[6]);
  ll l2=atoll(argv[7]), g2=atoll(argv[8]); int N2=atoi(argv[9]); int n=atoi(argv[10]);
  ll q=1; for(int i=0;i<KK;i++) q*=p;
  if(fscanf(f,"%d",&K)!=1) return 2; if(fscanf(f," [")){};
  for(int i=0;i<K;i++){ if(fscanf(f," %lld ,",&F[i])!=1) return 3; }
  if(fscanf(f," ]")){}; ll sz=1; for(int i=0;i<K;i++){RAD[i]=sz; sz*=F[i]+1; QI[i]=malloc(sizeof(ll)*F[i]); for(ll c=1;c<F[i];c++) QI[i][c]=inv(c,F[i]);}
  T=malloc(sizeof(ll)*sz); for(ll i=0;i<sz;i++) if(fscanf(f,"%lld",&T[i])!=1) return 4; fclose(f);
  ll p1=1,p2=1; for(int i=0;i<N1;i++) p1*=p; for(int i=0;i<N2;i++) p2*=p;
  int *d1=mkdl(l1,g1,p1), *d2=mkdl(l2,g2,p2);
  ll pn=1; for(int i=0;i<n;i++) pn*=p; ll P1=pn*p;
  int *dp=malloc(sizeof(int)*P1); for(ll a=0;a<P1;a++) dp[a]=-1;
  { ll ip=inv((p-1)%pn,pn); int *ex=malloc(sizeof(int)*P1); for(ll a=0;a<P1;a++) ex[a]=-1;
    ll x=1; for(ll e=0;e<pn;e++){ ex[x]=(int)e; x=x*(1+p)%P1; }
    for(ll a=1;a<P1;a++) if(a%p){ ll y=1; for(int t=0;t<p-1;t++) y=y*a%P1; dp[a]=(int)((ex[y]*ip)%pn); } }
  // monomial list
  int MA[20],MB[20],MC[20],nm=0; for(int d=0;d<=3;d++) for(int a=d;a>=0;a--) for(int b=d-a;b>=0;b--){int c=d-a-b; MA[nm]=a;MB[nm]=b;MC[nm]=c;nm++;}
  // binomial tables
  ll maxi = p1>p2?p1:p2; if(pn>maxi) maxi=pn;
  ll *BT=malloc(sizeof(ll)*4*maxi); for(ll i=0;i<maxi;i++) for(int k=0;k<4;k++) BT[4*i+k]=binom(i,k,q);
  // accumulate v by (i1,i2,j) cell first
  ll ncell=p1*p2*pn; ll *S=calloc(ncell,sizeof(ll));
  ll M=l1*l2*P1;
  for(ll a=1;a<M;a++){
    if(a%p==0) continue; int i1=d1[a%l1]; if(i1<0) continue; int i2=d2[a%l2]; if(i2<0) continue; ll j=dp[a%P1];
    ll qm1=0,q0=1; ll v=T[cls(1,0)]; ll A=M,B=a; int kk=0;
    while(B){ ll qq=A/B, r=A%B; ll q1=qq*q0+qm1; qm1=q0;q0=q1; kk++; v+=T[cls(q0,(kk&1)?qm1:-qm1)]; A=B;B=r; }
    ll c=((ll)i1*p2+i2)*pn+j; S[c]=(S[c]+v)%q;
  }
  ll out[20]={0};
  for(ll i1=0;i1<p1;i1++) for(ll i2=0;i2<p2;i2++) for(ll j=0;j<pn;j++){ ll v=S[(i1*p2+i2)*pn+j]; if(!v) continue; v=(v%q+q)%q;
    for(int m=0;m<nm;m++){ __int128 t=(__int128)v*BT[4*i1+MA[m]]%q*BT[4*i2+MB[m]]%q*BT[4*j+MC[m]]%q; out[m]=(ll)((out[m]+t)%q);} }
  for(int m=0;m<nm;m++) printf("%d%d%d:%lld ",MA[m],MB[m],MC[m],out[m]); printf("\n"); return 0;
}
