// Reads graph6 lines (n<=12). Options: -c complement input; -m only edge-minimal Dirac graphs; -a no degree filter.
// For each graph with min degree >= n/2: counts Hamiltonian paths (DP) and size of backbite component of one path (BFS).
// Prints graphs where they differ.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n; static unsigned adj[16];
static u64 *tab; static u64 tsz=0, tcnt;
static u64 *queue; static u64 qcap=0;
static inline u64 hsh(u64 x){x^=x>>33;x*=0xff51afd7ed558ccdULL;x^=x>>33;x*=0xc4ceb9fe1a85ec53ULL;x^=x>>33;return x;}
static void tinit(u64 need){u64 s=1024;while(s<need*2)s<<=1; if(s>tsz){free(tab);tab=malloc(s*8);tsz=s;} else s=tsz; memset(tab,0xff,tsz*8);tcnt=0;}
static int tins(u64 k){u64 m=tsz-1,i=hsh(k)&m;while(tab[i]!=~0ULL){if(tab[i]==k)return 0;i=(i+1)&m;}tab[i]=k;tcnt++;return 1;}
static inline u64 enc(const int*w){ // canonical orientation
  u64 a=0,b=0;for(int i=0;i<n;i++){a=a<<4|w[i];b=b<<4|w[n-1-i];}return a<b?a:b;}
static inline void dec(u64 k,int*w){for(int i=n-1;i>=0;i--){w[i]=k&15;k>>=4;}}
static u64 countHP(void){ // number of unoriented Hamiltonian paths
  static u64 *dp=NULL; static int dn=0; if(dn<n){free(dp);dp=malloc(((size_t)1<<n)*n*8);dn=n;}
  size_t N=(size_t)1<<n; memset(dp,0,N*n*8);
  for(int v=0;v<n;v++)dp[((size_t)1<<v)*n+v]=1;
  u64 tot=0;
  for(size_t S=1;S<N;S++)for(int v=0;v<n;v++){u64 c=dp[S*n+v];if(!c)continue;
    if(S==N-1){tot+=c;continue;}
    unsigned nb=adj[v]&~(unsigned)S;while(nb){int u=__builtin_ctz(nb);nb&=nb-1;dp[(S|((size_t)1<<u))*n+u]+=c;}}
  return tot/2;}
static int findHP(int*w){ // DFS for one Hamiltonian path
  int pos=0; unsigned used; int choice[16];
  for(int s=0;s<n;s++){w[0]=s;used=1u<<s;pos=1;choice[1]=0;
    while(pos>=1){ if(pos==n)return 1; int found=0;
      for(int c=choice[pos];c<n;c++){ if((adj[w[pos-1]]>>c&1)&&!(used>>c&1)){w[pos]=c;used|=1u<<c;choice[pos]=c+1;pos++;choice[pos]=0;found=1;break;}}
      if(!found){pos--; if(pos>=1)used&=~(1u<<w[pos]);}
    }}
  return 0;}
static u64 bfs(const int*w0,u64 total){
  tinit(total+16); if(qcap<total+16){free(queue);qcap=total+16;queue=malloc(qcap*8);}
  u64 h=0,t=0; u64 k=enc(w0); tins(k); queue[t++]=k; int w[16],x[16];
  while(h<t){ dec(queue[h++],w);
    for(int side=0;side<2;side++){
      if(side){for(int i=0;i<n/2;i++){int tmp=w[i];w[i]=w[n-1-i];w[n-1-i]=tmp;}}
      for(int kk=2;kk<n;kk++) if(adj[w[0]]>>w[kk]&1){ // add w0-w[kk], delete w[kk-1]-w[kk]
        for(int i=0;i<kk;i++)x[i]=w[kk-1-i]; for(int i=kk;i<n;i++)x[i]=w[i];
        u64 e=enc(x); if(tins(e)){ if(t>=qcap){fprintf(stderr,"overflow\n");exit(2);} queue[t++]=e;}
      }}
  }
  return t;}
int main(int argc,char**argv){
  int comp=0,minimal=0,all=0,clos=0,ore=0,quiet=0; for(int i=1;i<argc;i++){if(!strcmp(argv[i],"-c"))comp=1;if(!strcmp(argv[i],"-m"))minimal=1;if(!strcmp(argv[i],"-a"))all=1;if(!strcmp(argv[i],"-o"))clos=1;if(!strcmp(argv[i],"-O"))ore=1;if(!strcmp(argv[i],"-q"))quiet=1;}
  char line[256]; u64 ng=0,ntest=0,nbad=0,maxhp=0,nnohp=0;
  while(fgets(line,sizeof line,stdin)){
    n=line[0]-63; memset(adj,0,sizeof adj); int bit=0; const char*p=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){int b=(p[bit/6]-63)>>(5-bit%6)&1;bit++; if(b^comp){adj[i]|=1u<<j;adj[j]|=1u<<i;}}
    ng++; int deg[16],ok=1; for(int v=0;v<n;v++){deg[v]=__builtin_popcount(adj[v]); if(2*deg[v]<n)ok=0;}
    if(clos){ // Bondy-Chvatal closure must be complete
      unsigned a2[16]; memcpy(a2,adj,sizeof a2); int ch=1; while(ch){ch=0; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!(a2[u]>>v&1)&&__builtin_popcount(a2[u])+__builtin_popcount(a2[v])>=n){a2[u]|=1u<<v;a2[v]|=1u<<u;ch=1;}}
      ok=1; for(int v=0;v<n;v++) if(__builtin_popcount(a2[v])!=n-1)ok=0; }
    if(ore){ ok=1; for(int u=0;u<n;u++)for(int v=u+1;v<n;v++) if(!(adj[u]>>v&1)&&deg[u]+deg[v]<n)ok=0; }
    if(!ok&&!all)continue;
    if(minimal){int thr=(n+1)/2,mn=1; for(int u=0;u<n&&mn;u++)for(int v=u+1;v<n;v++)if((adj[u]>>v&1)&&deg[u]>thr&&deg[v]>thr){mn=0;break;} if(!mn)continue;}
    ntest++; u64 tot=countHP(); if(tot>maxhp)maxhp=tot; if(tot==0){nnohp++;continue;}
    int w[16]; if(!findHP(w)){fprintf(stderr,"bug\n");return 3;}
    u64 r=bfs(w,tot);
    if(r!=tot){nbad++; if(!quiet||nbad<=3)printf("DISCONNECTED n=%d total=%llu reached=%llu %s%s",n,(unsigned long long)tot,(unsigned long long)r,comp?"(complement of) ":"",line);fflush(stdout);}
  }
  printf("read=%llu tested=%llu disconnected=%llu noHP=%llu maxHP=%llu\n",(unsigned long long)ng,(unsigned long long)ntest,(unsigned long long)nbad,(unsigned long long)nnohp,(unsigned long long)maxhp);
  return 0;}
