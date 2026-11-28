// For every graph (graph6 on stdin): property (O) = every Hamiltonian path is closable (ends adjacent) or has an
// Ore crossing (ends a=w1,b=wn; some i with a~w_{i+1}, b~w_i).  For graphs with >=1 Hamiltonian path and property (O),
// test whether R(G) (backbite graph) is connected.  Prints counterexamples.
// option -w: weaker property (O') : every Hamiltonian path is within ONE backbite of a closable path (same thing) -- not used.
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
typedef uint64_t u64;
static int n; static unsigned adj[16];
static u64 *paths; static size_t np,cap; static int okO;
static int cmp(const void*a,const void*b){u64 x=*(u64*)a,y=*(u64*)b;return x<y?-1:x>y;}
static inline u64 enc(const int*w){u64 a=0,b=0;for(int i=0;i<n;i++){a=a<<4|w[i];b=b<<4|w[n-1-i];}return a<b?a:b;}
static inline void dec(u64 k,int*w){for(int i=n-1;i>=0;i--){w[i]=k&15;k>>=4;}}
static int w[16]; static unsigned used;
static void dfs(int pos){ if(!okO)return; if(pos==n){ if(w[0]<w[n-1]){
      int a=w[0],b=w[n-1]; int ok=(adj[a]>>b)&1; for(int i=1;i+2<n&&!ok;i++) if((adj[a]>>w[i+1]&1)&&(adj[b]>>w[i]&1))ok=1;
      if(!ok){okO=0;return;}
      if(np==cap){cap=cap?cap*2:1024;paths=realloc(paths,cap*8);} paths[np++]=enc(w);} return;}
  unsigned nb=adj[w[pos-1]]&~used; while(nb){int c=__builtin_ctz(nb);nb&=nb-1;w[pos]=c;used|=1u<<c;dfs(pos+1);used&=~(1u<<c);}}
static size_t idx(u64 k){size_t lo=0,hi=np;while(lo<hi){size_t m=(lo+hi)/2;if(paths[m]<k)lo=m+1;else hi=m;}return lo;}
int main(int argc,char**argv){
  char line[256]; u64 ng=0,nO=0,nbad=0; int *vis=NULL,*q=NULL; size_t acap=0;
  while(fgets(line,sizeof line,stdin)){
    n=line[0]-63; memset(adj,0,sizeof adj); int bit=0; const char*p=line+1;
    for(int j=1;j<n;j++)for(int i=0;i<j;i++){int b=(p[bit/6]-63)>>(5-bit%6)&1;bit++; if(b){adj[i]|=1u<<j;adj[j]|=1u<<i;}}
    ng++; np=0; okO=1; for(int s=0;s<n&&okO;s++){w[0]=s;used=1u<<s;dfs(1);}
    if(!okO||np==0)continue; nO++;
    qsort(paths,np,8,cmp);
    if(np>acap){acap=np*2;vis=realloc(vis,acap*4);q=realloc(q,acap*4);}
    memset(vis,0,np*4); int h=0,t=0; q[t++]=0;vis[0]=1; int x[16],y[16];
    while(h<t){ dec(paths[q[h++]],x);
      for(int side=0;side<2;side++){ if(side)for(int a=0;a<n/2;a++){int tt=x[a];x[a]=x[n-1-a];x[n-1-a]=tt;}
        for(int k=2;k<n;k++) if(adj[x[0]]>>x[k]&1){ for(int a=0;a<k;a++)y[a]=x[k-1-a]; for(int a=k;a<n;a++)y[a]=x[a];
          size_t j=idx(enc(y)); if(!vis[j]){vis[j]=1;q[t++]=j;} }}}
    if((size_t)t!=np){nbad++; int md=n; for(int v=0;v<n;v++){int d=__builtin_popcount(adj[v]); if(d<md)md=d;} printf("COUNTEREX n=%d paths=%zu reached=%d mindeg=%d %s",n,np,t,md,line);}
  }
  printf("graphs=%llu withO=%llu disconnected=%llu\n",(unsigned long long)ng,(unsigned long long)nO,(unsigned long long)nbad); return 0;}
