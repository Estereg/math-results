// Enumerate union-closed families on [n] containing the empty set whose nonempty members all have size >= s,
// keeping one representative per orbit of S_n (lexicographically smallest bitset among all relabellings).
// n<=6 (64-bit bitset). Output raw uint64 to stdout. Usage: enum_min n s
#include <bits/stdc++.h>
using namespace std; typedef unsigned long long u64;
int n,s,N; vector<vector<int>> perm; unsigned long long total=0,reps=0; vector<u64> buf;
static inline u64 relabel(u64 fam,const vector<int>& t){ u64 g=0; while(fam){ int m=__builtin_ctzll(fam); fam&=fam-1; g|=1ULL<<t[m]; } return g; }
static void emit(u64 fam){ total++; for(auto&t:perm){ if(relabel(fam,t)<fam) return; } reps++; buf.push_back(fam); if(buf.size()>=1<<16){ fwrite(buf.data(),8,buf.size(),stdout); buf.clear(); } }
static void rec(int m,u64 fam){ if(m==0){ emit(fam|1ULL); return; }
  rec(m-1,fam); if(__builtin_popcount(m)<s) return;
  u64 f=fam>>(m+1); int b=m+1; bool ok=true; while(f){ int t=__builtin_ctzll(f); b+=t; f>>=t; if(!((fam>>(m|b))&1)){ok=false;break;} f>>=1; b++; }
  if(ok) rec(m-1,fam|(1ULL<<m)); }
int main(int argc,char**argv){ n=atoi(argv[1]); s=atoi(argv[2]); N=1<<n; vector<int> p(n); iota(p.begin(),p.end(),0);
  do{ vector<int> t(N); for(int m=0;m<N;m++){ int r=0; for(int b=0;b<n;b++) if(m>>b&1) r|=1<<p[b]; t[m]=r; } perm.push_back(t);}while(next_permutation(p.begin(),p.end()));
  rec(N-1,0); if(!buf.empty()) fwrite(buf.data(),8,buf.size(),stdout); fprintf(stderr,"n=%d minsize=%d families=%llu orbit reps=%llu\n",n,s,total,reps); }
