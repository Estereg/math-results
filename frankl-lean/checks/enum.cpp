// Enumerate all union-closed families on [n] that contain the empty set.
// A family is a bitset over the 2^n subsets (bit m set <=> subset with mask m is a member).
// DFS over masks in decreasing numeric order: A may be included iff A|B is included for all included B>A.
// Output: raw uint64 (n<=6) bitsets to stdout, or just count with "-c".
#include <cstdio>
#include <cstdint>
#include <cstdlib>
#include <vector>
int n; uint64_t cnt=0; bool countOnly=false; std::vector<uint64_t> buf;
static void rec(int m, uint64_t fam){
  if(m==0){ fam|=1ULL; cnt++; if(!countOnly){ buf.push_back(fam); if(buf.size()>=1<<16){ fwrite(buf.data(),8,buf.size(),stdout); buf.clear(); } } return; }
  rec(m-1,fam);
  // can include m?
  uint64_t f=fam>>(m+1); int b=m+1; bool ok=true;
  while(f){ int t=__builtin_ctzll(f); b+=t; f>>=t; if(!((fam>>(m|b))&1)){ok=false;break;} f>>=1; b++; }
  if(ok) rec(m-1,fam|(1ULL<<m));
}
int main(int argc,char**argv){ n=atoi(argv[1]); countOnly=(argc>2); rec((1<<n)-1,0); if(!countOnly&&!buf.empty()) fwrite(buf.data(),8,buf.size(),stdout); fprintf(stderr,"n=%d families=%llu\n",n,(unsigned long long)cnt); }
