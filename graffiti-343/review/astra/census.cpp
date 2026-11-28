// Free trees by centroid decomposition. Rooted shapes are multisets of rooted children.
// Each shape stores its parent array in preorder; no graph-isomorphism library.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdlib>
#include <iostream>
#include <vector>
using namespace std;
constexpr int M=32;
struct Shape {int n; array<unsigned char,M> p{};};
vector<Shape> shapes;
vector<int> first{0,0}; // first[s] starts size s
array<int,M> stackids;
Shape join(int depth){
 Shape t{1}; for(int i=0;i<depth;i++){auto &s=shapes[stackids[i]]; int off=t.n;
 t.p[off]=0;for(int v=1;v<s.n;v++)t.p[off+v]=off+s.p[v];t.n+=s.n;}return t;
}
template<class F> void parts(int rem,int hi,int depth,F &emit){
 if(!rem){emit(depth);return;}
 for(int i=min(hi,(int)shapes.size()-1);i>=0;i--){
 int s=shapes[i].n;if(s>rem){i=first[rem+1];continue;}
 stackids[depth]=i;parts(rem-s,i,depth+1,emit);}
}
long long countT,exceptions,eqB,eq343,alt;
void check(Shape t){
 int n=t.n,d[M]={},h[M]={},a=0,b=0,c=0;
 unsigned nei[M]={}; for(int v=1;v<n;v++){int p=t.p[v];d[v]++;d[p]++;nei[p]|=1u<<v;nei[v]|=1u<<p;}
 for(int v=0;v<n;v++){h[d[v]]++;c+=d[v]==2;if(v&&d[v]==2&&d[t.p[v]]==2)--c;}
 int x=0,y=0; for(int i=0;i<n;i++)for(int j=0;j<h[i];j++){x+=i;a+=x<=n-1;}
 for(int i=n-1;i>=0;i--)for(int j=0;j<h[i];j++){y+=n-1-i;b+=2*y<=(n-1)*(n-2);}
 // Minimum hitting set of the open neighborhoods: process vertices deepest first.
 // If uncovered, choose its parent (root: any child). A child chosen instead
 // covers only this vertex and deeper grandchildren, which are already covered.
 unsigned hit=0,sel=0;for(int v=n-1;v>=0;--v)if(!(hit>>v&1)){int w=v?t.p[v]:1;sel|=1u<<w;hit|=nei[w];}
 int g=popcount(sel);
 if(n<=13){int z=n;for(unsigned s=0;s<(1u<<n);s++){if(popcount(s)>=z)continue;bool ok=true;
 for(int v=0;v<n;v++)if(!(s&nei[v])){ok=false;break;}if(ok)z=popcount(s);}assert(g==z);}
 bool ex=h[1]==2&&n%4==2;int formula=n/2+(n%2&&h[1]>=n/2);
 if(g>b+(c+1)/2||((2*g>n+c)!=ex)||2*g>n+c+ex||b!=formula||b>a){cerr<<"failure n="<<n<<" parents:";for(int v=1;v<n;v++)cerr<<' '<<(int)t.p[v];cerr<<endl;abort();}
 countT++;exceptions+=ex;eqB+=2*g==n+c;eq343+=h[2]&&g==b+(c+1)/2;alt+=h[n-3]>0;
}
int main(int argc,char**argv){
 int mx=argc>1?atoi(argv[1]):26;assert(mx>=3&&mx<=28);
 for(int s=1;s<=mx/2;s++){vector<Shape> more;auto f=[&](int k){more.push_back(join(k));};parts(s-1,shapes.size()-1,0,f);
 shapes.insert(shapes.end(),more.begin(),more.end()); first.push_back(shapes.size());}
 long long expected[]={1,1,1,1,2,3,6,11,23,47,106,235,551,1301,3159,7741,19320,48629,123867,317955,823065,2144505,5623756,14828074,39299897,104636890,279793450,751065460,2023443032};
 cout<<"n trees exceptional eqB eq343(D2 nonempty) alternative-D2-nonempty seconds"<<endl;
 for(int n=3;n<=mx;n++){auto start=chrono::steady_clock::now();countT=exceptions=eqB=eq343=alt=0;
 auto f=[&](int k){check(join(k));};parts(n-1,first[(n-1)/2+1]-1,0,f);
 if(n%2==0)for(int i=first[n/2];i<first[n/2+1];i++)for(int j=first[n/2];j<=i;j++){
 Shape t=shapes[i];int off=t.n;t.p[off]=0;for(int v=1;v<off;v++)t.p[off+v]=off+shapes[j].p[v];t.n*=2;check(t);}
 assert(countT==expected[n]);cout<<n<<' '<<countT<<' '<<exceptions<<' '<<eqB<<' '<<eq343<<' '<<alt<<' '<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;}
}
