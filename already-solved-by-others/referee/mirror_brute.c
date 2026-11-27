// Referee brute force for A400778: union-find on 4nk segments, straight from the definition.
#include <stdio.h>
#include <stdlib.h>
static int n,k; static int p[400];
static int find(int x){while(p[x]!=x){p[x]=p[p[x]];x=p[x];}return x;}
#define SID(r,c,s) (4*((r)*k+(c))+(s))  /* s: 0=W-N 1=N-E 2=E-S 3=S-W */
int main(int argc,char**argv){n=atoi(argv[1]);k=atoi(argv[2]);
 int base[400][2],nb=0; int opt[64][2][2][2]; int m=0;
 for(int r=0;r<n;r++){base[nb][0]=SID(r,0,3);base[nb++][1]=SID(r,0,0);base[nb][0]=SID(r,k-1,1);base[nb++][1]=SID(r,k-1,2);}
 for(int c=0;c<k;c++){base[nb][0]=SID(0,c,0);base[nb++][1]=SID(0,c,1);base[nb][0]=SID(n-1,c,2);base[nb++][1]=SID(n-1,c,3);}
 for(int r=0;r<n;r++)for(int c=0;c<k-1;c++){
  opt[m][0][0][0]=SID(r,c,1);opt[m][0][0][1]=SID(r,c,2);opt[m][0][1][0]=SID(r,c+1,3);opt[m][0][1][1]=SID(r,c+1,0);
  opt[m][1][0][0]=SID(r,c,1);opt[m][1][0][1]=SID(r,c+1,3);opt[m][1][1][0]=SID(r,c,2);opt[m][1][1][1]=SID(r,c+1,0);m++;}
 for(int r=0;r<n-1;r++)for(int c=0;c<k;c++){
  opt[m][0][0][0]=SID(r,c,2);opt[m][0][0][1]=SID(r,c,3);opt[m][0][1][0]=SID(r+1,c,0);opt[m][0][1][1]=SID(r+1,c,1);
  opt[m][1][0][0]=SID(r+1,c,0);opt[m][1][0][1]=SID(r,c,2);opt[m][1][1][0]=SID(r+1,c,1);opt[m][1][1][1]=SID(r,c,3);m++;}
 int N=4*n*k; unsigned long long cnt=0;
 for(unsigned long long mask=0;mask<(1ULL<<m);mask++){
  for(int i=0;i<N;i++)p[i]=i; int comps=N;
  for(int i=0;i<nb;i++){int a=find(base[i][0]),b=find(base[i][1]);if(a!=b){p[a]=b;comps--;}}
  for(int i=0;i<m;i++){int o=(mask>>i)&1;for(int j=0;j<2;j++){int a=find(opt[i][o][j][0]),b=find(opt[i][o][j][1]);if(a!=b){p[a]=b;comps--;}}}
  if(comps==1)cnt++;}
 printf("T(%d,%d)=%llu\n",n,k,cnt);return 0;}
