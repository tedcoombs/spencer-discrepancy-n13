// Independent check of the 4-anchor cases (f=11, f=12), written separately from verify.cpp.
// Differences from verify.cpp: signings are NOT quotiented by antipode (all 8192 kept, counts halved at the end);
// a row's covered set is computed from the definition (number of disagreements d on the support, |k-2d| >= 7);
// nothing is cached; EVERY composition of 13 into 8 column blocks is tried (no "largest block first" reduction).
#include <bits/stdc++.h>
#include <omp.h>
using namespace std;
struct W { int blk[8]; uint8_t inU[8192]; int G11,G13; unsigned m,c; };
static void rows(W& w,int j,int off,int used){
  if(j==8){ if(used!=11&&used!=13)return; int k=used, g=0;
    for(unsigned x=0;x<8192;x++){ if(w.inU[x])continue; int d=__builtin_popcount((x^w.c)&w.m); int s=k-2*d; if(s>=7||s<=-7)g++; }
    g/=2; if(k==11)w.G11=max(w.G11,g); else w.G13=max(w.G13,g); return; }
  int n=w.blk[j]; if(used+(13-off)<11) return;
  unsigned m0=w.m,c0=w.c;
  for(int p=0;p<=n;p++)for(int q=0;p+q<=n;q++){            // p plus, q minus, rest zero, in this block
    w.m=m0|(((1u<<(p+q))-1)<<off); w.c=c0|(((1u<<q)-1)<<(off+p));
    rows(w,j+1,off+n,used+p+q);
  }
  w.m=m0; w.c=c0;
}
int main(){
  vector<array<int,8>> comps; array<int,8> b{};
  function<void(int,int)> gen=[&](int j,int left){ if(j==7){b[7]=left;comps.push_back(b);return;} for(int n=0;n<=left;n++){b[j]=n;gen(j+1,left-n);} };
  gen(0,13);
  int best11=0,best12=0;
  #pragma omp parallel
  { W w; int l11=0,l12=0;
    #pragma omp for schedule(dynamic,16)
    for(size_t i=0;i<comps.size();i++){
      for(int j=0;j<8;j++)w.blk[j]=comps[i][j];
      unsigned cen[4]={0,0,0,0}; int off=0;
      for(int l=0;l<8;l++){ unsigned bl=((1u<<w.blk[l])-1)<<off; off+=w.blk[l]; for(int t=1;t<4;t++) if((l>>(t-1))&1) cen[t]|=bl; }
      int nU=0;
      for(unsigned x=0;x<8192;x++){ int in=0; for(int t=0;t<4;t++){ int d=__builtin_popcount(x^cen[t]); if(13-2*d>=7||13-2*d<=-7)in=1; } w.inU[x]=in; nU+=in; }
      nU/=2; w.G11=w.G13=0; w.m=w.c=0; rows(w,0,0,0);
      l11=max(l11, nU+7*w.G13+2*max(160,w.G11));
      l12=max(l12, nU+8*w.G13+1*max(160,w.G11));
    }
    #pragma omp critical
    { best11=max(best11,l11); best12=max(best12,l12); }
  }
  printf("4 anchors, %zu block counts (all compositions): f=11 upper=%d f=12 upper=%d\n",comps.size(),best11,best12);
}
