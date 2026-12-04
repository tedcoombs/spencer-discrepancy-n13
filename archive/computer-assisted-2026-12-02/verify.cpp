
// C++17: g++ -O3 -std=c++17 verify.cpp -o verify && ./verify
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <vector>
using namespace std;
constexpr unsigned ALL=8191;
using Bits=array<uint64_t,64>;
int pop(unsigned i){return __builtin_popcount(i);}
// List all signings in a radius-r ball on the supported positions,
// fill the free positions, and identify each signing with its negative.
Bits ball(unsigned m,unsigned center){
 Bits b{};int r=(int(pop(m))-7)/2;
 for(unsigned flip=m;;flip=(flip-1)&m){
  if(pop(flip)<=r){unsigned free=ALL^m;
   for(unsigned v=free;;v=(v-1)&free){unsigned x=(center^flip)|v; x=min(x,ALL^x);b[x/64]|=uint64_t(1)<<(x%64);if(v==0)break;}
  }if(flip==0)break;
 }return b;
}
vector<Bits> cache[8192];
vector<unsigned> idx[8192];
const Bits& cover(unsigned m,unsigned c){return cache[m][idx[m][min(c,m^c)]];}
void setup(){for(unsigned m=0;m<=ALL;++m) if(pop(m)==11||m==ALL){
  idx[m].resize(m/2+1); cache[m].reserve(1u<<(pop(m)-1));
  for(unsigned c=m;;c=(c-1)&m){if(c<(m^c)){idx[m][c]=cache[m].size();cache[m].push_back(ball(m,c));}if(!c)break;}
 }}
int size(const Bits& b){int s=0;for(auto a:b)s+=__builtin_popcountll(a);return s;}
int capacity(int k){if(k<7)return 0;int total=1, choose=1; for(int j=1;j<=(k-7)/2;++j){choose=choose*(k-j+1)/j;total+=choose;}return total<<(13-k);}
int other_short=0;
int A,B,cols[8],g11,g13;Bits united;int best[13], classes;
void addrow(int j,int off,int used,unsigned m,unsigned c){
 if(used>13||used+13-off<11)return;
 if(j==B){if(used!=11&&used!=13)return;int g=0;auto& cov=cover(m,c);for(int i=0;i<64;i++)g+=__builtin_popcountll(cov[i]&~united[i]);auto& z=used==11?g11:g13;z=max(z,g);return;}
 for(int pos=0;pos<=cols[j];++pos)for(int neg=0;pos+neg<=cols[j];++neg){unsigned mask=((1u<<(pos+neg))-1)<<off;unsigned sign=((1u<<neg)-1)<<off;addrow(j+1,off+cols[j],used+pos+neg,m|mask,c|sign);}
}
void split(int j,int left){
 if(j+1<B){for(int n=0;n<=left;++n){cols[j]=n;split(j+1,left-n);}return;}cols[j]=left;
 // Negating any of anchors 2,...,A translates all block labels by XOR;
 // translate a largest block to label 0. Ties need not be eliminated.
 if(cols[0]!=*max_element(cols,cols+B))return;
 int off=0;unsigned centers[4]{};
 for(int l=0;l<B;++l){unsigned block=((1u<<cols[l])-1)<<off;off+=cols[l];for(int t=1;t<A;++t)if(l&(1<<(t-1)))centers[t]|=block;}
 united={};for(int t=0;t<A;++t){auto& a=cover(ALL,centers[t]);for(int i=0;i<64;++i)united[i]|=a[i];}
 g11=g13=0;addrow(0,0,0,0,0);++classes;
 for(int f=6;f<=12;++f)best[f]=max(best[f],size(united)+(f-A)*g13+(13-f)*max(other_short,g11));
}
int main(){int shortcap=0;for(int k=0;k<13;++k){shortcap=max(shortcap,capacity(k));if(k!=11)other_short=max(other_short,capacity(k));}int ub=0;for(int f=0;f<=5;++f)ub=max(ub,f*capacity(13)+(13-f)*shortcap);assert(ub==4034 && ub<4096);cout<<"f<=5 upper="<<ub<<endl;setup();assert(size(cover(ALL,0))==378);
 int expected[13]={0,0,0,0,0,0,3974,4074,4015,3965,4045,3992,4062};
 for(A=1;A<=4;++A){B=1<<(A-1);classes=0;fill(best,best+13,0);split(0,13);cout<<A<<" anchors, "<<classes<<" block counts:";
 for(int f=6;f<=12;++f)if(A==(f<=7?1:(f==8?2:(f<=10?3:4)))){cout<<" f="<<f<<" upper="<<best[f];assert(best[f]==expected[f]&&best[f]<4096);}cout<<endl;}
}
