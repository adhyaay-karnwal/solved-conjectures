#include <vector>
#include <array>
#include <string>
#include <set>
#include <map>
#include <random>
#include <chrono>
#include <cmath>
#include <cstdio>
#include <cstdlib>
#include <cstdint>
#include <cstring>
#include <algorithm>
#include <functional>
#include <numeric>
#include <utility>
using namespace std; typedef double D;
struct Ctx{int k,np,npart;vector<vector<int>> blocks;vector<array<int,2>> pr;vector<vector<pair<int,int>>> spl;int cnt[256];int pi[8][8];};
static Ctx C;
extern "C" {
void init(int k,int npart,const int*lab){C.k=k;C.npart=npart;C.np=0;C.blocks.clear();for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)C.pi[i][j]=C.pi[j][i]=C.np++;
 for(int p=0;p<npart;p++){vector<int>b;for(int c=0;c<k;c++){int m=0;for(int i=0;i<k;i++)if(lab[p*k+i]==c)m|=1<<i;if(__builtin_popcount(m)>1)b.push_back(m);}C.blocks.push_back(b);}
 C.spl.assign(1<<k,{});for(int S=1;S<(1<<k);S++){if(__builtin_popcount(S)<2)continue;int lo=S&-S;for(int A=(S-1)&S;A;A=(A-1)&S)if(A&lo)C.spl[S].push_back({A,S^A});}}
static inline void forest(const D*lg,D*t){int k=C.k,N=1<<k;static thread_local D g[8][8],T[256],cut[256];for(int i=0;i<k;i++)for(int j=i+1;j<k;j++)g[i][j]=g[j][i]=exp(lg[C.pi[i][j]]);
 // e(A)=weight inside A
 static thread_local D in[256];in[0]=0;for(int S=1;S<N;S++){int v=__builtin_ctz(S);D x=in[S&(S-1)];for(int R=S&(S-1);R;R&=R-1)x+=g[v][__builtin_ctz(R)];in[S]=x;}
 for(int S=1;S<N;S++){int c=__builtin_popcount(S);if(c==1){T[S]=1;continue;}D x=0;for(auto&q:C.spl[S])x+=T[q.first]*T[q.second]*(in[S]-in[q.first]-in[q.second]);T[S]=x/(c-1);}
 D mx=0;for(int p=0;p<C.npart;p++){D x=1;for(int b:C.blocks[p])x*=T[b];t[p]=x;mx=max(mx,x);}for(int p=0;p<C.npart;p++)t[p]/=mx;}
void tgc(const D*lg,D*t){forest(lg,t);}
// minimise charge subject to cuts>=0; returns best value, pen; elite in/out (ne x np)
void search(int nc,const D*cuts,const D*tW,const D*ch,D*elite,int ne,int fresh,int rounds,int per,uint64_t seed,D lo,D hi,D*out){
 mt19937_64 r(seed);normal_distribution<D> N(0,1);uniform_real_distribution<D> U(0,1);int n=C.np,P=C.npart;vector<D> t(P);
 auto f=[&](const D*lg,D&pen){pen=9;for(int a=0;a<n;a++)if(!(lg[a]>-14&&lg[a]<7))return 1e6;forest(lg,t.data());D w=0,c=0;for(int i=0;i<P;i++){w+=t[i]*tW[i];c+=t[i]*ch[i];}pen=0;for(int j=0;j<nc;j++){D x=0;const D*q=cuts+j*P;for(int i=0;i<P;i++)x+=q[i]*t[i];if(x<0)pen-=x/w;}return c/w+40*pen;};
 typedef pair<D,vector<D>> E;vector<E> el;vector<D> x(n);D pen;
 for(int i=0;i<ne;i++){for(int a=0;a<n;a++)x[a]=elite[i*n+a];if(x[0]>50)continue;el.push_back({f(x.data(),pen),x});}
 for(int i=0;i<fresh;i++){D c=lo+(hi-lo)*U(r),s=(hi-lo)*U(r)*.5;for(auto&y:x)y=c+s*N(r);el.push_back({f(x.data(),pen),x});}
 auto trim=[&]{sort(el.begin(),el.end(),[](const E&a,const E&b){return a.first<b.first;});if((int)el.size()>ne)el.resize(ne);};trim();
 // independent (1+1)-type local searches with adaptive step + difference moves
 vector<D> sg(el.size(),.5);
 for(int rd=0;rd<rounds;rd++)for(size_t i=0;i<el.size();i++){int ok=0;for(int s=0;s<per;s++){x=el[i].second;D u=U(r);if(u<.3){int a=r()%n;x[a]+=N(r)*sg[i]*2;}else if(u<.75){for(auto&y:x)y+=N(r)*sg[i];}else{size_t a=r()%el.size(),b=r()%el.size();D c=U(r);for(int q=0;q<n;q++)x[q]+=c*(el[a].second[q]-el[b].second[q])+N(r)*sg[i]*.1;}
   D v=f(x.data(),pen);if(std::isfinite(v)&&v<el[i].first){el[i]={v,x};ok++;}}sg[i]*=ok*5>per?1.5:.75;if(sg[i]<1e-7)sg[i]=1e-3;}
 trim();for(int i=0;i<ne;i++)for(int a=0;a<n;a++)elite[i*n+a]=i<(int)el.size()?el[i].second[a]:99;
 D v=f(el[0].second.data(),pen);out[0]=v-40*pen;out[1]=-pen;}
}
