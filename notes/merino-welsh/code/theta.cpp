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
// minimise Bethe (large-girth lift) value of log A C / tau^2 over small base graphs with gadget edges
using namespace std; typedef double D;
struct G{D aR,a0,bR,b0,ti,to;string s;int m;};
G par(const G&g,const G&h){D b=(2*g.bR+g.b0)*(2*h.bR+h.b0),r=g.bR*h.bR;return{g.aR*h.aR+g.aR*h.a0+g.a0*h.aR,g.a0*h.a0,r,b-2*r,g.ti*h.to+g.to*h.ti,g.to*h.to,"P("+g.s+","+h.s+")",g.m+h.m};}
G ser(const G&g,const G&h){D a=(2*g.aR+g.a0)*(2*h.aR+h.a0),r=g.aR*h.aR;return{r,a-2*r,g.bR*h.bR+g.bR*h.b0+g.b0*h.bR,g.b0*h.b0,g.ti*h.ti,g.ti*h.to+g.to*h.ti,"S("+g.s+","+h.s+")",g.m+h.m};}
vector<G> P;
typedef array<D,4> M; // index o*2+i
struct B{int n;vector<array<int,3>> e;}; // u,v,g
static void addm(M&c,const M&z,D wR,D w0){M r={0,0,0,0};for(int s=0;s<4;s++)if(c[s])for(int t=0;t<4;t++)if(z[t]){D x=c[s]*z[t];if(t&2)r[s|2]+=x*wR;if(t&1)r[s|1]+=x*wR;r[s|t]+=x*w0;}c=r;}
// A <= weighted forests: weight aR for an edge in the forest, aR+a0 for an edge outside (deletion-contraction).
// Message p: share of forests in which the branch root is joined to infinity (at most one path to infinity per tree).
D evalA(const B&b,int it){int m=b.e.size();vector<vector<pair<int,int>>> inc(b.n);
 for(int k=0;k<m;k++){inc[b.e[k][0]].push_back({k,1});inc[b.e[k][1]].push_back({k,0});}
 vector<array<D,2>> Z(m),N(m);for(auto&z:Z)z={0.9,0.9};
 auto comb=[&](int v,int skip,int ss){D c0=1,r=0;for(auto&y:inc[v])if(!(y.first==skip&&y.second==ss)){auto&q=P[b.e[y.first][2]];D be=q.aR,al=q.aR+q.a0,p=Z[y.first][y.second],b0=al+be*(1-p);c0*=b0;r+=be*p/b0;}return array<D,2>{c0,r};};
 for(int t=0;t<it;t++){D dd=0;for(int v=0;v<b.n;v++)for(auto&x:inc[v]){D r=comb(v,x.first,x.second)[1];N[x.first][1-x.second]=r/(1+r);}
  for(int k=0;k<m;k++)for(int s=0;s<2;s++)dd=max(dd,fabs(Z[k][s]-N[k][s]));Z=N;if(dd<1e-13)break;}
 D l=0;for(int v=0;v<b.n;v++){auto c=comb(v,-1,0);l+=log(c[0]*(1+c[1]));}
 for(int k=0;k<m;k++){auto&q=P[b.e[k][2]];l-=log(2*q.aR+q.a0-q.aR*Z[k][0]*Z[k][1]);}
 return l;}
D eval(const B&b,int it,D*parts=0){int m=b.e.size();vector<vector<pair<int,int>>> inc(b.n);
 for(int k=0;k<m;k++){inc[b.e[k][0]].push_back({k,1});inc[b.e[k][1]].push_back({k,0});}
 // msg[k][s]: branch at endpoint b.e[k][s], excluding edge k. through (k,s') incidence at v => far end index s'
 vector<array<M,2>> Z(m),N(m);vector<array<D,2>> g(m),ng(m);for(auto&z:Z)z[0]=z[1]=M{0,0,0,1};for(auto&x:g)x={1,1};
 for(int t=0;t<it;t++){for(int v=0;v<b.n;v++)for(auto&x:inc[v]){M c={1,0,0,0};D s=0;for(auto&y:inc[v])if(y!=x){auto&q=P[b.e[y.first][2]];addm(c,Z[y.first][y.second],q.bR,q.b0);D w=q.ti/q.to,h=g[y.first][y.second];s+=w*h/(w+h);}
   D S=c[0]+c[1]+c[2]+c[3];for(auto&q:c)q/=S;N[x.first][1-x.second]=c;ng[x.first][1-x.second]=s;}
  D dd=0;for(int k=0;k<m;k++)for(int s=0;s<2;s++)dd=max(dd,fabs(g[k][s]-ng[k][s])+fabs(Z[k][s][3]-N[k][s][3]));Z=N;g=ng;if(dd<1e-12)break;}
 D lc=0,lt=0,la=0;
 for(int v=0;v<b.n;v++){M c={1,0,0,0};D s=0;for(auto&y:inc[v]){auto&q=P[b.e[y.first][2]];addm(c,Z[y.first][y.second],q.bR,q.b0);D w=q.ti/q.to,h=g[y.first][y.second];s+=w*h/(w+h);}if(!(c[3]>0)||!(s>0))return 1e9;lc+=log(c[3]);lt+=log(s);}
 for(int k=0;k<m;k++){auto&q=P[b.e[k][2]];D e=0;for(int s=0;s<4;s++)for(int t=0;t<4;t++){D x=Z[k][0][s]*Z[k][1][t];if((s|t)==3)e+=q.b0*x;if((t&2)&&(s&1))e+=q.bR*x;if((s&2)&&(t&1))e+=q.bR*x;}
  lc-=log(e);D w=q.ti/q.to;lt+=log(q.to)-log(1-w*w/((w+g[k][0])*(w+g[k][1])));la+=log(2*q.aR+q.a0);}
 la=min(la,evalA(b,it));
 if(parts){parts[0]=la;parts[1]=lc;parts[2]=lt;}
 return la+lc-2*lt;}
static int MODE=0;
int main(int c,char**v){int seed=atoi(v[1]);MODE=atoi(v[3]);D T=atof(v[2]);mt19937 r(seed);
 vector<vector<G>> by(8);by[1]={{1,0,1,0,1,1,"e",1}};set<vector<D>> seen;int mx=6;
 for(int n=2;n<=mx;n++)for(int i=1;i<=n/2;i++)for(auto&g:by[i])for(auto&h:by[n-i])for(int o=0;o<2;o++){G x=o?ser(g,h):par(g,h);if(seen.insert({x.aR,x.a0,x.bR,x.b0,x.ti,x.to}).second)by[n].push_back(x);}
 for(auto&q:by)for(auto&g:q)P.push_back(g);
 auto f=[&](const B&b){int m=0;for(auto&e:b.e)m+=P[e[2]].m;vector<int>d(b.n);for(auto&e:b.e){d[e[0]]++;d[e[1]]++;}for(int x:d)if(x<3)return 1e9;D p[3];eval(b,200,p);if(p[1]>1e8||!(p[2]==p[2]))return 1e9;D x=p[0]-p[2],y=p[1]-p[2];if(MODE==0){if(!(x<-1e-9))return 1e9; return y/(y-x);} else {if(!(y<-1e-9))return 1e9; return x/(x-y);} };
 auto t0=chrono::steady_clock::now();auto el=[&]{return chrono::duration<D>(chrono::steady_clock::now()-t0).count();};
 D best=1e9;B bb;
 if(seed==0){B b{1,{}};int k=1;b={2,{{0,1,1},{0,1,1},{0,1,1}}};D p[3];printf("check cubic doubled %.6f\n",eval(b,500,p)/2);}
 while(el()<T){B b;b.n=1+r()%6;int d=3;for(int k=0;k<(b.n*d+1)/2;k++)b.e.push_back({(int)(r()%b.n),(int)(r()%b.n),(int)(r()%8)});D cur=f(b);D te=0.02;
  for(int s=0;s<6000;s++,te*=0.999){B q=b;int k=r()%q.e.size();switch(r()%6){case 0:case 1:q.e[k][2]=r()%P.size();break;case 2:q.e[k][r()%2]=r()%q.n;break;case 3:{int j=r()%q.e.size();swap(q.e[k][1],q.e[j][1]);break;}case 4:q.e.push_back({(int)(r()%q.n),(int)(r()%q.n),(int)(r()%P.size())});if(q.e.size()>14)continue;break;case 5:if(q.e.size()<2)continue;q.e.erase(q.e.begin()+k);}
   D x=f(q);if(x>1e8&&cur<1e8)continue;if(x<=cur||exp((cur-x)/te)*4294967296.0>r()){b=q;cur=x;}if(x<best-1e-9){best=x;bb=q;}}}
 D p[3];eval(bb,2000,p);printf("seed %d best per edge %.6f  n=%d A %.5f C %.5f t %.5f:",seed,best,bb.n,p[0],p[1],p[2]);for(auto&e:bb.e)printf(" %d-%d:%s",e[0],e[1],P[e[2]].s.c_str());puts("");}
