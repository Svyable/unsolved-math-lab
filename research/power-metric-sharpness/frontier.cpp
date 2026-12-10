#include <algorithm>
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
unsigned pop(unsigned x){return __builtin_popcount(x);}
unsigned bit(unsigned x){return x&-x;}
unsigned ix(unsigned x){return __builtin_ctz(x);}
vector<unsigned> graph(string s){
 unsigned n=s[0]-63; assert(n>=2&&n<=19);
 vector<unsigned>a(n); unsigned p=0;
 for(unsigned j=1;j<n;j++)for(unsigned i=0;i<j;i++,p++)
 if(((s[1+p/6]-63)>>(5-p%6))&1){a[i]|=1u<<j;a[j]|=1u<<i;}
 return a;
}
unsigned neigh(const vector<unsigned>&a,unsigned q){
 unsigned r=0;for(;q;q^=bit(q))r|=a[ix(q)];return r;
}
bool path(const vector<unsigned>&a){
 unsigned F=(1u<<a.size())-1;
 vector<unsigned> h(F+1);
 for(unsigned S=1;S<=F;S++){
  if(S==bit(S)){h[S]=S;continue;}
  for(unsigned Q=S;Q;Q^=bit(Q))
   if(a[ix(Q)]&h[S^bit(Q)])h[S]|=bit(Q);
 }
 return h[F];
}
bool hasInduced(const vector<unsigned>&a,unsigned last,unsigned visited,unsigned seen,unsigned goal){
 if(goal==0)return true;
 for(unsigned Q=a[last]&~(visited|seen);Q;Q^=bit(Q))
   if(hasInduced(a,ix(Q),visited|bit(Q),seen|a[last],goal-1))return true;
 return false;
}
bool reachableHamilton(const vector<unsigned>& a){
 const unsigned n=a.size(),F=(1u<<n)-1;
 vector<unsigned> failed(F+1);
 auto dfs=[&](auto&& self,unsigned S,unsigned v)->bool{
  if(S==F)return true;
  if(failed[S]&(1u<<v))return false;
  for(unsigned Q=a[v]&~S;Q;Q^=bit(Q))
    if(self(self,S|bit(Q),ix(Q)))return true;
  failed[S]|=1u<<v;
  return false;
 };
 for(unsigned i=0;i<n;i++)if(dfs(dfs,1u<<i,i))return true;
 return false;
}
bool test199(const vector<unsigned>&a,bool& counted){
 const unsigned n=a.size(),F=(1u<<n)-1;
 if(reachableHamilton(a))return false;
 counted=true;
 unsigned k=n-1,t=0;
 for(unsigned S=1;S<=F;S++){
  unsigned r=bit(S),q=r;
  while(q){q=neigh(a,q)&S&~r;r|=q;}
  if(r!=S){k=min(k,n-pop(S));continue;}
  unsigned e=0;
  for(unsigned Q=S;Q;Q^=bit(Q))e+=pop(a[ix(Q)]&S);
  if(e==2*(pop(S)-1))t=max(t,pop(S));
  if(t>k+2)return false; // t can only increase, k can only decrease.
 }
 return t<=k+2;
}
// Return minimum G-distance between distinct max-degree vertices of G^2.
unsigned squareSeparation(const vector<unsigned>&a){
 unsigned n=a.size(),maxd=0,T=0;
 for(unsigned v=0;v<n;v++){
  unsigned x=(a[v]|neigh(a,a[v]))&~(1u<<v);
  unsigned d=pop(x);
  if(d>maxd){maxd=d;T=0;}
  if(d==maxd)T|=1u<<v;
 }
 if(pop(T)<2)return 0;
 unsigned best=n;
 for(unsigned S=T;S;S^=bit(S)){
  unsigned q=bit(S),r=q;
  for(unsigned d=1;d<best;d++){
   q=neigh(a,q)&~r;r|=q;
   if(q&T){best=d;break;}
  }
  if(best==1)return best;
 }
 return best;
}
int main(int argc,char**argv){
 assert(argc==2);string mode=argv[1],s;
 array<unsigned long long,20> seen{},tested{},hits{},near{};
 while(cin>>s){auto a=graph(s);unsigned n=a.size(),F=(1u<<n)-1;
  seen[n]++;
  if(mode=="square-slack"){
   const unsigned d=squareSeparation(a);
   if(d<3||d%2==0)continue;
   tested[n]++;
   bool longer=false;
   for(unsigned i=0;i<n&&!longer;i++)longer=hasInduced(a,i,1u<<i,0,d+1);
   if(!longer && hits[n]++<10)cout<<"equality "<<s<<" d="<<d<<" path-order="<<d+1<<endl;
   continue;
  }
  if(mode=="199"){
   bool counted=false;
   if(test199(a,counted)&&hits[n]++<10)cout<<"witness "<<s<<endl;
   tested[n]+=counted;
   continue;
  }
  unsigned degrees[19]={},radius=n,maxEven=0,localSum=0;
  for(unsigned i=0;i<n;i++)degrees[i]=pop(a[i]);
  nth_element(degrees,degrees+1,degrees+n);
  unsigned maxAllowed=1+degrees[1];
  bool skip=false;
  for(unsigned i=0;i<n;i++){
   unsigned q=1u<<i,beat=q,d=0,even=1;
   if(mode=="133"){
    for(unsigned j=0;j<i;j++)assert(pop(a[i]&a[j])<=1);
    unsigned t=0;for(unsigned Q=a[i];Q;Q^=bit(Q))t+=pop(a[ix(Q)]&a[i]);
    localSum+=pop(a[i])-t/2;
   }
   while(beat!=F){q=neigh(a,q)&~beat;assert(q);beat|=q;++d;if(d%2==0)even+=pop(q);}
   maxEven=max(maxEven,even);radius=min(radius,d);
   if(mode=="189"&&maxEven>maxAllowed){skip=true;break;}
  }
  if(skip)continue;
  tested[n]++;
  bool hit=false;
  if(mode=="189") hit=!path(a);
  else{
   assert(mode=="133"); // Feed only C4-free graphs: neighborhoods are matchings + isolates.
   const unsigned need=radius+(localSum+n-1)/n;
   bool yes=false;
   for(unsigned i=0;i<n&&!yes;i++)yes=hasInduced(a,i,1u<<i,0,need-1);
   if(!yes){
    hit=true;
    if(localSum%n){yes=false;for(unsigned i=0;i<n&&!yes;i++)yes=hasInduced(a,i,1u<<i,0,need-2);if(yes)near[n]++;}
   }
  }
  if(hit&&hits[n]++<10)cout<<"witness "<<s<<" n="<<n<<" rad="<<radius<<" localSum="<<localSum<<" maxEven="<<maxEven<<" secondDegree="<<degrees[1]<<endl;
 }
 for(int n=2;n<20;n++)if(seen[n])cout<<mode<<" n="<<n<<" inputs="<<seen[n]<<" evaluated="<<tested[n]<<" hits="<<hits[n]<<" unflooredOnly="<<near[n]<<'\n';
}
