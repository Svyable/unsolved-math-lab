#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <cassert>
using namespace std;
int pop(int i){return __builtin_popcount((unsigned)i);}
int low(int i){return i&-i;}
int idx(int i){return __builtin_ctz((unsigned)i);}
struct Graph{
 int n,F; vector<int>a;
 explicit Graph(string s):n(s.at(0)-63),F((1<<n)-1),a(n){
  assert(2<=n&&n<=16);
  int o=0;
  for(int j=1;j<n;j++) for(int i=0;i<j;i++,o++)
   if(((s.at(1+o/6)-63)>>(5-o%6))&1){a[i]|=1<<j;a[j]|=1<<i;}
 }
 int neighbors(int s){int t=0;while(s){t|=a[idx(s)];s^=low(s);}return t;}
 int reach(int q,int s){int r=q;while(q){q=neighbors(q)&s&~r;r|=q;}return r;}
 bool isbip(int s){
  int remaining=s;
  while(remaining){int q=low(remaining),c0=0,c1=0;bool odd=false;remaining^=q;
   while(q){auto &c=odd?c1:c0;c|=q;int ns=neighbors(q)&s;if(ns&c)return false;
    q=ns&remaining;remaining&=~q;odd=!odd;
   }
  }return true;
 }
};
int main(){
 string s;array<long long,17> counts{};array<long long,10> hits{};
 while(cin>>s){if(s[0]=='>')continue; Graph g(s); auto &a=g.a;int n=g.n,F=g.F; ++counts[n];
  assert(g.reach(1,F)==F);
  int rad=n,ev=0,degree[16],local=0,ecc[16]={},dist[16][16]={},deg2[16]={};bool c4=false;
  for(int i=0;i<n;i++){
   degree[i]=pop(a[i]); for(int j=0;j<i;j++)if(pop(a[i]&a[j])>=2)c4=true;
   int p=1<<i,q=p,d=0,e=1;
   while(p!=F){q=g.neighbors(q)&~p;p|=q;++d;if(d%2==0)e+=pop(q); for(int Q=q;Q;Q^=low(Q))dist[i][idx(Q)]=d;if(d<=2)deg2[i]+=pop(q);}
   ecc[i]=d;
   rad=min(rad,d);ev=max(ev,e);
  }
  sort(degree,degree+n);
  vector<int> h(F+1),cover(F+1);int tree=0,path=0,fore=0,bip=0,k=n-1,alpha=1,alphaCount=n;
  for(int S=1;S<=F;S++){
   if((S&(S-1))==0){h[S]=S;tree=max(tree,1);path=max(path,1);bip=max(bip,1);fore=max(fore,1);continue;}
   int count=pop(S), e=0,dmax=0;
   for(int Q=S;Q;Q^=low(Q)){int v=idx(Q),d=pop(a[v]&S);e+=d;dmax=max(dmax,d);
    if(a[v]&h[S^(1<<v)])h[S]|=1<<v;
   }
   e/=2;if(!e){if(count>alpha){alpha=count;alphaCount=0;}if(count==alpha)alphaCount++;}
   const int first=g.reach(low(S),S);
   if(first==S&&e==count-1){tree=max(tree,count);if(dmax<=2)path=max(path,count);}
   if(first!=S)k=min(k,n-count);
   if(count>fore){int c=1,R=S^first;while(R){R^=g.reach(low(R),R);c++;}
    if(e==count-c)fore=count;
   }
   if(count>bip&&g.isbip(S))bip=count;
  }
  int p=1;
  if(!h[F]){
   for(int S=1;S<=F;S++){
    if(h[S]){cover[S]=1;continue;}
    int v=low(S),best=pop(S),rest=S^v;
    for(int T=rest;;T=(T-1)&rest){if(h[T|v])best=min(best,1+cover[rest^T]);if(!T||best==2)break;}
    cover[S]=best;
   }
   p=cover[F];
  }
  if(!c4) for(int i=0;i<n;i++){
   int t=0;for(int Q=a[i];Q;Q^=low(Q))t+=pop(a[idx(Q)]&a[i]);
   local+=pop(a[i])-t/2; // C4-free neighborhoods are matchings plus isolates.
  }
  int gth=n+1,cenEcc=0,ringDelta=0,minMaxDist=n+1;
  const int d2max=*max_element(deg2,deg2+n);
  for(int i=0;i<n;i++){
   int dcent=n;
   for(int j=0;j<n;j++){
    if(ecc[j]==rad){dcent=min(dcent,dist[i][j]);if(dist[i][j]==rad)ringDelta=max(ringDelta,pop(a[i]));}
    if(i!=j&&deg2[i]==d2max&&deg2[j]==d2max)minMaxDist=min(minMaxDist,dist[i][j]);
   }
   cenEcc=max(cenEcc,dcent);
   for(int Q=a[i]&~((1<<(i+1))-1);Q;Q^=low(Q)){
    int j=idx(Q); a[i]^=1<<j;a[j]^=1<<i;
    int r=1<<i,q=r,d=0;
    while(q&&!(r&(1<<j))){q=g.neighbors(q)&~r;r|=q;++d;}
    if(r&(1<<j))gth=min(gth,d+1);
    a[i]^=1<<j;a[j]^=1<<i;
   }
  }
  int fac=2+(alphaCount==1);
  bool fail[]={2*fore<p+bip+1,tree*degree[0]<2*rad,
   c4?path<rad+1:n*(path-rad)<local, c4?path<rad+1:path<rad+local/n,
   !h[F]&&ev<=1+degree[1],!h[F]&&tree-2<=k, gth<=n&&path*ringDelta<gth+1,
   minMaxDist<=n&&path<fac*minMaxDist,
   minMaxDist<=n&&path<fac*((minMaxDist+1)/2),gth<=n&&tree<gth-1+cenEcc};
  int ids[]={40,84,133,1330,189,199,136,138,1382,144};
  for(int i=0;i<10;i++)if(fail[i]&&hits[i]++<5)
    cout<<"HIT "<<ids[i]<<' '<<s<<" n="<<n<<" rad="<<rad<<" local="<<local
        <<" c4="<<c4<<" path="<<path<<" tree="<<tree<<" k="<<k<<" ham="<<bool(h[F])
        <<" ev="<<ev<<" d2="<<degree[1]<<" minDeg="<<degree[0]
        <<" girth="<<gth<<" centerEcc="<<cenEcc<<" md="<<minMaxDist<<" uniqueAlpha="<<(alphaCount==1)<<" cover="<<p<<" fore="<<fore<<" bip="<<bip<<endl;
 }
 for(int i=2;i<=16;i++)if(counts[i])cout<<"order "<<i<<' '<<counts[i]<<'\n';
 int ids[]={40,84,133,1330,189,199,136,138,1382,144};for(int i=0;i<10;i++)cout<<"total "<<ids[i]<<' '<<hits[i]<<'\n';
}
