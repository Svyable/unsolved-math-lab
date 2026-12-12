#include <algorithm>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
using namespace std;
int main() {
  constexpr int period = 27720; // lcm(1,2,...,12).
  long long total = 0;
  for (int N=9; N<=12; ++N) {
    int best=1000, best_x=-1, best_mask=0;
    long long tests=0;
    for (int x=0; x<period; ++x) {
      uint64_t neighbors[13] = {};
      for (int a=1; a<=N; ++a) {
        for (int d=1; d<3*N; ++d) {
          if ((x+d)%a==0) neighbors[a] |= (uint64_t(1)<<d);
        }
      }
      for (int mask=0; mask<(1<<N); ++mask) {
        if (__builtin_popcount(unsigned(mask))!=9) continue;
        uint64_t joined=0;
        for (int a=1; a<=N; ++a) {
          if (mask&(1<<(a-1))) joined |= neighbors[a];
        }
        int count=__builtin_popcountll(joined);
        if (count<best) {best=count;best_x=x;best_mask=mask;}
        if (count<9) {
          cerr<<"COUNTEREXAMPLE N="<<N<<" x="<<x<<" mask="<<mask
              <<" size="<<count<<"\n";
          return 2;
        }
        ++tests;
      }
    }
    cout<<"PASS N="<<N<<" all integer-start residue classes mod 27720, "
        <<tests<<" nine-denominator subsets, min distinct actual neighbors="
        <<best<<" at x="<<best_x<<", denominators=";
    for(int a=1;a<=N;++a) if(best_mask&(1<<(a-1))) cout<<a<<",";
    cout<<"\n";
    total+=tests;
  }
  cout<<"PASS total "<<total
      <<" exact nine-subset / integer-start CRT residue checks\n";
  return 0;
}
