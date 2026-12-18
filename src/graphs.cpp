// Check lower bounds for graphs with deletable matchings.
// Stream graph6 without a header. An empty/truncated stream cannot pass.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <iostream>
#include <string>

#include "certificate.hpp"
using namespace std;
certificate::Proof pr;
unsigned chosen;
using B = unsigned;
B bit(int i) { return 1u << i; }
B lowbit(B x) { return x & -x; }
using Graph = array<B, 12>;
bool cover(const Graph &a, B left, int k) {
  // Find an uncovered edge. Every cover contains one of its two ends.
  for (B x = left; x; x -= lowbit(x)) {
    int i = countr_zero(x);
    B z = a[i] & left;
    if (!z)
      continue;
    if (k == 0)
      return false;
    return cover(a, left ^ bit(i), k - 1) || cover(a, left ^ lowbit(z), k - 1);
  }
  chosen = left;
  return true;
}
bool reduce(Graph &a, B free, B used, int h, int n, int target = 1) {
  if (h >= target) {
    Graph r{};
    for (int i = 0; i < n; ++i)
      r[i] = used & bit(i) ? a[i] : a[i] & used;
    if (cover(r, bit(n) - 1, h)) {
      pr.j = h;
      pr.secondCover = (bit(n) - 1) ^ chosen;
      return true;
    }
  }
  while (free) {
    int i = countr_zero(free);
    free -= bit(i);
    for (B z = a[i] & free; z; z -= lowbit(z)) {
      int j = countr_zero(z);
      a[i] ^= bit(j);
      a[j] ^= bit(i);
      pr.second[h] = certificate::edge(i, j);
      bool ok =
          reduce(a, free ^ bit(j), used | bit(i) | bit(j), h + 1, n, target);
      a[i] ^= bit(j);
      a[j] ^= bit(i);
      if (ok)
        return true;
    }
  }
  return false;
}
// At each leaf, 'open' consists of all unmatched points (including skipped
// ones). The same witness at a higher threshold works at all lower ones.
int threshold;
bool challenge(Graph &a, B free, B open, int h, int n) {
  if (!free) {
    for (B z = open; z; z -= lowbit(z))
      if (a[countr_zero(z)] & open)
        return false;
    if (h < threshold - 1 || !cover(a, bit(n) - 1, h + 2))
      return false;
    pr.h = h;
    pr.firstCover = (bit(n) - 1) ^ chosen;
    return reduce(a, bit(n) - 1, 0, 0, n, threshold);
  }
  int i = countr_zero(free);
  free -= bit(i);
  for (B z = a[i] & free; z; z -= lowbit(z)) {
    int j = countr_zero(z);
    a[i] ^= bit(j);
    a[j] ^= bit(i);
    pr.first[h] = certificate::edge(i, j);
    bool ok = challenge(a, free ^ bit(j), open ^ bit(i) ^ bit(j), h + 1, n);
    a[i] ^= bit(j);
    a[j] ^= bit(i);
    if (ok)
      return true;
  }
  return challenge(a, free, open, h, n);
}
// Read graph6 from geng. For profiles with k=1, use delta>=3.
// Only reject graphs in the domain of the extra edge or degree bound.
int main(int argc, char **argv) {
  assert(argc==4);
  const int n=stoi(argv[1]), k=stoi(argv[2]), end=stoi(argv[3]);
  const int delta=k==1?3:2;
  const B mask=bit(n)-1;
  assert((k==1 && 7<=n && n<=11) || (k==2 && (n==8 || n==9)));
  threshold=k;
  ios::sync_with_stdio(false);
  cin.tie(nullptr);
  long long total=0, verified=0;
  string line;
  while(cin>>line) {
    assert(int(line.size())==1+(n*(n-1)/2+5)/6 && line[0]-63==n);
    Graph g{};
    int m=0, md=n;
    for(int y=1;y<n;y++)for(int x=0;x<y;x++){
      int j=y*(y-1)/2+x;
      int l=line[1+j/6]-63;
      assert(0<=l && l<64);
      if(l&(32>>(j%6))){
        g[x]|=bit(y);
        g[y]|=bit(x);
        ++m;
      }
    }
    for(int i=0;i<n;i++)md=min(md,popcount(g[i]));
    assert(md>=delta && m<=end);
    ++total;
    // At 9 and 10 only graphs with a degree-three vertex must be
    // excluded in the narrow range above the basic lower bound.
    if(k==1 && md>=4 && ((n==9 && m>=19) || (n==10 && m>=20)))continue;
    bool ok=challenge(g,mask,mask,0,n);
    if(!ok){
      pr.h=0;
      pr.firstCover=0;
      ok=reduce(g,mask,0,0,n);
    }
    assert(ok && certificate::verify(line,pr,n,delta,end,k));
    if(!verified){
      auto bad=pr;
      bad.second[0]=0;
      assert(!certificate::verify(line,bad,n,delta,end,k));
      bad=pr;
      bad.j=0;
      assert(!certificate::verify(line,bad,n,delta,end,k));
      bad=pr;
      bad.secondCover=mask;
      assert(!certificate::verify(line,bad,n,delta,end,k));
    }
    ++verified;
  }
  assert(cin.eof() && !cin.bad() && verified);
  cout<<n<<" "<<k<<" "<<total<<" "<<verified<<endl;
}
