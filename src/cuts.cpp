// Input: missing pairs of the shadow, not the shadow itself.
#ifdef NDEBUG
#error Assertions required
#endif
#include <algorithm>
#include <bit>
#include <cassert>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using B=unsigned long long;
int main(int argc,char **argv){
    ios::sync_with_stdio(false);cin.tie(nullptr);
    assert(argc==3);
    int m=stoi(argv[1]),d=stoi(argv[2]);
    assert((m==13 && d==23)||(m==11 && d==25));
    // Each partition is represented once by putting the last point on side 0.
    // 66 pairs need two words, so retain the two highest indices separately.
    struct Split {B low, high; int need; unsigned side;};
    vector<Split> cuts;
    for(int h=0;h<=12;h++)for(unsigned x=0;x<(1u<<11);x++){
        int r=popcount(x),l=12-r;
        if(abs(l-r)!=h)continue;
        int need=66-r*l+1-d;
        if(need>m)continue;
        B w=0,z=0;
        for(int i=1,j=0;i<12;i++)for(int k=0;k<i;k++,j++)if(!(((x>>i)^(x>>k))&1)){
            (j>=64?z:w)|=1ULL<<(j%64);
        }
        cuts.push_back({w,z,need,x});
    }
    int total=0;
    string a;
    while(cin>>a){
        total++;
        B w=0,z=0;
        assert(a.size()==12&&a[0]==75);
        for(int j=0;j<66;j++){
            int u=a[1+j/6]-63;assert(0<=u && u<64);
            if(u&(32>>(j%6)))(j>=64?z:w)|=1ULL<<(j%64);
        }
        assert(popcount(w)+popcount(z)==m);
        bool ok=false;
        for(auto c:cuts){
            if(popcount(w&c.low)+popcount(z&c.high)<c.need)continue;
            // Direct check of the actual internal present pairs in this cut.
            int used=0;
            for(int y=1;y<12;y++)for(int x=0;x<y;x++){
                int j=y*(y-1)/2+x;
                bool missing=(a[1+j/6]-63)&(32>>(j%6));
                if(!missing && (((c.side>>x)^(c.side>>y))&1)==0)++used;
            }
            assert(used<d);
            ok=true;
            break;
        }
        assert(ok);
    }
    assert(cin.eof()&&!cin.bad()&&total);
    cout<<12<<" "<<m<<" "<<d<<" "<<total<<endl;
}
