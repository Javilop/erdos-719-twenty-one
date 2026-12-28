// Independent, direct constraints for a ten-row packing. No search state.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <utility>
#include <vector>
#include "theircode.h"
using Row = uint32_t;
using Pack = std::array<Row,10>;
using List = std::vector<int>;
constexpr int Y=1, Z=-1;
int count(Row x){return std::popcount(x);}
Row bit(int x){return Row(1)<<x;}

struct CNF {
    int vars=1;
    std::vector<List> db={{Y}};
    void add(List xs){
        if(std::find(xs.begin(),xs.end(),Y)!=xs.end())return;
        xs.erase(std::remove(xs.begin(),xs.end(),Z),xs.end());
        db.push_back(std::move(xs));
    }
    // Sorted unary count with exact thresholds. Slot zero is true.
    static int ge(const List& a,int j){return j<int(a.size())?a.at(j):Z;}
    List total(List v){
        int n=int(v.size());
        if(!n)return {Y};
        if(n==1)return {Y,v[0]};
        auto p=v.begin()+n/2;
        List a=total(List(v.begin(),p)),b=total(List(p,v.end())),r={Y};
        for(int j=1;j<=n;++j)r.push_back(++vars);
        for(int i=0;i<int(a.size());++i)for(int j=0;j<int(b.size());++j){
            add({-a[i],-b[j],r[i+j]});
            add({ge(a,i+1),ge(b,j+1),-ge(r,i+j+1)});
        }
        return r;
    }
    void write(){
        printf("p cnf %d %zu\n",vars,db.size());
        for(auto& c:db){for(int l:c)printf("%d ",l);puts("0");}
    }
};
Row support(const Pack& a){
    Row s=0;for(auto u:a)s|=u;return s;
}
int energy(const Pack& a){
    int e=0;
    for(int i=0;i<10;++i)for(int j=0;j<i;++j)e+=count(a[i]&a[j]);
    return e;
}
bool connected(const Pack& a){
    Row s=a[0];
    for(Row prev=0;prev!=s;){
        prev=s;
        for(auto u:a)if((s&u)!=0)s|=u;
    }
    return s==support(a);
}
struct Direct:CNF {
    Pack J;
    int n,E,depth;TCode key;
    struct Tip{Row t,touch;int lit;};
    std::vector<Tip> tips;
    int tr[1<<16]={};
    int edge[16][16]={};
    // Add a negative clause exactly when the selected exchanges contradict
    // maximality, connectivity, energy/loss or the common tie order.
    int ids[4]={};
    bool bad(Row hit,int len){
        if(count(hit)!=len)return count(hit)<len;
        Pack m=J;
        for(int j=0;j<len;++j){m[std::countr_zero(hit)]=tips[ids[j]].t;hit&=hit-1;}
        int gap=n-count(support(m)),e=energy(m);
        if(e<E+gap || !connected(m))return true;
        return gap==0 && e==E && tc_lex(their_code(m.data()).r,key.r,10)<0;
    }
    bool skip[560]={},pairconf[560][560]={};
    void exchanges(int start,Row touched,int len,int width){
        for(int i=start;i<int(tips.size());++i){
            Row hit=touched|tips[i].touch;
            if(skip[i] || count(hit)>width)continue;
            bool ok=true;
            for(int j=0;j<len;++j)if(pairconf[ids[j]][i] || count(tips[ids[j]].t&tips[i].t)>=2)ok=false;
            if(!ok)continue;
            ids[len]=i;
            if(len+1<width)exchanges(i+1,hit,len+1,width);
            else if(bad(hit,len+1)){
                if(width==1)skip[i]=true;
                if(width==2)pairconf[ids[0]][i]=true;
                List c;
                for(int j=0;j<=len;++j)c.push_back(-tips[ids[j]].lit);
                add(c);
            }
        }
    }
    Direct(Pack a,int d):J(a),n(count(support(a))),E(energy(a)),depth(d){
        assert(n>=11 && n<=16 && connected(a) && support(a)==bit(n)-1 && depth>=1 && depth<=4);
        for(int i=0;i<10;++i){
            assert(count(a[i])==3);tr[a[i]]=Y;
            for(int j=0;j<i;++j)assert(count(a[i]&a[j])<2);
        }
        key=their_code(a.data());
        for(Row t=0;t<bit(n);++t)if(count(t)==3 && !tr[t]){
            Row h=0;
            for(int i=0;i<10;++i)if(count(t&a[i])>=2)h|=bit(i);
            if(!h)continue;
            tips.push_back({t,h,++vars});tr[t]=vars;
        }
        assert(tips.size()<=560);
        for(int w=1;w<=depth;++w)exchanges(0,0,0,w);
        for(size_t j=0;j<tips.size();++j)if(skip[j])tr[tips[j].t]=0;
        List shadow;
        int four[16][16]={};
        for(int x=0;x<n;++x)for(int y=0;y<x;++y){
            Row xy=bit(x)|bit(y);
            List deg;
            for(int z=0;z<n;++z)if(int v=tr[xy|bit(z)])deg.push_back(v);
            int p=edge[x][y]=edge[y][x]=++vars;
            shadow.push_back(p);
            for(int v:deg)add({-v,p});
            for(int j=0;j<int(deg.size());++j)for(int k=0;k<j;++k){
                List c={-p};
                for(int l=0;l<int(deg.size());++l)if(l!=j && l!=k)c.push_back(deg[l]);
                add(c);
            }
            auto t=total(deg);
            add({-p,ge(t,3)});
            four[x][y]=four[y][x]=ge(t,4);
        }
        add({ge(total(shadow),n<=12?51:48)});
        for(int x=0;x<n;++x){
            List nbr,inc;
            for(int y=0;y<n;++y)if(y!=x){
                nbr.push_back(edge[x][y]);
                for(int z=0;z<y;++z)if(z!=x){
                    int t=tr[bit(x)|bit(y)|bit(z)];
                    if(t)inc.push_back(t);
                }
            }
            List q=total(nbr),m=total(inc);
            add({ge(q,5)});
            int lo[]={0,0,0,0,0,10,15,18,24,19,20,23,24,20,21,23};
            for(int j=5;j<n;++j)add({-ge(q,j),ge(q,j+1),ge(m,lo[j])});
            for(int y=0;y<n;++y)if(y!=x){
                for(int z=0;z<y;++z)if(z!=x){
                    int t=tr[bit(x)|bit(y)|bit(z)];
                    add({ge(q,7),-edge[x][y],-edge[x][z],t?t:Z});
                }
                add({ge(q,7),-edge[x][y],four[x][y]});
                for(int j=7;j<=10 && j<n;++j)
                    add({-ge(q,j),ge(q,j+1),-edge[x][y],four[x][y],ge(m,2*j+3)});
            }
        }
        write();
    }
};
int main(int argc,char**argv){
    assert(argc==2);
    Pack a{};for(auto& x:a)if(scanf("%u",&x)!=1)return 2;
    Direct instance(a,std::atoi(argv[1]));
}
