// A labelled mass identity independently checks completeness at each size.
// This code examines the proposed rows, not their construction histories.
// It uses a different canonical form and exact integer orbit counts.
#include <sstream>
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cstdint>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;

void verify(bool ok, int line) {
    if (!ok) {
        cerr << "replay rejected at line " << line << endl;
        exit(1);
    }
}
#define need(x) verify(bool(x), __LINE__)
using U = unsigned;
using Blocks = vector<U>;
using Key = array<uint16_t, 21>;
U at(int i) { return 1U << i; }
int card(U s) { return popcount(s); }
template <class F> void visit(U s, F f) {
    for (; s; s = s & (s - 1))
        f(countr_zero(s));
}

U support(const Blocks &a) {
    U u = 0;
    for (auto t : a)
        u |= t;
    return u;
}
bool connected(const Blocks &b) {
    U u = b[0], last;
    do {
        last = u;
        for (U f : b)
            if (f & u)
                u |= f;
    } while (u != last);
    return u == support(b);
}

struct Canon {
    const Blocks &b;
    int p;
    array<int, 10> rank{}, order{}, end{};
    Key best{};
    uint64_t mult=0;
    Canon(const Blocks &a) : b(a), p(int(a.size())) {
        need(p > 0 && p <= 10 && card(support(a)) <= 21);
        // Order rows by the multiset of degrees of their three points.
        for (int i = 0; i < p; i++) {
            need(card(a[i]) == 3);
            order[i] = i;
            visit(a[i], [&](int v) {
                int d = 0;
                for (auto f : b)
                    d += bool(f & at(v));
                rank[i] += int(at(2 * d));
            });
        }
        sort(order.begin(), order.begin() + p, [&](int x, int y) { return rank[x] < rank[y]; });
        for (int i = 0, j; i < p; i = j) {
            j = i + 1;
            while (j < p && rank[order[i]] == rank[order[j]])
                j++;
            end[i] = j;
            sort(order.begin() + i, order.begin() + j);
        }
        best.fill(65535);
        perm(0);
    }
    void perm(int d) {
        if (d == p) {
            Key w{};
            array<uint16_t, 21> columns{};
            for (int i = 0; i < p; i++)
                visit(b[order[i]], [&](int v) {
                    need(v < int(columns.size()));
                    columns[v] |= at(i);
                });
            int used = 0;
            for (auto t : columns)
                if (t)
                    w[used++] = t;
            sort(w.begin(), w.end());
            if(w<best) { best=w; mult=1; }
            else if(w==best) ++mult;
            return;
        }
        do {
            perm(end[d]);
        } while (next_permutation(order.begin() + d, order.begin() + end[d]));
    }
};

using Wide=__uint128_t;
Wide fact(int n) {Wide x=1; for(int i=1;i<=n;i++)x*=i;return x;}
string show(Wide x){string s;do{s+=char(48+x%10);x/=10;}while(x);reverse(s.begin(),s.end());return s;}
Wide orbit(const Canon& a,int n) {
    // First count row permutations preserving the multiset of columns.
    // Equal nonzero columns can in addition be permuted independently.
    Wide g=a.mult;need(g>0);
    for(int i=21-n,j;i<21;i=j) {
        need(a.best[i]>0);
        j=i+1;
        while(j<21 && a.best[j]==a.best[i])++j;
        g*=fact(j-i);
    }
    need(fact(n)%g==0);
    return fact(n)/g;
}
int main(int argc,char**argv){
    need(argc==2);
    int nt=stoi(argv[1]);need(nt>=1&&nt<=24);
    array<Wide,22> previous{};
    for(int r=1;r<=10;r++){
        // r=1 is the one triple. Subsequent files each contain one row of
        // r decimal masks per packing.
        ifstream input;
        if(r>1) { input.open("level"+to_string(r)+".txt");need(input.good()); }
        using Sum=array<Wide,22>;
        vector<Sum> contrib(nt),check(nt);
        vector<Key> keys;
        if(r==10)keys.reserve(2950247);
        int counts[22]{};
        for(;;){
            vector<Blocks> batch;
            if(r==1){
                if(!keys.empty())break;
                batch.push_back({7});
            } else {
                string line;
                while(batch.size()<16384&&getline(input,line)){
                    istringstream row(line);
                    Blocks b(r);for(auto& x:b)need(row>>x);
                    row>>ws;need(row.eof());
                    batch.push_back(b);
                }
            }
            if(batch.empty())break;
            size_t start=keys.size();
            keys.resize(start+batch.size());
            vector<thread> team;
            atomic<int> cursor{0};
            for(int t=0;t<nt;t++)team.emplace_back([&,t]{
                for(;;){
                    int j=cursor++;
                    if(j>=int(batch.size()))break;
                    const auto& b=batch[j];
                    U a=support(b);int n=card(a);
                    need(3<=n&&n<=2*r+1&&a==at(n)-1);
                    for(int i=0;i<r;i++){
                        need(card(b[i])==3);
                        for(int l=0;l<i;l++)need(card(b[i]&b[l])<=1);
                    }
                    need(connected(b));
                    Canon canon(b);
                    keys[start+j]=canon.best;
                    Wide f=orbit(canon,n);
                    if(r>1){
                        int val=0;
                        for(int i=0;i<r;i++){
                            Blocks c=b;c.erase(c.begin()+i);
                            val+=connected(c);
                        }
                        need(val>=2);
                        check[t][n]+=f*val;
                    }
                    if(r<10){
                        // There are C(n,2)-3r unused pairs. Among old triples
                        // an extension may contain none of the occupied pairs.
                        // A new leaf uses exactly one old point.
                        U absent[21]{};
                        for(int i=0;i<n;i++)absent[i]=at(i)-1;
                        for(U x:b)visit(x,[&](int i){absent[i]&=~x;});
                        int ext=0;
                        for(int i=0;i<n;i++)visit(absent[i],[&](int k){
                            ext+=card(absent[i]&absent[k]);
                        });
                        contrib[t][n]+=f*ext;
                        contrib[t][n+1]+=f*(n+1)*(n*(n-1)/2-3*r);
                        contrib[t][n+2]+=f*((n+2)*(n+1)/2)*n;
                    }
                }
            });
            for(auto&th:team)th.join();
            for(auto&b:batch)counts[card(support(b))]++;
        }
        if(r>1)need(input.eof());
        sort(keys.begin(),keys.end());
        need(adjacent_find(keys.begin(),keys.end())==keys.end());
        Sum now{},next{};
        for(int i=0;i<nt;i++)for(int n=0;n<22;n++){
            now[n]+=check[i][n];
            next[n]+=contrib[i][n];
        }
        need(now==previous);
        cout<<r<<" rows: "<<keys.size()<<" distinct classes"<<endl;
        for(int n=0;n<22;n++)if(counts[n])cout<<r<<" "<<n<<" "<<counts[n]<<" "<<show(now[n])<<"\n";
        previous=next;
    }
    cout<<"All labelled masses agree."<<endl;
}
