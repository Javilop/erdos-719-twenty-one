// Triple families with packing number ten. The canonical convention is that of nine.cpp.
// A failed search is reported and gives a nonzero exit status.
// First generate connected packings up to renaming the points and the rows.
#ifdef NDEBUG
#error Assertions are needed
#endif
#include <sstream>
#include <chrono>
#include <algorithm>
#include <array>
#include <atomic>
#include <bit>
#include <cassert>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <map>
#include <numeric>
#include <string>
#include <thread>
#include <tuple>
#include <utility>
#include <vector>
using namespace std;
using B = uint32_t;
constexpr int MAX_NODES = 10, MAX_POINTS = 21;
using Packing = array<B, MAX_NODES>;

int wt(B a) { return popcount(a); }
B one(B x) { return x & (-x); }
B low(int i) { return (B(1) << i) - 1; }
B ground(const Packing &p) {
    B v = 0;
    for (B a : p)
        v |= a;
    return v;
}
struct Cells {
    int n;
    B g[MAX_POINTS];
};
struct Canonical {
    // At depth d points are in ordered classes according to the first d rows.
    // Split each class into points in the next row first, then those outside.
    int m;
    const Packing &p;
    Packing best, code;
    B group[MAX_NODES];
    explicit Canonical(const Packing &q, int rows) : m(rows), p(q) {
        B all = ground(p);
        assert(wt(all) <= MAX_POINTS);
        best.fill(~B(0));
        code.fill(0);
        // Initial invariant groups save time on asymmetric packings.
        int desc[MAX_NODES] = {};
        for (int i = 0; i < m; i++) {
            int d = 0;
            for (int j = 0; j < m; j++)
                d += 1 << (4 * wt(p[i] & p[j]));
            desc[i] = d;
        }
        array<int, MAX_NODES> key{};
        copy(desc, desc + m, key.begin());
        sort(key.begin(), key.begin() + m);
        for (int i = 0; i < m; i++) {
            group[i] = 0;
            for (int j = 0; j < m; j++)
                if (desc[j] == key[i])
                    group[i] |= 1u << j;
        }
        Cells c{};
        c.n = 1;
        c.g[0] = all;
        rec(0, low(m), c);
    }
    void rec(int d, B avail, const Cells &c) {
        if (!avail) {
            if (code < best)
                best = code;
            return;
        }
        B smallest = ~B(0), ties = 0;
        for (B x = avail & group[d]; x; x -= one(x)) {
            B a = p[countr_zero(x)];
            int at = 0;
            B score = 0;
            for (int j = 0; j < c.n; j++) {
                score |= low(wt(c.g[j] & a)) << at;
                at += wt(c.g[j]);
            }
            if (score < smallest) {
                smallest = score;
                ties = 0;
            }
            if (score == smallest)
                ties |= one(x);
        }
        assert(ties);
        code[d] = smallest;
        if (!lexicographical_compare(best.begin(), best.begin() + d + 1, code.begin(),
                                     code.begin() + d + 1)) {
            for (B x = ties; x; x -= one(x)) {
                B a = p[countr_zero(x)];
                Cells next{};
                next.n = 0;
                for (int j = 0; j < c.n; j++) {
                    B u = c.g[j] & a, v = c.g[j] & ~a;
                    if (u)
                        next.g[next.n++] = u;
                    if (v)
                        next.g[next.n++] = v;
                }
                rec(d + 1, avail ^ one(x), next);
            }
        }
        code[d] = 0;
    }
};
template <class T> void compact(vector<T> &v) {
    sort(v.begin(), v.end());
    v.erase(unique(v.begin(), v.end()), v.end());
}
bool connected(const Packing &p, int m) {
    B seen = 1, queue = 1;
    while (queue) {
        int i = countr_zero(queue);
        queue -= one(queue);
        for (B b = low(m) ^ seen; b; b -= one(b)) {
            int j = countr_zero(b);
            if (wt(p[i] & p[j]) == 1) {
                seen |= one(b);
                queue |= one(b);
            }
        }
    }
    return seen == low(m);
}
template <class F> void expansions(Packing p, int m, F put) {
    int n = wt(ground(p));
    assert(ground(p) == low(n));
    for (B x = 7; x < (1u << (n + 2));) {
        B b = one(x), a = x + b, h = x;
        x = a | (((x ^ a) >> 2) / b);
        if (h >> (n + 1) && !(h & (B(1) << n)))
            continue;
        int touch = 0;
        for (int j = 0; j < m - 1; j++) {
            int d = wt(p[j] & h);
            if (d > 1) {
                touch = -1;
                break;
            }
            if (d == 1)
                touch++;
        }
        if (touch <= 0)
            continue;
        p[m - 1] = h;
        put(p);
    }
}

Packing drop(const Packing& p,int j,int m) {
    auto x=p;
    x[j]=x[m-1]; x[m-1]=0;
    return x;
}
int main(int argc,char**argv){
    assert(argc==2||argc==3);
    int nt=stoi(argv[1]);
    assert(nt>=1&&nt<=16);
    int top=argc==3?stoi(argv[2]):MAX_NODES;
    assert(2<=top&&top<=MAX_NODES);
    vector<Packing> prev(1);prev[0][0]=7;
    for(int m=2;m<=top;m++){
        auto start=chrono::steady_clock::now();
        string file="level"+to_string(m)+".txt";
        ofstream out(file+".tmp");out.exceptions(ios_base::badbit|ios_base::failbit);
        vector<Packing> all;
        unsigned long long size=0;
        array<int,MAX_POINTS+1> hist{};
        for(int batch=0;batch<int(prev.size());batch+=2048){
            int end=min(batch+2048,int(prev.size()));
            vector<vector<Packing>> data(end-batch);
            vector<thread> team;
            atomic<int> cursor{batch};
            for(int t=0;t<nt;t++)team.emplace_back([&]{
                for(;;){
                    int q=cursor++;
                    if(q>=end)break;
                    const auto& parent=prev[q];
                    auto& children=data[q-batch];
                    int val[MAX_NODES]{};
                    int least=m;
                    // If the new row has more than one neighbour it stays
                    // attached when any non-cut parent row is removed.
                    for(int i=0;i<m-1;i++){
                        if(m==2||!connected(drop(parent,i,m-1),m-2))continue;
                        for(int j=0;j<m-1;j++) if(i!=j && (parent[i]&parent[j]))val[i]++;
                        least=min(least,val[i]);
                    }
                    expansions(parent,m,[&](const Packing& z){
                        int d=0;
                        for(int i=0;i<m-1;i++)d+=bool(z[i]&z[m-1]);
                        if(d>least+1)return;
                        if(d>1)for(int i=0;i<m-1;i++)
                            if(val[i]&&d>val[i]+int(bool(z[m-1]&z[i])))return;
                        Packing p=Canonical(z,m).best;
                        for(int i=0;i<m;i++){
                            Packing r=drop(p,i,m);
                            if(!connected(r,m-1))continue;
                            int w=0;
                            for(int j=0;j<m;j++) w+=i!=j && (p[i]&p[j]);
                            if(d==w&&Canonical(r,m-1).best==parent)
                               children.push_back(p);
                            return;
                        }
                        assert(false);
                    });
                    compact(children);
                }
            });
            for(auto&th:team)th.join();
            for(auto&ch:data)for(const auto& z:ch){
                size++;
                int n=wt(ground(z));hist[n]++;
                assert(ground(z)==low(n)&&connected(z,m));
                for(int i=0;i<m;i++){
                    assert(wt(z[i])==3);
                    for(int j=0;j<i;j++)assert(wt(z[i]&z[j])<=1);
                    out<<z[i]<<(i==m-1?'\n':' ');
                }
                if(m<top)all.push_back(z);
            }
            if(m==10&&!(batch%16384))cerr<<"expanded "<<end<<" parents, "<<size<<" classes"<<endl;
        }
        out.close();
        assert(rename((file+".tmp").c_str(),file.c_str())==0);
        if(m==9)assert(size==188007);
        cout<<m<<" rows: "<<size<<" in "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<" seconds"<<endl;
        if(m>=9)for(int u=0;u<=MAX_POINTS;u++)if(hist[u])cout<<u<<" points: "<<hist[u]<<endl;
        prev=std::move(all);
    }
}
