// Necessary conditions on any witness, using exchanges and link graphs.
// This header is shared by the search and CNF generation, one translation unit each.
#pragma once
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
constexpr int N = MAX_POINTS;
B b(int x) { return 1u << x; }
int id(B x) { return countr_zero(x); }
template <class F> void each(B x, F f) {
    for (; x; x -= one(x))
        f(id(x));
}
using Neigh = array<B, N>;
struct State {
    Packing P;
    Neigh edge{};
    explicit State(const Packing &p) : P(p) {
        for (B f : P)
            each(f, [&](int i) { edge[i] |= f ^ b(i); });
    }
};
constexpr int WS = 9; // at most 10*(1+3*(21-3)) candidates
using U = uint64_t;
struct Bits {
    U s[WS]{};
    void set(int i) { s[i >> 6] |= 1ULL << (i & 63); }
    void clr(int i) { s[i >> 6] &= ~(1ULL << (i & 63)); }
    bool has(int i) const { return (s[i >> 6] >> (i & 63)) & 1; }
    Bits without(const Bits &x) const {
        Bits y;
        for (int i = 0; i < WS; i++)
            y.s[i] = s[i] & ~x.s[i];
        return y;
    }
    int count(const Bits &x) const {
        int r = 0;
        for (int i = 0; i < WS; i++)
            r += popcount(s[i] & x.s[i]);
        return r;
    }
    template <class F> void iter(F f) const {
        for (int i = 0; i < WS; i++)
            for (U x = s[i]; x; x &= x - 1)
                f(64 * i + countr_zero(x));
    }
};
// U contains all possible neighbours. W consists of compulsory ones.
// Return the union of supports satisfying the link tests in the paper.
// Count components of order one or two of the surviving graph
// by adding each possible component to exactly the deletion sets that isolate it.
static bool small_components(const B *G, B Y, int q) {
    // Keep one zero-initialized table per worker, with its 2^21 entries on the heap.
    static thread_local vector<unsigned> stamp(1u << MAX_POINTS, 0u);
    static thread_local unsigned mark = 0;
    if ((mark += 32) == 0) {
        fill(stamp.begin(), stamp.end(), 0u);
        mark = 32;
    }
    const int half = q / 2;
    auto hit = [&](B C, B D) {
        D &= Y & ~C;
        int ds = wt(D);
        if (ds > half)
            return false;
        auto add = [&](B x, int d) {
            unsigned &t = stamp[x];
            if (t < mark)
                t = mark;
            return ++t - mark >= unsigned(d);
        };
        if (ds >= 2 && add(D, ds))
            return true;
        if (ds == half)
            return false;
        B all = Y & ~(C | D);
        for (B sub = all; sub; sub = (sub - 1) & all) {
            int d = ds + wt(sub);
            if (d <= half && d >= 2 && add(D | sub, d))
                return true;
        }
        return false;
    };
    for (B z = Y; z; z -= one(z)) {
        B r = one(z), adj = G[id(z)] & Y;
        if (hit(r, adj))
            return true;
        if (wt(adj) > half + 1)
            continue;
        for (B a = adj & (r - 1); a; a -= one(a))
            if (hit(r | one(a), adj | G[id(a)]))
                return true;
    }
    return false;
}
static B valid_neighbours(const B *G, B U, B W) {
    int n = wt(U);
    if (n < 5 || (W & ~U))
        return 0;
    int e = 0;
    for (B j = U; j; j -= one(j))
        e += wt(G[id(j)]);
    if (e < 20)
        return 0;
    B free = U & ~W, ok = 0;
    for (B v = free;; v = (v - 1) & free) {
        B Y = v | W;
        int q = wt(Y);
        if (q >= 5 && (Y & ~ok)) {
            int l = q <= 6 ? 4 : 3;
            int t = q <= 12 ? 4*q : 3*q;
            bool good = e >= t;
            int ynum = 0;
            if (good) {
                for (B z = Y; z; z -= one(z)) {
                    int r = wt(G[id(z)] & Y);
                    if (r < l) {
                        good = false;
                        break;
                    }
                    ynum += r;
                }
                good = good && ynum >= t;
            }
            if (good && q >= 7 && q <= 10 && small_components(G, Y, q))
                good = false;
            if (good) {
                ok |= Y;
                if (ok == U)
                    return U;
            }
        }
        if (v == 0)
            break;
    }
    return ok;
}
// Compare with a fixed canonical target. Visit only prefixes tied with
// the target. For a packing, the incidence priority is just the row degree.
struct Better {
    const Packing& p;
    const Packing& goal;
    B groups[MAX_NODES]{};
    bool lower=false;
    Better(const Packing& v,const Packing& t):p(v),goal(t) {
        for(int i=0;i<MAX_NODES;i++){
            int d=0;
            for(int j=0;j<MAX_NODES;j++) d+=int(i!=j && (v[i]&v[j]));
            groups[d]|=1u<<i;
        }
        Cells c{};
        c.n=1;
        c.g[0]=ground(v);
        lower=rec(0,0,low(MAX_NODES),c);
    }
    bool rec(int d,int atDegree,B avail,const Cells& c)const {
        if(!avail)return false;
        while(!(groups[atDegree]&avail))++atDegree;
        B allowed=groups[atDegree]&avail;
        B smallest = ~B(0), ties = 0;
        for (B x = allowed; x; x -= one(x)) {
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
        if(smallest!=goal[d])return smallest<goal[d];
        for (B x=ties;x;x-=one(x)){
            B a=p[countr_zero(x)];
            Cells next{};
            for(int j=0;j<c.n;j++){
                B u=c.g[j]&a,v=c.g[j]&~a;
                if(u)next.g[next.n++]=u;
                if(v)next.g[next.n++]=v;
            }
            if(rec(d+1,atDegree,avail^one(x),next))return true;
        }
        return false;
    }
};
static int intersections(const Packing&p){
    int ans=0;
    for(int i=0;i<MAX_NODES;i++)for(int j=0;j<i;j++)ans+=int(bool(p[i]&p[j]));
    return ans;
}
static bool connected_fast(const Packing& p,B all) {
    B cover=p[0];
    for(;;){
        B before=cover;
        for(int i=1;i<MAX_NODES;i++)if(cover&p[i])cover|=p[i];
        if(cover==all)return true;
        if(cover==before)return false;
    }
}
struct Conf {
    const int energy;
    const State &g;
    static constexpr int m = MAX_NODES;
    const int n, depth;
    const uint64_t limit;
    vector<B> t, a;
    Bits on, core;
    vector<Bits> neg;
    uint64_t visits = 0;
    // Store contacts as a mask on the ten rows. One-row exchanges
    // are handled while making the list. A loss of one point
    // saves at least one intersection when that point is recovered.
    Conf(const State &st, int num, int lim) : energy(intersections(st.P)), g(st), n(wt(ground(st.P))), depth(num), limit(lim) {
        for (int i = 2; i < n; i++)
            for (int j = 1; j < i; j++)
                for (int k = 0; k < j; k++) {
                    B f = b(i) | b(j) | b(k), touch = 0;
                    bool row = false;
                    for (int q = 0; q < m; q++) {
                        if (g.P[q] == f)
                            row = true;
                        if (wt(g.P[q] & f) >= 2)
                            touch |= b(q);
                    }
                    if (!touch)
                        continue;
                    if (!row && has_single_bit(touch)) {
                        Packing p = g.P;
                        p[id(touch)] = f;
                        if (lower(p))
                            continue;
                    }
                    int z = int(t.size());
                    assert(z < 64 * WS);
                    if (row)
                        core.set(z);
                    on.set(z);
                    t.push_back(f);
                    a.push_back(touch);
                }
        assert(core.count(core) == m);
        neg.resize(t.size());
    }
    bool lower(const Packing &p) const {
        B all=ground(p);
        if(!connected_fast(p,all))return true;
        int cost=intersections(p);
        if(int diff=n-wt(all);diff>0) return cost<energy+diff;
        if(cost!=energy) return cost<energy;
        return Better(p,g.P).lower;
    }
    void conflicts() {
        for (int i = 0; i < int(t.size()); i++)
            if (!core.has(i) && wt(a[i]) <= 2)
                for (int j = 0; j < i; j++)
                    if (!core.has(j) && wt(a[j]) <= 2) {
                        B c = a[i] | a[j];
                        if (wt(c) > 2 || wt(t[i] & t[j]) >= 2)
                            continue;
                        bool ban = wt(c) == 1;
                        if (!ban) {
                            int r = id(c), s = id(c ^ b(r));
                            Packing p = g.P;
                            p[r] = t[i];
                            p[s] = t[j];
                            ban = lower(p);
                        }
                        if (ban) {
                            neg[i].set(j);
                            neg[j].set(i);
                        }
                    }
    }
    struct L {
        B l[N][N]{};
        int score[N]{};
        void add(B f) {
            int i = id(f);
            f -= one(f);
            int j = id(f), k = id(f ^ b(j));
            l[i][j] |= b(k);
            l[i][k] |= b(j);
            l[j][i] |= b(k);
            l[j][k] |= b(i);
            l[k][j] |= b(i);
            l[k][i] |= b(j);
            score[i]++;
            score[j]++;
            score[k]++;
        }
        void rem(int i, int j, int k) {
            assert((l[i][j] & b(k)) && (l[i][k] & b(j)) && (l[j][k] & b(i)));
            l[i][j] ^= b(k);
            l[i][k] ^= b(j);
            l[j][i] ^= b(k);
            l[j][k] ^= b(i);
            l[k][j] ^= b(i);
            l[k][i] ^= b(j);
            score[i]--;
            score[j]--;
            score[k]--;
        }
    };

    // Cache a link query only after full equality of its key.
    struct Record {
        B graph[N]{}, req = 0, support = 0, ans = 0;
    };
    vector<Record> cache;
    B check_link(const B *G, B V, B W) {
        if (visits < 65)
            return valid_neighbours(G, V, W);
        if (cache.empty())
            cache.resize(4096);
        B pos = W ^ 83127u;
        for (int i = 0; i < n; ++i)
            pos = (pos * 524287u) ^ G[i];
        Record &z = cache[(pos ^ (pos >> 12)) & 4095];
        if (z.support == V && z.req == W && equal(G, G + n, z.graph))
            return z.ans;
        copy(G, G + n, z.graph);
        z.req = W;
        z.support = V;
        z.ans = valid_neighbours(G, V, W);
        return z.ans;
    }
    // 'have' is an upper bound, 'yes' a lower bound. Only delete a triple
    // when a necessary local test fails. The cheap tests may forget some
    // forced pairs but must never add one. At the end take the shadow cut.
    bool viable(Bits &have, Bits yes, bool strong, bool final) {
        L v;
        have.iter([&](int i) { v.add(t[i]); });
        Neigh want = g.edge;
        if (strong)
            yes.iter([&](int i) {
                B f = t[i];
                each(f, [&](int u) { want[u] |= f ^ b(u); });
            });
        Neigh supp{};
        bool changed = true;
        while (changed) {
            changed = false;
            for (int i = 0; i < n; i++) {
                if (v.score[i] < 10)
                    return false;
                for (int j = 0; j < i; j++) {
                    B h = v.l[i][j];
                    if (!h)
                        continue;
                    if (wt(h) < 3) {
                        if (want[i] & b(j))
                            return false;
                        each(h,[&](int k){v.rem(i,j,k);});
                        changed = true;
                        continue;
                    }
                    for (B xy = h & low(j); xy; xy -= one(xy)) {
                        int k = id(xy);
                        B c = v.l[i][j] ^ b(k), d = v.l[i][k] ^ b(j), e = v.l[j][k] ^ b(i);
                        if (!c || !d || !e || wt(c | d) < 2 || wt(d | e) < 2 || wt(c | e) < 2) {
                            v.rem(i, j, k);
                            changed = true;
                        }
                    }
                }
            }
            for (int i = 0; i < n; i++) {
                if (v.score[i] < 10)
                    return false;
                B u = 0;
                for (int j = 0; j < n; j++)
                    if (v.l[i][j])
                        u |= b(j);
                if (wt(u) < 5 || (want[i] & ~u))
                    return false;
                if (wt(u) <= 6 || v.score[i] < 14) {
                    B r = u;
                    for (B j = u; j; j -= one(j))
                        if (wt(v.l[i][id(j)]) < 4)
                            r ^= one(j);
                    if (wt(r) < 5 || (want[i] & ~r))
                        return false;
                    if (wt(r) < wt(u)) {
                        each(u ^ r, [&](int j) { each(v.l[i][j], [&](int k) { v.rem(i, j, k); }); });
                        changed = true;
                    }
                }
                if (strong && !changed) {
                    B uniongood = check_link(v.l[i], u, want[i]);
                    if (!uniongood)
                        return false;
                    if (uniongood != u) {
                        each(u ^ uniongood, [&](int j) { each(v.l[i][j], [&](int k) { v.rem(i, j, k); }); });
                        changed = true;
                    }
                }
                supp[i] = u;
            }
        }
        int q = 0;
        for (int i = 0; i < n; i++)
            q += wt(supp[i]);
        if ((q / 2) * ((n - 1) / 2) < (2 * m + 1) * (n - (n % 2 == 0)))
            return false;
        if(q<2*requiredPairs())return false;
        bool ok = true;
        have.iter([&](int h) {
            B f = t[h];
            int i = id(f);
            f -= one(f);
            int j = id(f);
            int k = id(f ^ b(j));
            if (!(v.l[i][j] & b(k))) {
                if (yes.has(h))
                    ok = false;
                have.clr(h);
            }
        });
        if (!ok || !strong)
            return ok;

        if (final && n <= 12) {
            for (B S = 0; S < b(n - 1); S++) {
                int cnt = 0;
                for (int i = 0; i < n; i++)
                    cnt += wt(supp[i] & low(i) & ((S & b(i)) ? S : ~S));
                if (cnt <= 2 * m)
                    return false;
            }
        }
        return true;
    }

    vector<Bits> cuts;
    vector<Bits> mem;
    vector<array<int, 3>> choices;
    vector<int> porder;

    // Incidence of potential pairs against the list of triples.
    vector<B> edge_mask;
    void prepare() {
        int p[N*N]{};
        int last=0;
        auto key = [&](int a, int d) {
            int z = a * N + d;
            if (p[z])return p[z]-1;
            int j=last++;
            p[z]=j+1;
            edge_mask.push_back(b(a) | b(d));
            mem.emplace_back();
            return j;
        };
        for (unsigned h = 0; h < t.size(); h++) {
            B f = t[h];
            int i = id(f);
            f -= one(f);
            int j = id(f), k = id(f ^ b(j));
            array<int, 3> c{key(i, j), key(i, k), key(j, k)};
            choices.push_back(c);
            for (auto q : c)
                mem[q].set(h);
        }
        for (int i = 0; i < int(mem.size()); i++)
            porder.push_back(i);
        sort(porder.begin(), porder.end(), [&](int i, int j) {
            int x = mem[i].count(on), y = mem[j].count(on);
            return x == y ? i < j : x > y;
        });
    }
    B gen = 3624357;
    B get() {
        gen ^= gen << 13;
        gen ^= gen >> 17;
        gen ^= gen << 5;
        return gen;
    }
    // Greedy covers have deterministic tie breaks for reproducibility.
    // Verify success against actual triples, including each reusable cut.
    bool quick_cover(Bits h, int budget) {
        h=h.without(core);

        int score[N * N];
        int chosen[2 * MAX_NODES];
        if (mem.empty())
            prepare();
        for (int attempt = 0; attempt < budget; attempt++) {
            Bits todo = h;
            int res = todo.count(todo);
            int count = 0;
            for (int p : porder)
                score[p] = mem[p].count(todo);
            while (res > 0 && count < 2 * m) {
                int best = 0, i = -1;
                unsigned choicesLeft = 0;
                for (int p : porder) {
                    int c = score[p];
                    if (c < best)
                        continue;
                    if (c > best) {
                        best = c;
                        choicesLeft = 1;
                        i = p;
                    } else if (attempt && c == best && get() % (++choicesLeft) == 0)
                        i = p;
                }
                if (best * (2 * m - count) < res)
                    break;
                assert(best > 0);
                chosen[count++] = i;
                res -= best;
                for (int s = 0; s < WS; s++) {
                    for (U z = todo.s[s] & mem[i].s[s]; z; z &= z - 1) {
                        int r = 64 * s + countr_zero(z);
                        for (int p : choices[r])
                            score[p]--;
                    }
                    todo.s[s] &= ~mem[i].s[s];
                }
            }
            if (!res) {
                Bits missing = on.without(core);
                for (int a = 0; a < count; a++)
                    missing = missing.without(mem[chosen[a]]);
                assert(!missing.count(h));
                assert(count <= 2 * m);
                on.without(core).iter([&](int w) {
                    if (missing.has(w))
                        return;
                    for (int s = 0; s < count; s++) {
                        B e = edge_mask[chosen[s]];
                        if (wt(e) == 2 && (e & t[w]) == e)
                            return;
                    }
                    assert(false);
                });
                if (cuts.size() < 20000)
                    cuts.push_back(missing);
                return true;
            }
        }
        return false;
    }
    bool st_cut(const Bits &h) {
        int stop = max(0, (int)cuts.size() - 75);
        for (int i = (int)cuts.size() - 1; i >= stop; i--)
            if (!h.count(cuts[i])) {
                return true;
            }
        return false;
    }

    // Each forbidden triple of alternatives produces a pair conflict
    // once an alternative is taken. Likewise four produce three.
    vector<vector<pair<int, int>>> third;

    void triples() {
        third.resize(t.size());
        vector<vector<int>> bi(t.size());
        for (int i = 0; i < int(t.size()); i++)
            if (on.has(i) && !core.has(i))
                for (int j = 0; j < i; j++)
                    if (on.has(j) && !core.has(j) && !neg[i].has(j) && wt(t[i] & t[j]) <= 1 &&
                        wt(a[i] | a[j]) <= 3)
                        bi[i].push_back(j);
        for (unsigned i = 0; i < t.size(); i++)
            for (int j : bi[i])
                for (int k : bi[j]) {
                    if (neg[i].has(k) || wt(t[i] & t[k]) >= 2)
                        continue;
                    B gmask = a[i] | a[j] | a[k];
                    int w = wt(gmask);
                    if (w > 3)
                        continue;
                    bool bad = w < 3;
                    if (!bad) {
                        Packing q = g.P;
                        q[id(gmask)] = t[i];
                        gmask -= one(gmask);
                        q[id(gmask)] = t[j];
                        gmask -= one(gmask);
                        q[id(gmask)] = t[k];
                        bad = lower(q);
                    }
                    if (bad) {
                        third[i].emplace_back(j, k);
                        third[j].emplace_back(i, k);
                        third[k].emplace_back(i, j);
                    }
                }
    }
    vector<pair<int, int>> changes;
    void push_at(int x, Bits take) {
        for (auto [i, j] : third[x])
            if (take.has(i) && take.has(j) && !neg[i].has(j)) {
                changes.emplace_back(i, j);
                neg[i].set(j);
                neg[j].set(i);
            }
    }
    void rollback(size_t len) {
        while (changes.size() > len) {
            auto [i, j] = changes.back();
            changes.pop_back();
            neg[i].clr(j);
            neg[j].clr(i);
        }
    }

    vector<vector<array<int, 3>>> forks;
    void fourth() {
        forks.resize(t.size());
        vector<vector<int>> bi(t.size());
        for (int i = 0; i < int(t.size()); i++)
            if (on.has(i) && !core.has(i))
                for (int j = 0; j < i; j++)
                    if (on.has(j) && !core.has(j) && !neg[i].has(j) && wt(t[i] & t[j]) <= 1 &&
                        wt(a[i] | a[j]) <= 4)
                        bi[i].push_back(j);
        vector<Bits> blocked(t.size() * t.size());
        for (unsigned i = 0; i < t.size(); i++)
            for (auto [j, k] : third[i]) {
                auto &x = blocked[i * t.size() + j], &y = blocked[i * t.size() + k];
                x.set(k);
                y.set(j);
            }
        for (unsigned i = 0; i < t.size(); i++)
            for (int j : bi[i])
                for (int k : bi[j]) {
                    if (neg[i].has(k) || wt(t[i] & t[k]) >= 2 || blocked[i * t.size() + j].has(k))
                        continue;
                    B u = a[i] | a[j] | a[k];
                    if (wt(u) > 4)
                        continue;
                    for (int l : bi[k]) {
                        if (neg[j].has(l) || neg[i].has(l) || wt(t[i] & t[l]) >= 2 || wt(t[j] & t[l]) >= 2)
                            continue;
                        B f = u | a[l];
                        int d = wt(f);
                        if (d > 4)
                            continue;
                        if (blocked[j * t.size() + k].has(l) || blocked[i * t.size() + k].has(l) ||
                            blocked[i * t.size() + j].has(l))
                            continue;
                        bool ban = d < 4;
                        if (!ban) {
                            Packing q = g.P;
                            q[id(f)] = t[i];
                            f -= one(f);
                            q[id(f)] = t[j];
                            f -= one(f);
                            q[id(f)] = t[k];
                            f -= one(f);
                            q[id(f)] = t[l];
                            ban = lower(q);
                        }
                        if (ban) {
                            forks[i].push_back({j, k, l});
                            forks[j].push_back({(int)i, k, l});
                            forks[k].push_back({(int)i, j, l});
                            forks[l].push_back({(int)i, j, k});
                        }
                    }
                }
    }
    vector<int> undo3;
    void pushmore(int x, const Bits &h) {
        if (forks.empty())
            return;
        for (auto [i, j, k] : forks[x])
            if (h.has(i) && h.has(j) && h.has(k)) {
                third[i].emplace_back(j, k);
                third[j].emplace_back(i, k);
                third[k].emplace_back(i, j);
                undo3.push_back(i);
                undo3.push_back(j);
                undo3.push_back(k);
            }
    }
    void popmore(size_t len) {
        while (undo3.size() > len) {
            int i = undo3.back();
            third[i].pop_back();
            undo3.pop_back();
        }
    }

    // A true return indicates an unresolved node, even for a budget stop.
    // On a split first keep x and shorten conflicts. Restore both stacks,
    // then run the branch omitting x as a continuation of this loop.
    // A required pair with only three possible completions needs all three.
    int propagate(const Bits &have, const Bits &yes) {
        int need = -1;
        for (int p : porder) {
            if (!mem[p].count(yes) || mem[p].count(have) != 3)
                continue;
            for (int k = 0; k < WS; k++) {
                U z = mem[p].s[k] & have.s[k] & ~yes.s[k];
                if (z) {
                    need = 64 * k + countr_zero(z);
                    return need;
                }
            }
        }
        return need;
    }

    int requiredPairs() const {
        return n<=12 ? 51 : 48;
    }
    static int edgesNeed(int q){
        assert(q>=5);
        return q<=12 ? 2*q : (3*q+1)/2;
    }

    // Partition a list into conflict cliques. At most one triple in
    // each part can be present. The order of the partition is immaterial.
    int upper(Bits a) const {
        int val=0;
        for(int i=0;i<WS;i++){
            while(a.s[i]){
                int x=64*i+countr_zero(a.s[i]);
                a.clr(x); ++val;
                Bits ext=neg[x];
                for(int j=i;j<WS;j++){
                    while(U w=a.s[j]&ext.s[j]){
                        int y=64*j+countr_zero(w);
                        a.clr(y);
                        for (int k=j;k<WS;k++) ext.s[k]&=neg[y].s[k];
                    }
                }
            }
        }
        return val;
    }
    bool bounds(const Bits &h, const Bits &y) const {
        Bits links[N]{};
        B possible[N]{}, required[N]{};
        h.iter([&](int i){
            each(t[i],[&](int x){
                links[x].set(i);
                possible[x]|=t[i]^b(x);
                if(y.has(i)) required[x]|=t[i]^b(x);
            });
        });
        int d=0,l=0;
        int slack=-2*requiredPairs();
        for(int u=0;u<n;u++)slack+=wt(possible[u]);
        if(slack<0)return false;
        for(int u=0;u<n;u++){
            int cap=upper(links[u]);
            int lo=max({5,wt(required[u]),wt(possible[u])-slack/2});
            int hi=wt(possible[u]);
            int mx=0,mn=100000;
            for(int q=lo;q<=hi;q++){
                int f=edgesNeed(q);
                if(f<=cap){mx=q;mn=min(mn,f);}
            }
            if(!mx)return false;
            d+=mx;l+=mn;
        }
        return d>=2*requiredPairs() && 3*upper(h)>=max(l,(n<=13?4:3)*requiredPairs());
    }

    // Probe a literal and every consequent forced by a required pair.
    // These are temporary deductions inside h. Restore shortened lists
    // before exporting a root-level binary incompatibility.
    bool assumeOne(int x,Bits &h){
        Bits y=core;
        for(;;){
            if(neg[x].count(y)) return false;
            y.set(x);
            h=h.without(neg[x]);
            push_at(x,h);
            pushmore(x,h);
            if(!viable(h,y,true,false) || st_cut(h))return false;
            x=propagate(h,y);
            if(x<0)break;
        }
        return bounds(h,y) && !quick_cover(h,2);
    }
    bool probe(int rounds) {
        for(int pass=0;pass<rounds;pass++){
            if(!viable(on,core,true,false) || !bounds(on,core))return false;
            bool changed=false;
            for(int i=int(t.size())-1; i>=0;--i) if(on.has(i)&&!core.has(i)){
                Bits h=on;
                auto l=changes.size(),s=undo3.size();
                bool ok=assumeOne(i,h);
                rollback(l);
                popmore(s);
                if(!ok){on.clr(i); changed=true;continue;}
                Bits newneg=on.without(h).without(neg[i]);
                newneg.iter([&](int j){
                    assert(i!=j&&!core.has(j));
                    neg[i].set(j);neg[j].set(i);
                    changed=true;
                });
            }
            if(!changed)break;
        }
        return true;
    }

    bool rec(Bits have, Bits yes) {
        ++visits;
        if (limit && visits >= limit)
            return true;
        if (st_cut(have) || !viable(have, yes, true, false) || !bounds(have,yes))
            return false;
        int x = -1, best = 0;
        for (;;) {
            x = propagate(have, yes);
            bool force = x >= 0;
            best = 0;
            if (!force)
                have.iter([&](int h) {
                    int w = have.count(neg[h]);
                    if (w > best) {
                        best = w;
                        x = h;
                    }
                });
            if (x < 0) {
                if (!viable(have, yes, true, false) || quick_cover(have, 6))
                    return false;
                have.iter([&](int h) {
                    int w = 0;
                    if (yes.has(h) || int(third[h].size()) <= best)
                        return;
                    for (auto [i, j] : third[h])
                        if (have.has(i) && have.has(j))
                            w++;
                    if (w > best) {
                        best = w;
                        x = h;
                    }
                });
            }
            if (x < 0) {
                if (!viable(have, yes, true, true) || quick_cover(have, 40))
                    return false;
                return true;
            }
            if (st_cut(have))
                return false;
            if (!force && best < 7 && have.count(have) <= 84 && quick_cover(have, visits < 100 ? 2 : 1))
                return false;
            assert(!yes.has(x));
            Bits take = have.without(neg[x]), y = yes;
            y.set(x);
            if (!neg[x].count(yes)) {
                size_t len = changes.size();
                push_at(x, take);
                size_t s3 = undo3.size();
                pushmore(x, take);
                if (rec(take, y))
                    return true;
                rollback(len);
                popmore(s3);
            }
            if (force)
                return false;
            have.clr(x);
            if (!viable(have, yes, best < 12, false))
                return false;
        }
    }
    bool test() {
        if (!viable(on, core, true, false))
            return false;
        prepare();
        conflicts();
        if (depth >= 3)
            triples();
        else
            third.resize(t.size());
        if (depth == 4)
            fourth();
        if(depth>=3 && !probe(2))return false;
        return rec(on, core);
    }
};
