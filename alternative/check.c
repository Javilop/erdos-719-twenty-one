/* check.c -- independent checker of the elimination witnesses written by elim.c.
   It shares the canonical tie-break routine with elim.c.  For every class it rebuilds the candidate list and the exchange
   constraints directly from their definitions, replays the propagation rules naively at every node of
   the witness tree, and verifies each leaf: 'X' must be a contradiction it derives itself, 'C' must be
   at most 20 pairs covering every possible non-row triple.  Rules: see the note (README.md).
   Usage: check CAT.bin WITNESS. Writes an acceptance bitmap to accepted.bin. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#include "theircode.h"                              /* canonical code = tie-break order (shared with elim.c) */
#define NCLASS 2950247
static int n, R[10][3];
static uint32_t Rm[10];
static int T, ta[600], tb[600], tc[600];
static uint32_t tm[600], touch[600];
static int idx3[21][21][21];                  /* -1 not a candidate, -2 row */
static unsigned char cf[600][600];             /* binary exchange conflicts */
static uint64_t cfb[600][10];                  /* same, as bit rows */
static int nter, (*ter)[3]; static int tercap;  /* ternary exchange constraints */
static int popc(uint32_t x) { int c = 0; while (x) { x &= x - 1; c++; } return c; }

/* ---------- exchanges ---------- */
static int energy_of(uint32_t *P, int *support) {
    int d[32] = {0}, e = 0; uint32_t all = 0;
    for (int i = 0; i < 10; i++) { all |= P[i]; for (uint32_t w = P[i]; w; w &= w - 1) d[__builtin_ctz(w)]++; }
    for (uint32_t w = all; w; w &= w - 1) { int x = __builtin_ctz(w); e += d[x] * (d[x] - 1) / 2; }
    *support = popc(all); return e;
}
static int is_connected(uint32_t *P) {
    unsigned seen = 1; uint32_t cover = P[0];
    for (int grow = 1; grow;) { grow = 0; for (int i = 1; i < 10; i++) if (!(seen >> i & 1) && (P[i] & cover)) { seen |= 1u << i; cover |= P[i]; grow = 1; } }
    return seen == 1023;
}
static int E0, use_code; static TCode tcode0;
/* M' = M with rows rr[0..k-1] replaced by new triples nt[0..k-1]; forbidden for the chosen M? */
static int forbidden(int k, const int *rr, const uint32_t *nt) {
    uint32_t P[10]; memcpy(P, Rm, sizeof P);
    for (int i = 0; i < k; i++) P[rr[i]] = nt[i];
    int s, e = energy_of(P, &s), d = n - s;
    if (d > 0 ? e < E0 + d : e < E0) return 1;     /* energy below E(M) + d while losing d points */
    if (!is_connected(P)) return 1;                 /* every maximum packing is connected */
    if (use_code && d == 0 && e == E0) {            /* equal energy, full support: smaller code */
        TCode t = their_code(P);
        return tc_lex(t.r,tcode0.r,10)<0;
    }
    return 0;
}

/* ---------- propagation ---------- */
static int fmin_edges(int q) {
    if (q == 5) return 10; if (q == 6) return 15; if (q == 7) return 18; if (q == 8) return 24; if (q == 9) return 19;
    if (q == 10) return 20; if (q == 11) return use_code ? 23 : 22; if (q == 12) return 24; return (3 * q + 1) / 2;
}
static void sort3(int *a, int *b, int *c) { int t; if (*a > *b) { t = *a; *a = *b; *b = t; } if (*b > *c) { t = *b; *b = *c; *c = t; } if (*a > *b) { t = *a; *a = *b; *b = t; } }
static int lookup(int a, int b, int c) { sort3(&a, &b, &c); return idx3[a][b][c]; }
static int use_conf, use_ter;
/* greedy partition of a list into cliques of the conflict graph: repeatedly open a clique at the
   smallest remaining element, then add the smallest remaining element adjacent to every member */
static int greedy_cliques(const unsigned char *in) {
    int count = 0;
    if (!use_conf) { for (int i = 0; i < T; i++) count += in[i] != 0; return count; }   /* no conflicts */
    uint64_t left[10] = {0};
    for (int i = 0; i < T; i++) if (in[i]) left[i >> 6] |= 1ULL << (i & 63);
    for (int i = 0; i < T; i++) if (left[i >> 6] >> (i & 63) & 1) {
        left[i >> 6] &= ~(1ULL << (i & 63)); count++;
        uint64_t common[10];
        for (int w = 0; w < 10; w++) common[w] = cfb[i][w] & left[w];
        for (int w = 0; w < 10; w++) while (common[w]) {          /* smallest common element, in order */
            int j = 64 * w + __builtin_ctzll(common[w]);
            left[w] &= ~(1ULL << (j & 63));
            common[w] &= ~(1ULL << (j & 63));
            for (int v = 0; v < 10; v++) common[v] &= cfb[j][v];
        }
    }
    return count;
}
/* returns 0 = contradiction, 1 = consistent fixpoint (alive/req updated) */
static int why, lastleaf; static long whyc[16], ncov, nnodes, npk, bycause[20];
static unsigned char (*RQP)[21];               /* explicitly required pairs of the current node */
static int propagate(unsigned char *al, unsigned char *rq) {
    for (int i = 0; i < T; i++) if (rq[i] && !al[i]) { why = 8; return 0; }
    for (;;) {
        static uint32_t comp[21][21], compn[21][21]; static unsigned char rp[21][21];
        memset(comp, 0, sizeof comp); memset(compn, 0, sizeof compn); memset(rp, 0, sizeof rp);
        for (int r = 0; r < 10; r++) {
            int a = R[r][0], b = R[r][1], c = R[r][2];
            comp[a][b] |= 1u << c; comp[a][c] |= 1u << b; comp[b][c] |= 1u << a;
            rp[a][b] = rp[a][c] = rp[b][c] = 1;
        }
        for (int i = 0; i < T; i++) if (al[i]) {
            int a = ta[i], b = tb[i], c = tc[i];
            comp[a][b] |= 1u << c; comp[a][c] |= 1u << b; comp[b][c] |= 1u << a;
            compn[a][b] |= 1u << c; compn[a][c] |= 1u << b; compn[b][c] |= 1u << a;
            if (rq[i]) rp[a][b] = rp[a][c] = rp[b][c] = 1;
        }
        for (int a = 0; a < n; a++) for (int b = a + 1; b < n; b++) {
            if (RQP && RQP[a][b]) { rp[a][b] = 1; if (popc(comp[a][b]) < 3) { why = 7; return 0; } }   /* a required pair needs three completions */
            comp[b][a] = comp[a][b]; compn[b][a] = compn[a][b]; rp[b][a] = rp[a][b]; }
        unsigned char dl[600] = {0}, fr[600] = {0};
        /* pairs: at least three completions; the last three of a required pair are forced */
        for (int i = 0; i < T; i++) if (al[i]) {
            int v[3] = {ta[i], tb[i], tc[i]};
            for (int s = 0; s < 3; s++) {
                int x = v[s], y = v[(s + 1) % 3], c = popc(comp[x][y]);
                if (c < 3 && !dl[i]) dl[i] = 1;
                if (c == 3 && rp[x][y]) fr[i] = 1;
            }
        }
        for (int r = 0; r < 10; r++) for (int s = 0; s < 3; s++) if (popc(comp[R[r][s]][R[r][(s + 1) % 3]]) < 3) { why = 7; return 0; }
        /* binary and ternary exchange constraints */
        if (use_conf) for (int i = 0; i < T; i++) if (rq[i]) for (int j = 0; j < T; j++) if (cf[i][j] && al[j]) { if (rq[j]) { why = 9; return 0; } if (!dl[j]) dl[j] = 2; }
        if (use_ter) for (int t = 0; t < nter; t++) {
            int r0 = rq[ter[t][0]], r1 = rq[ter[t][1]], r2 = rq[ter[t][2]];
            if (r0 + r1 + r2 == 3) { why = 9; return 0; }
            if (r0 + r1 + r2 == 2) { int z = ter[t][r0 ? (r1 ? 2 : 1) : 0]; if (!dl[z]) dl[z] = 3; }
        }
        /* link reductions of size one and two, in H (rows included) and in H \ M (rows excluded) */
        for (int i = -10; i < T; i++) {
            int v[3], fixed;
            if (i < 0) { v[0] = R[i + 10][0]; v[1] = R[i + 10][1]; v[2] = R[i + 10][2]; fixed = 1; }
            else { if (!al[i]) continue; v[0] = ta[i]; v[1] = tb[i]; v[2] = tc[i]; fixed = rq[i]; }
            for (int s = 0; s < 3; s++) {
                int x = v[s], j = v[(s + 1) % 3], k = v[(s + 2) % 3];
                for (int version = 0; version < 2; version++) {
                    if (version == 1 && i < 0) continue;
                    uint32_t S = version ? (compn[x][j] | compn[x][k]) : (comp[x][j] | comp[x][k]);
                    S &= ~((1u << j) | (1u << k));
                    if (popc(S) <= 1) { if (fixed) { why = 4 + version; return 0; } if (!dl[i]) dl[i] = 4 + version; }
                    else if (popc(S) == 2) {
                        int c = -1, d = -1; for (int z = 0; z < n; z++) if (S >> z & 1) { if (c < 0) c = z; else d = z; }
                        int u = lookup(x, c, d), ualive, ufixed;
                        if (version == 0) { ualive = u == -2 || (u >= 0 && al[u]); ufixed = u == -2 || (u >= 0 && rq[u]); }
                        else { ualive = u >= 0 && al[u]; ufixed = u >= 0 && rq[u]; }
                        if (ualive) {
                            if (fixed && ufixed) { why = 4 + version; return 0; }
                            if (fixed) { if (!dl[u]) dl[u] = 4 + version; }
                            else if (ufixed) { if (!dl[i]) dl[i] = 4 + version; }
                        }
                    }
                }
            }
        }
        /* per point: feasible link orders, complete links at orders five and six */
        int Q = 0, sumqmax = 0, qmaxs[21], V[21], W[21], G[21];
        for (int x = 0; x < n; x++) {
            int q = 0, w = 0, g2 = 0; uint32_t vm = 0;
            for (int y = 0; y < n; y++) if (y != x) { if (comp[x][y]) { q++; vm |= 1u << y; g2 += popc(comp[x][y]); } if (rp[x][y]) w++; }
            int g = g2 / 2, lowq = w > 5 ? w : 5, qmin = 0, qmax = 0;
            if (!use_code) {
                for (int qq = lowq; qq <= q; qq++) if (fmin_edges(qq) <= g) { if (!qmin) qmin = qq; qmax = qq; }
            } else {
                int ns[21]={0}, weak=0, can_use_three=0;
                for(int y=0;y<n;++y) if ((vm>>y)&1) {
                    int d=popc(comp[x][y]);
                    if(rp[x][y]) weak|=d<4; else ++ns[d];
                }
                for(int qq=lowq;qq<=q;++qq) {
                    int left=q-qq, cost=0;
                    for(int d=1;left && d<=20;d++){
                        int take=ns[d]<left?ns[d]:left;
                        left-=take;cost+=take*d;
                    }
                    if(left) {why=10;return 0;}
                    int discount=(q-qq)*(q-qq-1)/2;
                    int available=g-(cost>discount?cost-discount:0);
                    if(available<fmin_edges(qq))continue;
                    int three=qq>10 || (qq>6 && available>=2*qq+3);
                    if(weak && !three)continue;
                    if(!qmin)qmin=qq;
                    qmax=qq;
                    can_use_three|=three;
                }
                if(!can_use_three) for(int y=0;y<n;++y)
                    if (y!=x && comp[x][y] && popc(comp[x][y])<4)
                        for(int i=0;i<T;++i) if(al[i] && (tm[i]>>x&1) && (tm[i]>>y&1)) dl[i]=6;
                if(qmin==q && g==fmin_edges(q))
                    for(int i=0;i<T;++i) if(al[i] && (tm[i]>>x&1)) fr[i]=1;
            }
            if (!qmax) { why = 10; return 0; }
            Q += q; sumqmax += qmax; qmaxs[x] = qmax; V[x] = vm; W[x] = w; G[x] = g;
            if (qmax <= 6) {
                for (int y = 0; y < n; y++) if (vm >> y & 1) if (popc(comp[x][y]) < qmin - 1) {
                    if (rp[x][y]) { why = 11; return 0; }
                    for (int i = 0; i < T; i++) if (al[i] && (tm[i] >> x & 1) && (tm[i] >> y & 1) && !dl[i]) dl[i] = 6;
                }
                if (q == qmin || w == q) {
                    for (int y = 0; y < n; y++) if (vm >> y & 1) {
                        if ((comp[x][y] | (1u << y)) != vm) { why = 11; return 0; }
                        for (int z = y + 1; z < n; z++) if (vm >> z & 1) { int u = lookup(x, y, z); if (u >= 0) fr[u] = 1; }
                    }
                }
            }
        }
        Q /= 2;
        int Qmin = n <= 12 ? 51 : 48;
        if (Q < Qmin || sumqmax < 2 * Qmin) { why = 12; return 0; }
        if (Q * ((n - 1) / 2) < 21 * (n - (n % 2 == 0))) { why = 12; return 0; }
        int changed = 0;
        for (int i = 0; i < T; i++) {
            if (dl[i] && al[i]) { if (rq[i]) { why = dl[i]; return 0; } al[i] = 0; changed = 1; }
        }
        for (int i = 0; i < T; i++) if (fr[i] && !rq[i]) { if (!al[i]) { why = 15; return 0; } rq[i] = 1; changed = 1; }
        if (changed) continue;
        /* terminal tests at the fixpoint */
        if (n <= 12) {                      /* all 2^(n-1) cuts, visited in Gray-code order */
            int in = Q, side[21] = {0};       /* start: every point on side 0, all Q pairs internal */
            for (uint32_t step = 1; step < (1u << (n - 1)); step++) {
                int v = __builtin_ctz(step), same = 0, other = 0;
                for (int y = 0; y < n; y++) if (y != v && comp[v][y]) { if (side[y] == side[v]) same++; else other++; }
                in += other - same; side[v] ^= 1;     /* v changes side */
                if (in <= 20) { why = 13; return 0; }
            }
        }
        {
            int slack = Q - Qmin, sumfmin = 0, sq = 0;
            for (int x = 0; x < n; x++) {
                unsigned char lst[600]; int rx = 0;
                for (int r = 0; r < 10; r++) if (Rm[r] >> x & 1) rx++;
                for (int i = 0; i < T; i++) lst[i] = al[i] && (tm[i] >> x & 1);
                int cap = rx + greedy_cliques(lst), g = G[x] < cap ? G[x] : cap, q = popc(V[x]);
                int lowq = W[x] > 5 ? W[x] : 5; if (q - slack > lowq) lowq = q - slack;
                int qmax = 0, fm = 1000;
                for (int qq = lowq; qq <= q; qq++) if (fmin_edges(qq) <= g) { qmax = qq; if (fmin_edges(qq) < fm) fm = fmin_edges(qq); }
                if (!qmax) { why = 14; return 0; }
                sq += qmax; sumfmin += fm;
            }
            if (sq < 2 * Qmin) { why = 14; return 0; }
            int hmax = 10 + greedy_cliques(al);
            if (3 * hmax < sumfmin || hmax < Qmin) { why = 14; return 0; }
            if (n <= 13 && 3 * hmax < 4 * Qmin) { why = 14; return 0; }   /* links: t_x >= 2 q_x when q_x <= 12, so 3|H| >= 4|Q| */
        }
        (void)qmaxs;
        return 1;
    }
}

/* ---------- witness replay ---------- */
static const unsigned char *wp, *we;
static int bad;
static void skip_node(void) {
    if (wp >= we) { bad = 1; return; }
    int t = *wp++;
    if (t == 'X' || t == 'U') return;
    if (t == 'C') { int k = *wp++; wp += k; return; }
    if (t == 'N') { wp += 33; return; }
    if (t == 'B' || t == 'b') { wp += 3; skip_node(); skip_node(); return; }
    if (t == 'P' || t == 'p') { wp += 2; skip_node(); skip_node(); return; }
    bad = 1;
}
static int unresolved;
static int eval_node(unsigned char *al, unsigned char *rq, unsigned char (*rpp)[21]) {      /* 1 = verified */
    unsigned char a2[600], r2[600]; memcpy(a2, al, T); memcpy(r2, rq, T);
    RQP = rpp;
    why = 0; nnodes++;
    int ok = propagate(a2, r2);
    RQP = NULL;
    if (!ok) { whyc[why]++; lastleaf = why; skip_node(); return !bad; }
    if (wp >= we) { bad = 1; return 0; }
    int t = *wp++;
    if (t == 'U') { unresolved = 1; return 0; }
    if (t == 'X') return 0;                                       /* claimed contradiction not found */
    if (t == 'N') {                                               /* eleven pairwise pair-disjoint triples of H */
        uint32_t pk[11];
        for (int s = 0; s < 11; s++) {
            int a = wp[0], b = wp[1], c = wp[2]; wp += 3;
            if (!(a < b && b < c && c < n)) return 0;
            uint32_t m = (1u << a) | (1u << b) | (1u << c); int inH = 0;
            for (int r = 0; r < 10; r++) if (Rm[r] == m) inH = 1;                  /* a row of M */
            if (!inH && idx3[a][b][c] >= 0 && r2[idx3[a][b][c]]) inH = 1;           /* a required triple */
            if (!inH) return 0;
            for (int q = 0; q < s; q++) if (popc(pk[q] & m) > 1) return 0;          /* pair-disjoint, distinct */
            pk[s] = m;
        }
        lastleaf = 18; npk++;
        return 1;
    }
    if (t == 'C') {
        int k = *wp++; if (k > 20) return 0;
        int pa[20], pb[20];
        for (int s = 0; s < k; s++) { int id = *wp++, b = 1; while (b * (b - 1) / 2 + b <= id) b++; pa[s] = id - b * (b - 1) / 2; pb[s] = b; if (pa[s] >= b || b >= n) return 0; }
        for (int i = 0; i < T; i++) if (a2[i]) {
            int hit = 0;
            for (int s = 0; s < k && !hit; s++) if ((tm[i] >> pa[s] & 1) && (tm[i] >> pb[s] & 1)) hit = 1;
            if (!hit) return 0;
        }
        ncov++; lastleaf = 16;
        return 1;
    }
    if (t == 'B' || t == 'b' || t == 'P' || t == 'p') {
        int istri = t == 'B' || t == 'b', posfirst = t == 'B' || t == 'P', i = -1, a = wp[0], b = wp[1], c = istri ? wp[2] : 0;
        wp += istri ? 3 : 2;
        if (istri) { if (a >= n || b >= n || c >= n || !(a < b && b < c)) return 0; i = idx3[a][b][c]; if (i < 0) return 0; }
        else if (b >= n || !(a < b)) return 0;
        for (int branch = 0; branch < 2; branch++) {
            int pos = branch == 0 ? posfirst : !posfirst;
            unsigned char a3[600], r3[600], p3[21][21];
            memcpy(a3, a2, T); memcpy(r3, r2, T); memcpy(p3, rpp, sizeof p3);
            if (istri) { if (pos) r3[i] = 1; else a3[i] = 0; }                        /* triple in H / not in H */
            else if (pos) p3[a][b] = 1;                                                /* pair used */
            else for (int j = 0; j < T; j++) if ((tm[j] >> a & 1) && (tm[j] >> b & 1)) a3[j] = 0;   /* pair unused */
            int okb = eval_node(a3, r3, p3);
            if (!okb) { if (branch == 0 && unresolved) skip_node(); return 0; }
        }
        return 1;
    }
    bad = 1; return 0;
}

/* Check the preorder grammar before the recursive verifier reads it.
   A budget stop disqualifies the whole record, even on a pruned branch. */
static int syntax(const unsigned char **cur, const unsigned char *end, int depth, int *stopped) {
    if (*cur>=end || depth>640) return 0;
    int t=*(*cur)++, extra=0;
    if (t=='U') { *stopped=1; return 1; }
    if (t=='X') return 1;
    if (t=='C') {
        if (*cur>=end || **cur>20) return 0;
        extra=*(*cur)++;
    } else if (t=='N') extra=33;
    else {
        if (t=='P' || t=='p') extra=2;
        else if (t=='B' || t=='b') extra=3;
        else return 0;
        if (end-*cur<extra) return 0;
        *cur+=extra;
        return syntax(cur,end,depth+1,stopped) && syntax(cur,end,depth+1,stopped);
    }
    if (end-*cur<extra) return 0;
    *cur+=extra;
    return 1;
}

int main(int argc, char **argv) {
    if (argc!=3) return 2;
    FILE *f = fopen(argv[1], "rb");
    unsigned char *cat = malloc((size_t)NCLASS * 41);
    if (!f || !cat || fread(cat,41,NCLASS,f)!=NCLASS || getc(f)!=EOF) { fprintf(stderr, "catalogue size\n"); return 1; }
    fclose(f);
    unsigned char *done = calloc(NCLASS, 1);
    unsigned char *seen = calloc(NCLASS,1);
    if (!seen || !done) return 2;
    long nrec = 0, nver = 0, nfail = 0, nun = 0, bymode[4] = {0}, nodes_bad = 0;
    for (int fi = 2; fi < argc; fi++) {
        FILE *w = fopen(argv[fi], "rb");
        uint32_t hdr[2];
        static unsigned char buf[1 << 24];
        if (!w) return 2;
        for (;;) {
            size_t got=fread(hdr,1,8,w);
            if (!got && feof(w)) break;
            if (got!=8 || !hdr[1]) return 2;
            if (hdr[1] > sizeof buf || fread(buf, 1, hdr[1], w) != hdr[1]) { fprintf(stderr, "truncated witness\n"); return 1; }
            uint32_t ci = hdr[0]; nrec++;
            if (ci >= NCLASS) { fprintf(stderr, "bad class id\n"); return 1; }
            unsigned char *rec = cat + (size_t)ci * 41;
            if (seen[ci]++) return 2;
            n = rec[0];
            if(n<9 || n>21) return 2;
            for (int r = 0; r < 10; r++) { memcpy(&Rm[r], rec + 1 + 4 * r, 4); int k = 0; for (int x = 0; x < 32; x++) if (Rm[r] >> x & 1) { if (x >= n || k >= 3) { fprintf(stderr, "bad row\n"); return 1; } R[r][k++] = x; } if (k != 3) { fprintf(stderr, "bad row\n"); return 1; } }
            /* the class is a connected packing on exactly n points */
            uint32_t all = 0; for (int r = 0; r < 10; r++) { all |= Rm[r]; for (int s = 0; s < r; s++) if (popc(Rm[r] & Rm[s]) > 1) { fprintf(stderr, "not a packing\n"); return 1; } }
            if (all != (1u << n) - 1 || !is_connected(Rm)) { fprintf(stderr, "bad class\n"); return 1; }
            wp = buf; we = buf + hdr[1]; bad = 0; unresolved = 0;
            long nodes_before=nnodes;
            lastleaf=0;
            int mode=*wp++, ok=0;
            use_code=(mode=='o');
            if (use_code) {
                if (wp==we) return 2;
                mode=*wp++;
            }
            if (mode=='K') {
                if (use_code || wp!=we) return 2;
            } else {
                if (mode!='0' && mode!='1' && mode!='2') return 2;
                const unsigned char *cur=wp;
                int stopped=0;
                if (!syntax(&cur,we,0,&stopped) || cur!=we) return 2;
                if (stopped) { nun++; continue; }
            }
            if (use_code) tcode0=their_code(Rm);
            if (mode == 'K') { int h = n / 2; ok = n <= 10 && h * (h - 1) / 2 + (n - h) * (n - h - 1) / 2 <= 20; bymode[3] += ok; }
            else {
                int s; E0 = energy_of(Rm, &s);
                memset(idx3, 0xff, sizeof idx3);
                for (int r = 0; r < 10; r++) idx3[R[r][0]][R[r][1]][R[r][2]] = -2;
                T = 0;
                for (int c = 2; c < n; c++) for (int b = 1; b < c; b++) for (int a = 0; a < b; a++) {
                    if (idx3[a][b][c] == -2) continue;
                    uint32_t m = (1u << a) | (1u << b) | (1u << c), th = 0;
                    for (int r = 0; r < 10; r++) if (popc(Rm[r] & m) >= 2) th |= 1u << r;
                    if (!th) continue;                          /* must share a pair with a row */
                    if (popc(th) == 1) { int rr = __builtin_ctz(th); if (forbidden(1, &rr, &m)) continue; }
                    ta[T] = a; tb[T] = b; tc[T] = c; tm[T] = m; touch[T] = th; idx3[a][b][c] = T; T++;
                }
                unsigned char al[600], rq[600];
                for (int i = 0; i < T; i++) { al[i] = 1; rq[i] = 0; }
                use_conf = use_ter = 0;
                static unsigned char rp0[21][21]; memset(rp0, 0, sizeof rp0);
                if (mode == '0') { ok = eval_node(al, rq, rp0); bymode[0] += ok; }
                else if (mode == '1' || mode == '2') {
                    unsigned char a0[600], r0[600]; memcpy(a0, al, T); memcpy(r0, rq, T);
                    why = 0;
                    if (!propagate(a0, r0)) { ok = 1; lastleaf = why; skip_node(); }   /* refuted already without exchanges */
                    else {
                        for (int i = 0; i < T; i++) { memset(cf[i], 0, T); memset(cfb[i], 0, sizeof cfb[i]); }
                        for (int i = 0; i < T; i++) if (a0[i]) for (int j = 0; j < i; j++) if (a0[j]) {
                            if (popc(tm[i] & tm[j]) > 1) continue;
                            uint32_t u = touch[i] | touch[j];
                            if (popc(u) > 2) continue;
                            int ban;
                            if (popc(u) == 1) ban = 1;               /* eleven pairwise non-touching triples */
                            else { int rr[2] = {__builtin_ctz(u), 31 - __builtin_clz(u)}; uint32_t nt[2]; nt[0] = tm[i]; nt[1] = tm[j]; ban = forbidden(2, rr, nt); }
                            if (ban) { cf[i][j] = cf[j][i] = 1; cfb[i][j >> 6] |= 1ULL << (j & 63); cfb[j][i >> 6] |= 1ULL << (i & 63); }
                        }
                        use_conf = 1;
                        nter = 0;
                        if (mode == '2') {
                            for (int i = 0; i < T; i++) if (a0[i]) for (int j = 0; j < i; j++) if (a0[j] && popc(tm[i] & tm[j]) <= 1 && popc(touch[i] | touch[j]) <= 3)
                                for (int k = 0; k < j; k++) if (a0[k] && popc(tm[i] & tm[k]) <= 1 && popc(tm[j] & tm[k]) <= 1 && !cf[i][j] && !cf[i][k] && !cf[j][k]) {
                                    uint32_t u = touch[i] | touch[j] | touch[k];
                                    if (popc(u) > 3) continue;
                                    int ban;
                                    if (popc(u) < 3) ban = 1;
                                    else { int rr[3], q = 0; for (int r = 0; r < 10; r++) if (u >> r & 1) rr[q++] = r; uint32_t nt[3] = {tm[i], tm[j], tm[k]}; ban = forbidden(3, rr, nt); }
                                    if (ban) { if (nter >= tercap) { tercap = tercap ? 2 * tercap : 4096; ter = realloc(ter, sizeof(int[3]) * tercap); } ter[nter][0] = i; ter[nter][1] = j; ter[nter][2] = k; nter++; }
                                }
                            use_ter = 1;
                        }
                        ok = eval_node(al, rq, rp0);
                    }
                    bymode[mode == '1' ? 1 : 2] += ok;
                } else bad = 1;
                if (wp != we && ok) { /* trailing bytes: malformed */ ok = 0; bad = 1; }
            }
            if (bad) nodes_bad++;
            if (ok) bycause[mode == 'K' ? 17 : (nnodes - nodes_before <= 1 ? lastleaf : 19)]++;
            if (ok) { nver++; if (done[ci]) fprintf(stderr, "duplicate verified record %u\n", ci); done[ci] = 1; }
            else if (unresolved) nun++;
            else { nfail++; fprintf(stderr, "FAILED class %u (mode %c)\n", ci, mode); }
        }
        fclose(w);
    }
    { static const char *nm[16] = {"?", "pair<3 (deleted required)", "2-exchange", "3-exchange", "reduction in H", "reduction in H\\M", "complete link deg", "required pair<3", "decided triple impossible", "required conflict", "link order (q,g)", "complete link", "shadow size/avg", "cut<=20", "clique bounds", "forced triple dead"};
      static const char *cn[20] = {"?", "pair<3 (deleted required)", "2-exchange", "3-exchange", "reduction in H", "reduction in H\\M", "complete link deg", "required pair<3", "decided triple impossible", "required conflict", "link order (q,g)", "complete link", "shadow size/avg", "cut<=20", "clique bounds", "forced triple dead", "20-pair cover", "balanced cut n<=10", "11-packing in H", "branching"};
      printf("verified classes by deciding test (single-node refutations) or branching:"); for (int i = 0; i < 20; i++) if (bycause[i]) printf(" [%s] %ld;", cn[i], bycause[i]); printf("\n");
      printf("nodes replayed %ld; 20-pair cover leaves %ld; 11-packing leaves %ld; ", nnodes, ncov, npk);
      printf("contradiction leaves by rule:"); for (int i = 0; i < 16; i++) if (whyc[i]) printf(" [%s] %ld;", nm[i], whyc[i]); printf("\n"); }
    long missing = 0;
    for (long i = 0; i < NCLASS; i++) if (!done[i]) missing++;
    printf("records %ld verified %ld (cut %ld, mode0 %ld, mode1 %ld, mode2 %ld) unresolved %ld FAILED %ld malformed %ld; classes without a verified refutation: %ld of %d\n",
           nrec, nver, bymode[3], bymode[0], bymode[1], bymode[2], nun, nfail, nodes_bad, missing, NCLASS);
    if (nfail || nodes_bad || !nrec || nrec!=nver+nun) return 2;
    FILE *o=fopen("accepted.bin","wb");
    if (!o || fwrite(done,1,NCLASS,o)!=NCLASS || fclose(o)) return 2;
    return 0;
}
