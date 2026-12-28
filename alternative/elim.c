/* elim.c -- independent elimination of the ten-row catalogue (Erdos #719, u3qaa6, TenDeletionCheck).
   Written from paper.tex Sections 2-7 (not from search.cpp/conditions.hpp).  For each connected
   10-row packing M on n points (11 <= n <= 21) it refutes the existence of a family H of triples with
   M a spanning maximum packing of minimum energy E and (res): tau(H \ P) >= 21 for all maximum P.
   Rules (each a necessary condition, see the note README.md):
     S0 candidates: non-row triples on the n points sharing a pair with a row (maximality, spanning)
     S1 one-row exchange, S2 two-row exchange (paper Sec. 6; Sec. 4 connectivity and Claim)
     P1 every used pair has >= 3 completions (Sec. 2); P2 forcing of the last three completions
     P3 static/dynamic binary conflicts
     P4 link irreducibility in H and in H\M: size-1 reductions, size-2 reductions with cover {c,d}
     P5 q >= 5; q <= 6 => complete link (Sec. 2); P6 g >= 2q for 5<=q<=12, min degree 3 above (Sec. 3)
     P7 shadow: |E(Q)| >= 51 (n<=12) / 48 (n>=13), balanced-cut average, all cuts for n <= 12 (Sec. 6)
     L  leaf: <= 20 pairs covering every possible non-row triple contradicts (res) with P = M.
   Search: branch on including / excluding a triple, node budget per class.
   Witness tokens: 'X' contradiction | 'C' k pair*k | 'B' a b c <include> <exclude> | 'U' budget stop.
   Usage: elim CAT.bin FIRST LAST STEP BUDGET WITNESS.out [IDLIST]  (classes FIRST..LAST-1 step STEP) */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

typedef uint32_t B;
#include "theircode.h"
#define MAXT 576
#define WS 9
typedef struct { uint64_t w[WS]; } Bits;
static int pc(B x) { return __builtin_popcount(x); }
static int lo(B x) { return __builtin_ctz(x); }
static inline int has(const Bits *b, int i) { return (b->w[i >> 6] >> (i & 63)) & 1; }
static inline void setb(Bits *b, int i) { b->w[i >> 6] |= 1ULL << (i & 63); }
static inline void clrb(Bits *b, int i) { b->w[i >> 6] &= ~(1ULL << (i & 63)); }
static inline int anyand(const Bits *a, const Bits *b) { for (int i = 0; i < WS; i++) if (a->w[i] & b->w[i]) return 1; return 0; }
static inline int cnt(const Bits *a) { int r = 0; for (int i = 0; i < WS; i++) r += __builtin_popcountll(a->w[i]); return r; }
static inline int cntand(const Bits *a, const Bits *b) { int r = 0; for (int i = 0; i < WS; i++) r += __builtin_popcountll(a->w[i] & b->w[i]); return r; }
#define PID(a, b) ((a) < (b) ? (b) * ((b) - 1) / 2 + (a) : (a) * ((a) - 1) / 2 + (b))

/* ---------- instance ---------- */
static int n, E0, T;
static B rows[10], tri[MAXT];
static uint16_t touch[MAXT];
static uint8_t tp[MAXT][3];                     /* pair ids of each candidate */
static int16_t lut[21][21][21];                 /* sorted (a,b,c) -> candidate index, -1 none, -2 row */
static Bits paircand[210];                     /* candidates containing the pair */
static B rowthird[210];                         /* third point of the row on the pair, as a mask */
static Bits conf[MAXT];                         /* static binary conflicts */
static int energy(const B *p) { int d[32] = {0}, e = 0; for (int i = 0; i < 10; i++) for (B w = p[i]; w; w &= w - 1) d[lo(w)]++; for (int x = 0; x < 32; x++) e += d[x] * (d[x] - 1) / 2; return e; }
static int connected(const B *p) {
    B cover = p[0]; unsigned used = 1;
    for (int grow = 1; grow;) { grow = 0; for (int i = 1; i < 10; i++) if (!(used >> i & 1) && (cover & p[i])) { cover |= p[i]; used |= 1u << i; grow = 1; } }
    return used == 1023;
}
/* exchange result M' (a maximum packing of H) contradicts the choice of M */
static int lower(const B *p) {
    if (!connected(p)) return 1;                     /* every maximum packing is connected (Sec. 4) */
    B all = 0; for (int i = 0; i < 10; i++) all |= p[i];
    int d = n - pc(all), e = energy(p);
    if (d > 0) return e < E0 + d;                  /* Claim of Sec. 4 */
    return e < E0;                                 /* minimum energy */
}
/* tie-break: equal energy, full support, connected -> forbidden iff code(M') < code(M) */
static int use_code; static long ncode; static TCode tcode0;
static int code_lower(const B *p) {
    ncode++;
    TCode t = their_code(p);
    return tc_lex(t.r, tcode0.r, 10) < 0;
}
/* same test for M' = M - rows(rm) + t1 (+ t2), energy computed incrementally */
static int deg0[32], s3_mode = 0;
static int lower_ex(unsigned rm, B t1, B t2) {
    B aff = t1 | t2; for (unsigned r = rm; r; r &= r - 1) aff |= rows[lo(r)];
    int e = E0, d = 0;
    for (B w = aff; w; w &= w - 1) {
        int x = lo(w), o = deg0[x], nw = o + (t1 >> x & 1) + (t2 >> x & 1);
        for (unsigned r = rm; r; r &= r - 1) nw -= rows[lo(r)] >> x & 1;
        e += nw * (nw - 1) / 2 - o * (o - 1) / 2;
        if (o > 0 && nw == 0) d++;
    }
    if (d > 0 ? e < E0 + d : e < E0) return 1;
    B p[10]; memcpy(p, rows, sizeof p);
    int r1 = lo(rm); p[r1] = t1; if (t2) p[lo(rm & (rm - 1))] = t2;
    if (!connected(p)) return 1;
    return use_code && d == 0 && e == E0 && code_lower(p);
}
static int lower3(unsigned rm, B t1, B t2, B t3) {
    B aff = t1 | t2 | t3; for (unsigned r = rm; r; r &= r - 1) aff |= rows[lo(r)];
    int e = E0, d = 0;
    for (B w = aff; w; w &= w - 1) {
        int x = lo(w), o = deg0[x], nw = o + (t1 >> x & 1) + (t2 >> x & 1) + (t3 >> x & 1);
        for (unsigned r = rm; r; r &= r - 1) nw -= rows[lo(r)] >> x & 1;
        e += nw * (nw - 1) / 2 - o * (o - 1) / 2;
        if (o > 0 && nw == 0) d++;
    }
    if (d > 0 ? e < E0 + d : e < E0) return 1;
    B p[10]; memcpy(p, rows, sizeof p);
    unsigned r = rm; p[lo(r)] = t1; r &= r - 1; p[lo(r)] = t2; r &= r - 1; p[lo(r)] = t3;
    if (!connected(p)) return 1;
    return use_code && d == 0 && e == E0 && code_lower(p);
}
/* S3: three new mutually pair-disjoint triples touching <= 3 rows, no conflicting pair among them */
static int *third_list[MAXT], third_n[MAXT], third_cap[MAXT], use_s3;
static long ns3;
static void add_third(int i, int j, int k) {
    if (third_n[i] + 2 > third_cap[i]) { third_cap[i] = third_cap[i] ? 2 * third_cap[i] : 64; third_list[i] = realloc(third_list[i], sizeof(int) * third_cap[i]); }
    third_list[i][third_n[i]++] = j; third_list[i][third_n[i]++] = k;
}
static void build_s3(const Bits *A0) {
    for (int i = 0; i < T; i++) third_n[i] = 0;
    int L[MAXT], nl = 0;
    for (int i = 0; i < T; i++) if (has(A0, i) && pc(touch[i]) <= 3) L[nl++] = i;
    for (int a = 0; a < nl; a++) for (int b = 0; b < a; b++) {
        int i = L[a], j = L[b];
        if (pc(tri[i] & tri[j]) > 1 || has(&conf[i], j) || pc(touch[i] | touch[j]) > 3) continue;
        for (int c = 0; c < b; c++) {
            int k = L[c];
            unsigned u = touch[i] | touch[j] | touch[k];
            if (pc(u) > 3 || pc(tri[i] & tri[k]) > 1 || pc(tri[j] & tri[k]) > 1 || has(&conf[i], k) || has(&conf[j], k)) continue;
            int ban = pc(u) < 3 || lower3(u, tri[i], tri[j], tri[k]);
            if (ban) { add_third(i, j, k); add_third(j, i, k); add_third(k, i, j); ns3++; }
        }
    }
}
static void build(void) {
    E0 = energy(rows);
    T = 0;
    memset(deg0, 0, sizeof deg0); for (int i = 0; i < 10; i++) for (B w = rows[i]; w; w &= w - 1) deg0[lo(w)]++;
    memset(lut, 0xff, sizeof lut);
    for (int i = 0; i < 10; i++) { B r = rows[i]; int a = lo(r); r &= r - 1; int b = lo(r); r &= r - 1; lut[a][b][lo(r)] = -2; }
    memset(paircand, 0, sizeof paircand); memset(rowthird, 0, sizeof rowthird); memset(conf, 0, sizeof conf);
    for (int i = 0; i < 10; i++) { B r = rows[i]; int a = lo(r), b = lo(r & (r - 1)), c = 31 - __builtin_clz(r);
        rowthird[PID(a, b)] = 1u << c; rowthird[PID(a, c)] = 1u << b; rowthird[PID(b, c)] = 1u << a; }
    for (int c = 2; c < n; c++) for (int b = 1; b < c; b++) for (int a = 0; a < b; a++) {
        B t = (1u << a) | (1u << b) | (1u << c), tm = 0; int isrow = 0;
        for (int i = 0; i < 10; i++) { if (rows[i] == t) isrow = 1; if (pc(rows[i] & t) >= 2) tm |= 1u << i; }
        if (isrow || !tm) continue;
        if (pc(tm) == 1) {                             /* S1: one-row exchange */
            if (lower_ex(tm, t, 0)) continue;
        }
        tri[T] = t; touch[T] = tm; lut[a][b][c] = T;
        tp[T][0] = PID(a, b); tp[T][1] = PID(a, c); tp[T][2] = PID(b, c);
        setb(&paircand[PID(a, b)], T); setb(&paircand[PID(a, c)], T); setb(&paircand[PID(b, c)], T);
        T++;
        if (T >= MAXT) { fprintf(stderr, "too many candidates\n"); exit(1); }
    }
}
/* S2: two new pair-disjoint triples touching <= 2 rows in total, among the candidates in A0 (the
   candidates alive after the root propagation without conflicts; conflicts with others never matter) */
static long ns2pairs;
static void build_s2(const Bits *A0) {
    int L[MAXT], nl = 0;
    for (int i = 0; i < T; i++) if (has(A0, i) && pc(touch[i]) <= 2) L[nl++] = i;
    for (int r = 0; r < 10; r++) {                   /* both touch only row r: packing of size 11 */
        int sub[MAXT], ns = 0;
        for (int a = 0; a < nl; a++) if (touch[L[a]] == (1u << r)) sub[ns++] = L[a];
        for (int a = 0; a < ns; a++) for (int b = 0; b < a; b++) if (pc(tri[sub[a]] & tri[sub[b]]) <= 1) { setb(&conf[sub[a]], sub[b]); setb(&conf[sub[b]], sub[a]); }
    }
    for (int r1 = 0; r1 < 10; r1++) for (int r2 = r1 + 1; r2 < 10; r2++) {
        unsigned U = (1u << r1) | (1u << r2);
        int sub[MAXT], ns = 0, del[MAXT];
        for (int a = 0; a < nl; a++) if (!(touch[L[a]] & ~U)) sub[ns++] = L[a];
        if (ns < 2) continue;
        int db[32]; memcpy(db, deg0, sizeof db);
        for (B w = rows[r1]; w; w &= w - 1) db[lo(w)]--;
        for (B w = rows[r2]; w; w &= w - 1) db[lo(w)]--;
        int Eb = E0; B Z = 0;
        for (B w = rows[r1] | rows[r2]; w; w &= w - 1) { int x = lo(w); Eb += db[x] * (db[x] - 1) / 2 - deg0[x] * (deg0[x] - 1) / 2; if (!db[x]) Z |= 1u << x; }
        /* components of the eight remaining rows */
        B comp[8]; int nc = 0; unsigned left = 1023 & ~U;
        while (left) { int i0 = lo(left); B c = rows[i0]; left &= ~(1u << i0);
            for (int grow = 1; grow;) { grow = 0; for (unsigned w = left; w; w &= w - 1) { int i = lo(w); if (rows[i] & c) { c |= rows[i]; left &= ~(1u << i); grow = 1; } } }
            comp[nc++] = c; }
        for (int a = 0; a < ns; a++) { B t = tri[sub[a]]; del[a] = 0; for (B w = t; w; w &= w - 1) del[a] += db[lo(w)]; }
        for (int a = 0; a < ns; a++) for (int b = 0; b < a; b++) {
            int i = sub[a], j = sub[b];
            if ((touch[i] | touch[j]) != U || pc(tri[i] & tri[j]) > 1) continue;
            ns2pairs++;
            int e = Eb + del[a] + del[b] + (pc(tri[i] & tri[j]) == 1), d = pc(Z & ~(tri[i] | tri[j]));
            int ban = d > 0 ? e < E0 + d : e < E0;
            if (!ban) {                                    /* connectivity of M - r1 - r2 + t + u */
                B cur = tri[i]; unsigned got = 0; int gotu = 0;
                for (int grow = 1; grow;) { grow = 0;
                    if (!gotu && (tri[j] & cur)) { cur |= tri[j]; gotu = 1; grow = 1; }
                    for (int c = 0; c < nc; c++) if (!(got >> c & 1) && (comp[c] & cur)) { cur |= comp[c]; got |= 1u << c; grow = 1; } }
                ban = !gotu || got != (1u << nc) - 1;
                if (!ban && use_code && d == 0 && e == E0) { B p[10]; memcpy(p, rows, sizeof p); p[r1] = tri[i]; p[r2] = tri[j]; ban = code_lower(p); }
            }
            if (ban) { setb(&conf[i], j); setb(&conf[j], i); }
        }
    }
}

/* ---------- propagation ---------- */
static long nprop;
static int tri_of(B t) { int a = lo(t); t &= t - 1; int b = lo(t); t &= t - 1; return lut[a][b][lo(t)]; }
/* least number of link edges at order q: complete at 5, 6 (Sec. 2); k = 1 table at 7, 8, 9 (Sec. 3,
   reproduced independently); g >= 2q up to 12 (DeletionCheck p = 10); minimum degree 3 above. */
static inline int fq(int q) { static const int t[13] = {0,0,0,0,0,10,15,18,24,19,20,23,24}; if(q==11 && !use_code)return 22; return q <= 12 ? t[q] : (3 * q + 1) / 2; }

/* greedy partition into cliques of the static conflict graph (deterministic, index order) */
static int cliques(Bits L) {
    int c = 0;
    for (int k = 0; k < WS; k++) while (L.w[k]) {
        int i = 64 * k + __builtin_ctzll(L.w[k]); clrb(&L, i); c++;
        Bits ext; for (int m = 0; m < WS; m++) ext.w[m] = conf[i].w[m] & L.w[m];
        for (int m = 0; m < WS; m++) while (ext.w[m]) {
            int y = 64 * m + __builtin_ctzll(ext.w[m]); clrb(&L, y);
            for (int r = 0; r < WS; r++) ext.w[r] &= conf[y].w[r] & L.w[r];
        }
    }
    return c;
}
/* returns 0 on contradiction, 1 at the fixpoint */
static int max_rounds = 1000, terminal = 1;     /* probes may stop early (only failures are used) */
static const uint64_t *RPcur;                    /* explicitly required pairs (branching), may be NULL */
static int propagate(Bits *A, Bits *Y) {
    nprop++;
    for (int k = 0; k < WS; k++) if (Y->w[k] & ~A->w[k]) return 0;   /* a required triple is impossible */
    for (int round = 0;; round++) {
        if (round >= max_rounds) return 1;
        B comp[210], compN[210];
        int changed = 0;
        for (int p = 0; p < 210; p++) { comp[p] = rowthird[p]; compN[p] = 0; }
        for (int k = 0; k < WS; k++) for (uint64_t z = A->w[k]; z; z &= z - 1) {
            int i = 64 * k + __builtin_ctzll(z); B t = tri[i];
            int a = lo(t), b = lo(t & (t - 1)), c = 31 - __builtin_clz(t);
            comp[PID(a, b)] |= 1u << c; comp[PID(a, c)] |= 1u << b; comp[PID(b, c)] |= 1u << a;
            compN[PID(a, b)] |= 1u << c; compN[PID(a, c)] |= 1u << b; compN[PID(b, c)] |= 1u << a;
        }
        unsigned char req[210];
        for (int p = 0; p < 210; p++) req[p] = rowthird[p] != 0 || (RPcur && (RPcur[p >> 6] >> (p & 63) & 1));
        for (int k = 0; k < WS; k++) for (uint64_t z = Y->w[k]; z; z &= z - 1) {
            B t = tri[64 * k + __builtin_ctzll(z)]; int a = lo(t), b = lo(t & (t - 1)), c = 31 - __builtin_clz(t);
            req[PID(a, b)] = req[PID(a, c)] = req[PID(b, c)] = 1;
        }
        Bits del; memset(&del, 0, sizeof del);
        /* P1, P2 */
        for (int b = 1; b < n; b++) for (int a = 0; a < b; a++) {
            int p = PID(a, b), c = pc(comp[p]);
            if (c < 3 && req[p]) return 0;
            if (c > 0 && c < 3) { for (int k = 0; k < WS; k++) del.w[k] |= paircand[p].w[k] & A->w[k]; }
            else if (c == 3 && req[p]) for (int k = 0; k < WS; k++) { uint64_t add = paircand[p].w[k] & A->w[k] & ~Y->w[k]; if (add) { Y->w[k] |= add; changed = 1; } }
        }
        /* P3 static conflicts with required triples */
        for (int k = 0; k < WS; k++) for (uint64_t z = Y->w[k]; z; z &= z - 1) {
            int i = 64 * k + __builtin_ctzll(z);
            if (anyand(&conf[i], Y)) return 0;
            for (int m = 0; m < WS; m++) del.w[m] |= conf[i].w[m] & A->w[m];
        }
        /* P3' ternary exchange constraints: two required members exclude the third */
        if (use_s3) for (int k = 0; k < WS; k++) for (uint64_t z = Y->w[k]; z; z &= z - 1) {
            int i = 64 * k + __builtin_ctzll(z);
            for (int q = 0; q < third_n[i]; q += 2) {
                int j = third_list[i][q], l = third_list[i][q + 1];
                if (has(Y, j)) { if (has(Y, l)) return 0; setb(&del, l); }
                else if (has(Y, l)) setb(&del, j);
            }
        }
        /* P4 link reductions, over alive triples and rows */
        for (int idx = -10; idx < T; idx++) {
            B t; int isrow = idx < 0, isreq;
            if (isrow) { t = rows[idx + 10]; isreq = 1; }
            else { if (!has(A, idx)) continue; t = tri[idx]; isreq = has(Y, idx); }
            for (B ap = t; ap; ap &= ap - 1) {
                int x = lo(ap); B o = t & ~(1u << x); int j = lo(o), k2 = lo(o & (o - 1));
                B S = (comp[PID(x, j)] | comp[PID(x, k2)]) & ~o;
                if (pc(S) <= 1) { if (isreq) return 0; setb(&del, idx); }
                else if (pc(S) == 2) {
                    B u = S | (1u << x); int ui = tri_of(u);
                    int ualive = ui == -2 || (ui >= 0 && has(A, ui)), ureq = ui == -2 || (ui >= 0 && has(Y, ui));
                    if (ualive) {
                        if (isreq && ureq) return 0;
                        if (isreq) setb(&del, ui); else if (ureq) setb(&del, idx);
                    }
                }
                if (!isrow) {                           /* link of H \ M */
                    B S2 = (compN[PID(x, j)] | compN[PID(x, k2)]) & ~o;
                    if (pc(S2) <= 1) { if (isreq) return 0; setb(&del, idx); }
                    else if (pc(S2) == 2) {
                        B u = S2 | (1u << x); int ui = tri_of(u);
                        if (ui >= 0 && has(A, ui)) {
                            int ureq = has(Y, ui);
                            if (isreq && ureq) return 0;
                            if (isreq) setb(&del, ui); else if (ureq) setb(&del, idx);
                        }
                    }
                }
            }
        }
        /* P5, P6 per point: feasible link orders q (q >= 5, q >= |W|, q <= |V|, g >= f(q)) */
        int Q2 = 0, sumq = 0;
        B Vm[21], Wm[21]; int gm[21];
        for (int x = 0; x < n; x++) {
            B V = 0, W = 0; int g2 = 0;
            for (int y = 0; y < n; y++) if (y != x) { int p = PID(x, y); if (comp[p]) { V |= 1u << y; g2 += pc(comp[p]); } if (req[p]) W |= 1u << y; }
            int q = pc(V), g = g2 / 2, lq = pc(W) > 5 ? pc(W) : 5, qmin = 99, qmax = 0;
            Q2 += q; Vm[x] = V; Wm[x] = W; gm[x] = g;
            if (!use_code) {
                for (int qq = lq; qq <= q; qq++) if (fq(qq) <= g) { if (qq < qmin) qmin = qq; qmax = qq; }
            } else {
                int free_deg[21], free_count=0; B low=0;
                for (B rest=V; rest; rest &= rest-1) {
                    int y=lo(rest), d=pc(comp[PID(x,y)]);
                    if (d<=3) low |= 1u<<y;
                    if ((W>>y)&1) continue;
                    int at=free_count++;
                    while (at && free_deg[at-1]>d) { free_deg[at]=free_deg[at-1]; --at; }
                    free_deg[at]=d;
                }
                int lost=0, allow_low=0;
                for(int qq=q;qq>=lq;--qq) {
                    int skip=q-qq;
                    if (skip) lost+=free_deg[skip-1];
                    int floor=fq(qq), ceiling=g-lost+skip*(skip-1)/2;
                    if (ceiling>g) ceiling=g;
                    if (floor>ceiling) continue;
                    int ok=qq>=11 || (qq>=7 && ceiling>=2*qq+3);
                    if (!ok && (low&W)) continue;
                    if (ok) allow_low=1;
                    if (!qmax) qmax=qq;
                    qmin=qq;
                }
                if (!allow_low) for(B rest=low;rest;rest&=rest-1){
                    int p=PID(x,lo(rest));
                    for(int k=0;k<WS;k++) del.w[k]|=paircand[p].w[k]&A->w[k];
                }
                if (qmin==q && fq(q)==g) {
                    for (B rest=V;rest;rest&=rest-1) {
                        int p=PID(x,lo(rest));
                        for (int k=0;k<WS;k++) {
                            uint64_t add=paircand[p].w[k]&A->w[k]&~Y->w[k];
                            if(add){Y->w[k]|=add;changed=1;}
                        }
                    }
                }
            }
            if (!qmax) return 0;
            sumq += qmax;
            if (qmax <= 6) {                                /* link is complete K_q, q = |V_x| in [qmin, 6] */
                for (B w = V; w; w &= w - 1) { int y = lo(w), p = PID(x, y);
                    if (pc(comp[p]) < qmin - 1) { if (req[p]) return 0; for (int k = 0; k < WS; k++) del.w[k] |= paircand[p].w[k] & A->w[k]; } }
                if (q == qmin || pc(W) == q) {              /* V_x = V */
                    for (B w = V; w; w &= w - 1) { int y = lo(w); if ((comp[PID(x, y)] | (1u << y)) != V) return 0;
                        for (B w2 = w & (w - 1); w2; w2 &= w2 - 1) { int z = lo(w2); int ui = tri_of((1u << x) | (1u << y) | (1u << z));
                            if (ui >= 0 && !has(Y, ui)) { setb(Y, ui); changed = 1; } } }
                }
            }
        }
        /* P7 shadow */
        int Q = Q2 / 2, Qmin = n <= 12 ? 51 : 48;
        if (Q < Qmin || sumq < 2 * Qmin) return 0;
        if (Q * ((n - 1) / 2) < 21 * (n - (n % 2 == 0))) return 0;
        /* apply deletions */
        for (int k = 0; k < WS; k++) { uint64_t d = del.w[k] & A->w[k]; if (d) { if (d & Y->w[k]) return 0; A->w[k] &= ~d; changed = 1; } }
        if (!changed) {
            if (!terminal) return 1;
            if (n <= 12) {                              /* every cut keeps >= 21 internal shadow pairs (Gray code) */
                B Qn[21]; int dg[21];
                for (int x = 0; x < n; x++) { Qn[x] = Vm[x]; dg[x] = pc(Vm[x]); }
                int in = Q; B Sm = 0;
                for (unsigned i = 1; i < (1u << (n - 1)); i++) {
                    int v = __builtin_ctz(i), on1 = pc(Qn[v] & Sm), on0 = dg[v] - on1;
                    if (Sm >> v & 1) in += on0 - on1; else in += on1 - on0;
                    Sm ^= 1u << v;
                    if (in <= 20) return 0;
                }
            }
            /* clique-partition bounds on link sizes and on |H| (binary conflicts) */
            int slack = Q - Qmin, sumqmax = 0, sumfmin = 0;
            for (int x = 0; x < n; x++) {
                Bits L; int rx = 0;
                for (int i = 0; i < 10; i++) if (rows[i] >> x & 1) rx++;
                memset(&L, 0, sizeof L);
                for (int y = 0; y < n; y++) if (y != x) { int p = PID(x, y); for (int k = 0; k < WS; k++) L.w[k] |= paircand[p].w[k] & A->w[k]; }
                int cap = rx + cliques(L), g = gm[x] < cap ? gm[x] : cap;
                int q = pc(Vm[x]), lq = pc(Wm[x]) > 5 ? pc(Wm[x]) : 5;
                if (q - slack > lq) lq = q - slack;
                int qmax = 0, fmin = 1000;
                for (int qq = lq; qq <= q; qq++) if (fq(qq) <= g) { qmax = qq; if (fq(qq) < fmin) fmin = fq(qq); }
                if (!qmax) return 0;
                sumqmax += qmax; sumfmin += fmin;
            }
            if (sumqmax < 2 * Qmin) return 0;
            int hmax = 10 + cliques(*A);
            if (3 * hmax < sumfmin || hmax < Qmin) return 0;
            if (n <= 13 && 3 * hmax < 4 * Qmin) return 0;      /* 3|H| = sum of link sizes >= sum 2q_x = 4|Q| (q_x <= 12) */
            return 1;
        }
    }
}

/* ---------- covers ---------- */
static uint32_t rng = 2463534242u;
static int best_gap_allow = 12, cover_att = 3, fallback = 0;
static uint32_t rnd(void) { rng ^= rng << 13; rng ^= rng >> 17; rng ^= rng << 5; return rng; }
/* nu(H) = 10: eleven pairwise pair-disjoint triples among the rows and the required triples are a
   contradiction.  Randomized greedy, then a bounded exact search. */
static int pk_n; static B pk_l[MAXT + 10], pk_best[11]; static long pk_nodes;
static int pk_dfs(const short *cand, int nc, int k, B *cur) {   /* exact: extend by compatible candidates */
    if (k == 11) { memcpy(pk_best, cur, sizeof(B) * 11); return 1; }
    if (++pk_nodes > 5000000) return 0;
    short nx[MAXT + 10];
    for (int a = 0; a < nc && k + nc - a >= 11; a++) {
        B t = pk_l[cand[a]]; int m = 0;
        for (int b = a + 1; b < nc; b++) if (pc(pk_l[cand[b]] & t) <= 1) nx[m++] = cand[b];
        if (k + 1 + m < 11) continue;
        cur[k] = t; if (pk_dfs(nx, m, k + 1, cur)) return 1;
    }
    return 0;
}
/* is there an 11-packing in rows + Y + {t} that contains t?  (then t cannot be in H) */
static int pack_with(const Bits *Y, B t) {
    pk_n = 0;
    for (int i = 0; i < 10; i++) if (pc(rows[i] & t) <= 1) pk_l[pk_n++] = rows[i];
    for (int kk = 0; kk < WS; kk++) for (uint64_t z = Y->w[kk]; z; z &= z - 1) { B u = tri[64 * kk + __builtin_ctzll(z)]; if (u != t && pc(u & t) <= 1) pk_l[pk_n++] = u; }
    if (pk_n < 10) return 0;
    short all[MAXT + 10]; for (int i = 0; i < pk_n; i++) all[i] = i;
    B cur[11]; cur[0] = t; pk_nodes = 0;
    return pk_dfs(all, pk_n, 1, cur);
}
static int pack_probe;
static int find11(const Bits *Y) {
    pk_n = 0;
    for (int i = 0; i < 10; i++) pk_l[pk_n++] = rows[i];
    for (int kk = 0; kk < WS; kk++) for (uint64_t z = Y->w[kk]; z; z &= z - 1) pk_l[pk_n++] = tri[64 * kk + __builtin_ctzll(z)];
    if (pk_n < 11) return 0;
    B cur[11];
    for (int att = 0; att < 3000; att++) {
        for (int i = pk_n - 1; i > 0; i--) { int j = rnd() % (i + 1); B t = pk_l[i]; pk_l[i] = pk_l[j]; pk_l[j] = t; }
        int k = 0;
        for (int i = 0; i < pk_n && k < 11; i++) { int ok = 1; for (int j = 0; j < k && ok; j++) if (pc(cur[j] & pk_l[i]) > 1) ok = 0; if (ok) cur[k++] = pk_l[i]; }
        if (k == 11) { memcpy(pk_best, cur, sizeof cur); return 1; }
    }
    short all[MAXT + 10]; for (int i = 0; i < pk_n; i++) all[i] = i;
    pk_nodes = 0; return pk_dfs(all, pk_n, 0, cur);
}
static int cover(const Bits *A, int attempts, unsigned char *out) {
    int m = 0, sc0[210];
    memset(sc0, 0, sizeof sc0);
    for (int k = 0; k < WS; k++) for (uint64_t z = A->w[k]; z; z &= z - 1) { int i = 64 * k + __builtin_ctzll(z); m++; sc0[tp[i][0]]++; sc0[tp[i][1]]++; sc0[tp[i][2]]++; }
    if (m == 0) return 0;
    for (int at = 0; at < attempts; at++) {
        Bits todo = *A; int left = m, used = 0, sc[210];
        memcpy(sc, sc0, sizeof sc);
        while (left > 0 && used < 20) {
            int best = 0, bp = -1, ties = 0;
            for (int p = 0; p < 210; p++) { int c = sc[p]; if (c > best) { best = c; bp = p; ties = 1; } else if (c == best && c > 0 && at > 0 && rnd() % (++ties) == 0) bp = p; }
            if (best * (20 - used) < left) break;
            out[used++] = bp; left -= best;
            for (int k = 0; k < WS; k++) { uint64_t z = todo.w[k] & paircand[bp].w[k]; todo.w[k] &= ~z;
                for (; z; z &= z - 1) { int i = 64 * k + __builtin_ctzll(z); sc[tp[i][0]]--; sc[tp[i][1]]--; sc[tp[i][2]]--; } }
        }
        if (left == 0) return used;
        if (at == 0 && left > best_gap_allow) return -1;   /* hopeless: skip random restarts */
    }
    return -1;
}

/* ---------- search with witness ---------- */
static unsigned char *wbuf; static size_t wlen, wcap;
static void emit(int c) { if (wlen >= wcap) { wcap = wcap ? 2 * wcap : 1 << 16; wbuf = realloc(wbuf, wcap); } wbuf[wlen++] = c; }
static long visits, budget, nprobe; static int stopped;

static int probe_depth = 0, probe_rounds = 1000, probe_terminal = 1, neg_probes = 0, pair_probes = 0;
typedef struct { Bits A, Y; uint64_t rp[4]; } St;
static int ppa[210], ppb[210];
static int prop_st(St *s) { RPcur = s->rp; int r = propagate(&s->A, &s->Y); RPcur = NULL; return r; }
static void apply_lit(St *s, int kind, int idx, int pos) {
    if (kind == 0) { if (pos) setb(&s->Y, idx); else clrb(&s->A, idx); }
    else { if (pos) s->rp[idx >> 6] |= 1ULL << (idx & 63); else for (int k = 0; k < WS; k++) s->A.w[k] &= ~paircand[idx].w[k]; }
}
static void emit_lit(int kind, int idx, int posfirst) {
    if (kind == 0) { B t = tri[idx]; emit(posfirst ? 'B' : 'b'); emit(lo(t)); emit(lo(t & (t - 1))); emit(31 - __builtin_clz(t)); }
    else { emit(posfirst ? 'P' : 'p'); emit(ppa[idx]); emit(ppb[idx]); }
}
/* learned covers: every cover C found anywhere is a clause "H\\M has a triple avoiding C" (condition
   (res) with P = M).  Kept per class, reused at every node: no alive avoider -> leaf C; one alive avoider
   t -> t is forced, recorded as the branch (t excluded: leaf C) followed by the t-included continuation. */
#define MAXCOV 1024
static Bits covK[MAXCOV]; static unsigned char covP[MAXCOV][20]; static int covk[MAXCOV], ncovl, covhead, learn_cov;
static void learn(const unsigned char *cp, int k) {
    int j = ncovl < MAXCOV ? ncovl++ : (covhead = (covhead + 1) % MAXCOV);
    if (ncovl <= MAXCOV && j == ncovl - 1) {}
    memset(&covK[j], 0, sizeof covK[j]); memcpy(covP[j], cp, k); covk[j] = k;
    uint64_t inC[4] = {0}; for (int q = 0; q < k; q++) inC[cp[q] >> 6] |= 1ULL << (cp[q] & 63);
    for (int i = 0; i < T; i++) { int hit = 0; for (int q = 0; q < 3; q++) if (inC[tp[i][q] >> 6] >> (tp[i][q] & 63) & 1) hit = 1; if (!hit) setb(&covK[j], i); }
}
static int emit_cover(const St *s, int att) {
    unsigned char cp[20]; int k = cover(&s->A, att, cp);
    if (k < 0) return 0;
    emit('C'); emit(k); for (int i = 0; i < k; i++) emit(cp[i]);
    if (learn_cov) learn(cp, k);
    return 1;
}
static int decided(const St *s, int kind, int idx) {
    if (kind == 0) return !has(&s->A, idx) || has(&s->Y, idx);
    if (rowthird[idx] || (s->rp[idx >> 6] >> (idx & 63) & 1)) return 1;
    if (!anyand(&paircand[idx], &s->A)) return 1;
    for (int k = 0; k < WS; k++) if (paircand[idx].w[k] & s->Y.w[k]) return 1;
    return 0;
}
static int rec(St s, int depth) {             /* returns 1 if refuted (witness complete), 0 if budget stop */
    visits++;
    if (!prop_st(&s)) { emit('X'); return 1; }
    if (emit_cover(&s, visits < 4 ? 8 : cover_att)) return 1;
    int clause_pick = -1;
    if (learn_cov) for (int again = 1; again; ) {       /* unit propagation over the learned cover clauses */
        again = 0; int bestc = 1000; clause_pick = -1;
        for (int j = 0; j < ncovl; j++) {
            int c = cntand(&covK[j], &s.A);
            if (c == 0) { emit('C'); emit(covk[j]); for (int q = 0; q < covk[j]; q++) emit(covP[j][q]); return 1; }
            int un = 0, last = -1;
            for (int kk = 0; kk < WS; kk++) { uint64_t z = covK[j].w[kk] & s.A.w[kk]; if (z & ~s.Y.w[kk]) last = 64 * kk + __builtin_ctzll(z & ~s.Y.w[kk]); un += __builtin_popcountll(z & ~s.Y.w[kk]); if (z & s.Y.w[kk]) un += 1000; }
            if (un >= 1000) continue;                     /* already satisfied by a required triple */
            if (un == 1) {
                emit_lit(0, last, 0); emit('C'); emit(covk[j]); for (int q = 0; q < covk[j]; q++) emit(covP[j][q]);
                apply_lit(&s, 0, last, 1);
                if (!prop_st(&s)) { emit('X'); return 1; }
                if (emit_cover(&s, 1)) return 1;
                again = 1; break;
            }
            if (un < bestc) { bestc = un; clause_pick = j; }
        }
        if (bestc > 6) clause_pick = -1;
    }
    if (pack_probe) {                                   /* nu(H) = 10 used globally on rows + required triples */
        if (find11(&s.Y)) { emit('N'); for (int q = 0; q < 11; q++) { B t = pk_best[q]; emit(lo(t)); t &= t - 1; emit(lo(t)); t &= t - 1; emit(lo(t)); } return 1; }
        for (int again = 1; again; ) { again = 0;
            for (int kk = 0; kk < WS; kk++) for (uint64_t z = s.A.w[kk] & ~s.Y.w[kk]; z; z &= z - 1) {
                int i = 64 * kk + __builtin_ctzll(z);
                if (!has(&s.A, i) || has(&s.Y, i) || !pack_with(&s.Y, tri[i])) continue;
                emit_lit(0, i, 1); emit('N'); for (int q = 0; q < 11; q++) { B t = pk_best[q]; emit(lo(t)); t &= t - 1; emit(lo(t)); t &= t - 1; emit(lo(t)); }
                apply_lit(&s, 0, i, 0); again = 1;
                if (!prop_st(&s)) { emit('X'); return 1; }
                if (emit_cover(&s, 1)) return 1;
            }
        }
    }
    if (visits >= budget) { emit('U'); stopped = 1; return 0; }
    int bk = -1, bi = -1; long bs = -1;
    if (depth < probe_depth) {
        for (int sweep = 0; sweep < 3; sweep++) {
            int failed = 0, ord[MAXT + 210], kind[MAXT + 210], pri[MAXT + 210], no = 0; bk = -1; bs = -1;
            for (int kk = 0; kk < WS; kk++) for (uint64_t z = s.A.w[kk] & ~s.Y.w[kk]; z; z &= z - 1) {
                int i = 64 * kk + __builtin_ctzll(z), sc = 3 * cntand(&conf[i], &s.A);
                for (int q = 0; q < 3; q++) { int c = cntand(&paircand[tp[i][q]], &s.A); if (c < 8) sc += 8 - c; }
                pri[no] = sc; kind[no] = 0; ord[no++] = i;
            }
            if (pair_probes) for (int p = 0; p < 210; p++) if (!decided(&s, 1, p)) { pri[no] = 100; kind[no] = 1; ord[no++] = p; }
            for (int a = 1; a < no; a++) { int v = ord[a], kd = kind[a], pv = pri[a], b2 = a - 1;
                while (b2 >= 0 && pri[b2] < pv) { ord[b2 + 1] = ord[b2]; kind[b2 + 1] = kind[b2]; pri[b2 + 1] = pri[b2]; b2--; }
                ord[b2 + 1] = v; kind[b2 + 1] = kd; pri[b2 + 1] = pv; }
            int na = cnt(&s.A);
            for (int a = 0; a < no; a++) {
                int kd = kind[a], i = ord[a];
                if (decided(&s, kd, i)) continue;
                long d1 = 0, d0 = 0;
                for (int pol = 1; pol >= 0; pol--) {
                    if (pol == 0 && !(neg_probes || kd == 1)) break;
                    St s1 = s; apply_lit(&s1, kd, i, pol);
                    nprobe++;
                    max_rounds = probe_rounds; terminal = probe_terminal;
                    int pr = prop_st(&s1);
                    max_rounds = 1000; terminal = 1;
                    if (!pr) {
                        emit_lit(kd, i, pol); emit('X'); failed++;
                        apply_lit(&s, kd, i, !pol);
                        if (!prop_st(&s)) { emit('X'); return 1; }
                        if (emit_cover(&s, 1)) return 1;
                        na = cnt(&s.A);
                        break;
                    }
                    long dd = 3 * (na - cnt(&s1.A)) + cnt(&s1.Y) - cnt(&s.Y);
                    if (pol) d1 = dd; else d0 = dd;
                    if (pol == 0 || !(neg_probes || kd == 1)) {
                        long sc = (neg_probes || kd == 1) ? (d1 + 1) * (d0 + 1) : d1;
                        if (sc > bs) { bs = sc; bk = kd; bi = i; }
                    }
                }
            }
            if (failed && emit_cover(&s, 4)) return 1;
            if (!failed) break;
        }
        if (bk >= 0 && decided(&s, bk, bi)) { bk = -1; bs = -1; }   /* stale choice: also reset its score */
    }
    if (clause_pick >= 0 && learn_cov == 2) {             /* branch inside the shortest learned clause */
        bk = -1; bs = -1;
        for (int kk = 0; kk < WS; kk++) for (uint64_t z = covK[clause_pick].w[kk] & s.A.w[kk] & ~s.Y.w[kk]; z; z &= z - 1) {
            int i = 64 * kk + __builtin_ctzll(z), sc = cntand(&conf[i], &s.A);
            if (sc > bs) { bs = sc; bk = 0; bi = i; }
        }
    }
    if (bk < 0 && fallback == 1) {                 /* branch on a pair: most alive completions */
        for (int p = 0; p < 210; p++) if (!decided(&s, 1, p)) { int c = cntand(&paircand[p], &s.A); if (c > bs) { bs = c; bk = 1; bi = p; } }
    }
    if (bk < 0 && fallback == 2) {                 /* branch on a pair: fewest alive completions */
        bs = 1000; for (int p = 0; p < 210; p++) if (!decided(&s, 1, p)) { int c = cntand(&paircand[p], &s.A); if (c < bs) { bs = c; bk = 1; bi = p; } }
        if (bk < 0) bs = -1;
    }
    if (bk < 0) {
        /* branch: alive non-required triple with most alive conflicts, then lowest pair slack */
        for (int kk = 0; kk < WS; kk++) for (uint64_t z = s.A.w[kk] & ~s.Y.w[kk]; z; z &= z - 1) {
            int i = 64 * kk + __builtin_ctzll(z), s2 = cntand(&conf[i], &s.A) * 4;
            int sl = cntand(&paircand[tp[i][0]], &s.A) + cntand(&paircand[tp[i][1]], &s.A) + cntand(&paircand[tp[i][2]], &s.A);
            s2 += 64 - sl;
            if (s2 > bs) { bs = s2; bk = 0; bi = i; }
        }
    }
    if (bk < 0 && find11(&s.Y)) {                      /* every candidate decided: H is known; nu(H) >= 11 */
        emit('N'); for (int q = 0; q < 11; q++) { B t = pk_best[q]; emit(lo(t)); t &= t - 1; emit(lo(t)); t &= t - 1; emit(lo(t)); }
        return 1; }
    if (bk < 0) {                                       /* every candidate decided, consistent, no 20-cover */
        if (getenv("SHOWLEAF")) { fprintf(stderr, "CONSISTENT LEAF: |H\\M| = %d triples:", cnt(&s.A));
            for (int i = 0; i < T; i++) if (has(&s.A, i)) { B t = tri[i]; fprintf(stderr, " %c%c%c", 'a' + lo(t), 'a' + lo(t & (t - 1)), 'a' + 31 - __builtin_clz(t)); }
            fprintf(stderr, "\n"); }
        emit('U'); stopped = 1; return 0; }
    emit_lit(bk, bi, 1);
    St s1 = s; apply_lit(&s1, bk, bi, 1);
    int r1 = rec(s1, depth + 1);
    if (!r1 && stopped) { emit('U'); return 0; }
    St s0 = s; apply_lit(&s0, bk, bi, 0);
    return rec(s0, depth + 1);
}

int main(int argc, char **argv) {
    if (argc != 7 && argc != 8) { fprintf(stderr, "usage\n"); return 2; }
    use_code = s3_mode = (argc == 8);
    probe_depth = use_code ? 3 : 1;
    for (int b = 1; b < 21; b++) for (int a = 0; a < b; a++) { ppa[PID(a, b)] = a; ppb[PID(a, b)] = b; }
    FILE *f = fopen(argv[1], "rb");
    long first = atol(argv[2]), last = atol(argv[3]), step = atol(argv[4]); budget = atol(argv[5]);
    FILE *wo = fopen(argv[6], "wb");
    long *ids = NULL, nids = 0;
    if (!f || !wo || step<1 || step>32 || first<0 || first>=step || budget<1 ||
        budget>1000000 || last<0 || last>2950247) return 2;
    if (argc==8) {
        FILE *li=fopen(argv[7],"r");
        long v;
        ids=malloc(sizeof(long)*2950247u);
        if (!li || !ids) return 2;
        while (fscanf(li,"%ld",&v)==1) {
            if(v<0 || v>=2950247 || (nids && v<=ids[nids-1])) return 2;
            ids[nids++]=v;
        }
        if(!feof(li) || !nids) return 2;
        fclose(li);
    }
    const long total=2950247;
    unsigned char *cat=malloc(total*41);
    if (!cat || fread(cat,41,total,f)!=(size_t)total || getc(f)!=EOF) return 2;
    fclose(f);
    long stat_static = 0, stat_search = 0, stat_un = 0, stat_cut = 0, sumvis = 0, maxvis = 0;
    long by_n[32][3]; memset(by_n, 0, sizeof by_n);
    long count = ids ? nids : (last > total ? total : last);
    for (long ii = ids ? 0 : first; ii < count; ii += ids ? 1 : step) {
        long ci = ids ? ids[ii] : ii;
        if (ids && (ci % step) != (first % step)) continue;
        unsigned char rec41[41];
        memcpy(rec41, cat + ci * 41, 41);
        n = rec41[0]; memcpy(rows, rec41 + 1, 40);
        wlen = 0; visits = 0; stopped = 0; ncovl = 0; covhead = 0;
        use_s3 = 0;                 /* ternary constraints of the previous class must not leak into stage 0 */
        int status;
        if (n <= 10) { emit('K'); status = 1; stat_cut++; }   /* balanced cut: handled separately */
        else {
            if (use_code) { tcode0 = their_code(rows); emit('o'); }
            build();  /* candidates and S1 */
            Bits A, Y; memset(&A, 0, sizeof A); memset(&Y, 0, sizeof Y);
            for (int i = 0; i < T; i++) setb(&A, i);
            int r;
            Bits A0 = A, Y0 = Y; unsigned char cp[20];
            int root = propagate(&A0, &Y0), k0 = root ? cover(&A0, 8, cp) : -1;
            if (!root) { emit('0'); emit('X'); r = 1; visits = 1; }
            else if (k0 >= 0) { emit('0'); emit('C'); emit(k0); for (int i = 0; i < k0; i++) emit(cp[i]); r = 1; visits = 1; }
            else { use_s3 = s3_mode; emit(use_s3 ? '2' : '1'); build_s2(&A0); if (use_s3) build_s3(&A0);
                if (getenv("CHECKS2")) {                   /* compare with the direct definition */
                    for (int i = 0; i < T; i++) for (int j = 0; j < i; j++) if (has(&A0, i) && has(&A0, j)) {
                        int ban = 0; B u = touch[i] | touch[j];
                        if (pc(tri[i] & tri[j]) <= 1 && pc(u) <= 2) { if (pc(u) == 1) ban = 1; else { B p[10]; memcpy(p, rows, sizeof p); p[lo(u)] = tri[i]; p[lo(u & (u - 1))] = tri[j]; ban = lower(p); } }
                        if (ban != has(&conf[i], j)) { fprintf(stderr, "S2 MISMATCH class %ld\n", ci); exit(1); }
                    }
                }
                St st0; st0.A = A; st0.Y = Y; memset(st0.rp, 0, sizeof st0.rp);
                r = rec(st0, 0); }
            status = r && !stopped;
            if (!status) stat_un++; else if (visits == 1) stat_static++; else stat_search++;
            sumvis += visits; if (visits > maxvis) maxvis = visits;
            by_n[n][status ? (visits == 1 ? 0 : 1) : 2]++;
        }
        uint32_t hdr[2] = {(uint32_t)ci, (uint32_t)wlen};
        if (fwrite(hdr,4,2,wo)!=2 || fwrite(wbuf,1,wlen,wo)!=wlen) return 2;
        if (!status) fprintf(stderr, "UNRESOLVED %ld n=%d visits=%ld\n", ci, n, visits);
        else if (getenv("SHOWVIS")) fprintf(stderr, "RESOLVED %ld n=%d visits=%ld\n", ci, n, visits);
    }
    if (fclose(wo)) return 2;
    printf("code tests %ld; ", ncode); printf("cut %ld static %ld search %ld unresolved %ld visits %ld max %ld props %ld probes %ld s2pairs %ld s3 %ld\n", stat_cut, stat_static, stat_search, stat_un, sumvis, maxvis, nprop, nprobe, ns2pairs, ns3);
    for (int s = 0; s < 32; s++) if (by_n[s][0] + by_n[s][1] + by_n[s][2]) printf("n=%d static %ld search %ld unresolved %ld\n", s, by_n[s][0], by_n[s][1], by_n[s][2]);
    return 0;
}
