/* crosswalk.c -- map our catalogue (cat10.bin, our canonical order) to the row index of the
   submission's catalogue, so that their hints.txt (index, support, profile) can be compared with
   our residual.  Written from the convention in paper Sec. 5 / the catalogue description:
     * canonical form: rows taken in order of increasing intersection profile
       desc(i) = sum_j 16^{|r_i & r_j|}; at each depth the next row is one of the current group whose
       "score" is least, the score putting the row's points first inside each ordered point cell;
       cells are then split (points of the row first); the code is the list of scores, minimized
       lexicographically; the code is also the canonically relabelled packing;
     * parent of a class: drop the first row (in canonical order) whose removal keeps the packing
       connected, and take the canonical form of the rest;
     * catalogue order at level m: by the parent's position at level m-1, then by code.  Hence the
       order at level 10 is lexicographic in the chain (code at level 2, ..., code at level 10).
   Usage: crosswalk cat10.bin. Writes index.bin and level10.txt. */
#include "theircode.h"
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
typedef uint32_t B;
#define NCLASS 2950247
typedef struct { B r[10]; } Pk;

static int lexcmp(const B *a, const B *b, int len) { for (int i = 0; i < len; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1; return 0; }

/* ---- canonical form ---- */
static int Mr; static B P[10], grp[10], best[10], code[10];
static void crec(int d, B avail, int nc, const B *cells) {
    if (!avail) { if (lexcmp(code, best, 10) < 0) memcpy(best, code, sizeof best); return; }
    B smallest = ~0u, ties = 0;
    for (B x = avail & grp[d]; x; x &= x - 1) {
        int i = __builtin_ctz(x); B a = P[i], score = 0; int at = 0;
        for (int j = 0; j < nc; j++) { int k = __builtin_popcount(cells[j] & a); score |= ((1u << k) - 1) << at; at += __builtin_popcount(cells[j]); }
        if (score < smallest) { smallest = score; ties = 0; }
        if (score == smallest) ties |= 1u << i;
    }
    code[d] = smallest;
    if (lexcmp(best, code, d + 1) >= 0)            /* prefix not worse than the best so far */
        for (B x = ties; x; x &= x - 1) {
            int i = __builtin_ctz(x); B a = P[i], nx[24]; int nn = 0;
            for (int j = 0; j < nc; j++) { B u = cells[j] & a, v = cells[j] & ~a; if (u) nx[nn++] = u; if (v) nx[nn++] = v; }
            crec(d + 1, avail ^ (1u << i), nn, nx);
        }
    code[d] = 0;
}
static Pk canon_t(const B *rows, int m) {
    Mr = m; B all = 0; int desc[10], key[10];
    for (int i = 0; i < m; i++) { P[i] = rows[i]; all |= rows[i]; }
    for (int i = 0; i < m; i++) { int d = 0; for (int j = 0; j < m; j++) d += 1 << (4 * __builtin_popcount(P[i] & P[j])); desc[i] = key[i] = d; }
    for (int i = 1; i < m; i++) { int t = key[i], j = i - 1; while (j >= 0 && key[j] > t) { key[j + 1] = key[j]; j--; } key[j + 1] = t; }
    for (int i = 0; i < m; i++) { grp[i] = 0; for (int j = 0; j < m; j++) if (desc[j] == key[i]) grp[i] |= 1u << j; }
    for (int i = 0; i < 10; i++) { best[i] = ~0u; code[i] = 0; }
    B cells[1] = {all};
    crec(0, (1u << m) - 1, 1, cells);
    Pk o; memcpy(o.r, best, sizeof o.r); for (int i = m; i < 10; i++) o.r[i] = 0;
    return o;
}
static int connected(const B *p, int m) {
    B seen = 1, queue = 1;
    while (queue) { int i = __builtin_ctz(queue); queue &= queue - 1;
        for (int j = 0; j < m; j++) if (!(seen >> j & 1) && __builtin_popcount(p[i] & p[j]) == 1) { seen |= 1u << j; queue |= 1u << j; } }
    return seen == (1u << m) - 1;
}
static Pk parent_of(const Pk *c, int m) {
    for (int i = 0; i < m; i++) {
        B x[10]; memcpy(x, c->r, sizeof x); x[i] = x[m - 1]; x[m - 1] = 0;
        if (connected(x, m - 1)) return canon_t(x, m - 1);
    }
    fprintf(stderr, "no removable row\n"); exit(1);
}
/* ---- hash map of codes per level ---- */
typedef struct { Pk k; int par; int used; long rank; } Ent;
static Ent *tab[11]; static long cap[11], cnt[11];
static long hfind(int lv, const Pk *k) {
    uint64_t h = 1469598103934665603ULL; for (int i = 0; i < 10; i++) { h ^= k->r[i]; h *= 1099511628211ULL; }
    long i = (long)(h & (uint64_t)(cap[lv] - 1));
    while (tab[lv][i].used) { if (!memcmp(&tab[lv][i].k, k, sizeof *k)) return i; i = (i + 1) & (cap[lv] - 1); }
    return ~i;
}
static long level_get(int lv, const Pk *k);
static long level_get(int lv, const Pk *k) {
    long i = hfind(lv, k);
    if (i >= 0) return i;
    i = ~i; tab[lv][i].k = *k; tab[lv][i].used = 1; cnt[lv]++;
    if (lv > 1) { Pk p = parent_of(k, lv); tab[lv][i].par = (int)level_get(lv - 1, &p); } else tab[lv][i].par = -1;
    return i;
}
/* ---- ranking: sort entries of a level by (rank of parent, code) ---- */
static int cur_lv;
static int cmp_ent(const void *a, const void *b) {
    const Ent *x = &tab[cur_lv][*(const long *)a], *y = &tab[cur_lv][*(const long *)b];
    long px = cur_lv > 1 ? tab[cur_lv - 1][x->par].rank : 0, py = cur_lv > 1 ? tab[cur_lv - 1][y->par].rank : 0;
    if (px != py) return px < py ? -1 : 1;
    return lexcmp(x->k.r, y->k.r, 10);
}
int main(int argc, char **argv) {
    if (argc != 2) { fprintf(stderr, "usage: crosswalk cat10.bin\n"); return 2; }
    FILE *f = fopen(argv[1], "rb"); unsigned char *cat = malloc(41L * NCLASS);
    if (!cat || !f || fread(cat, 41, NCLASS, f) != NCLASS || getc(f)!=EOF) { fprintf(stderr, "short catalogue\n"); return 1; } fclose(f);
    long caps[11] = {0, 4, 4, 16, 64, 256, 1024, 8192, 65536, 1 << 20, 1 << 23};
    for (int lv = 1; lv <= 10; lv++) { cap[lv] = caps[lv]; tab[lv] = calloc(cap[lv], sizeof(Ent)); }
    long *slot = malloc(sizeof(long) * NCLASS);
    for (long ci = 0; ci < NCLASS; ci++) {
        B rows[10]; memcpy(rows, cat + 41 * ci + 1, 40);
        Pk c = canon_t(rows, 10);
        TCode second = their_code(rows);
        if (tc_lex(c.r,second.r,10)!=0) { fprintf(stderr,"inconsistent order\n"); return 1; }
        long i = hfind(10, &c);
        if (i >= 0) { fprintf(stderr, "two catalogue classes with the same code: %ld\n", ci); return 1; }
        slot[ci] = level_get(10, &c);
    }
    for (int lv = 1; lv <= 10; lv++) {
        long *ord = malloc(sizeof(long) * cnt[lv]), q = 0;
        for (long i = 0; i < cap[lv]; i++) if (tab[lv][i].used) ord[q++] = i;
        cur_lv = lv; qsort(ord, q, sizeof(long), cmp_ent);
        for (long r = 0; r < q; r++) tab[lv][ord[r]].rank = r;
        printf("level %d: %ld classes reached from level 10\n", lv, q);
        if (lv==10) {
            if (q!=NCLASS) return 1;
            FILE *out=fopen("level10.txt","w");
            if (!out) return 1;
            for (long r=0; r<q; ++r)
                for (int j=0; j<10; ++j)
                    if (fprintf(out,"%u%c",tab[10][ord[r]].k.r[j],j==9?'\n':' ')<0) return 1;
            if (fclose(out)) return 1;
        }
        free(ord);
    }
    FILE *map=fopen("index.bin","wb");
    if (!map) return 1;
    for (long ci=0; ci<NCLASS; ++ci) {
        uint32_t ix=(uint32_t)tab[10][slot[ci]].rank;
        if(ix>=NCLASS || fwrite(&ix,4,1,map)!=1) return 1;
    }
    return fclose(map)!=0;
}
