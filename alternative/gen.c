/* gen.c -- independent catalogue of connected packings of triples (any two rows share <= 1 point,
   rows connected through shared points), up to isomorphism, for 1..10 rows.
   Own canonical form: points of multiplicity >= 2 ("repeated") with petal counts, plus "core"
   rows (rows with >= 2 repeated points) as hyperedges; colour refinement + individualisation,
   minimum leaf encoding, no pruning (so correctness only needs label-invariance).
   Usage: gen P OUTFILE      (P worker processes for level 10)
   Writes OUTFILE: 2,950,247 records of 41 bytes: uint8 support, uint32 rows[10] (little endian),
   sorted by canonical code.  Prints per-level, per-support class counts. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <unistd.h>
#include <sys/wait.h>

typedef uint32_t B;
#define KEY 40
typedef struct { uint8_t b[KEY]; } Code;
static int pc(B x) { return __builtin_popcount(x); }
static int lo(B x) { return __builtin_ctz(x); }

/* ---------- canonical form ---------- */
typedef struct {
    int k, c;              /* repeated points, core rows */
    uint16_t core[10];     /* masks over repeated-point indices */
    uint8_t pet[16];       /* petal rows per repeated point */
    uint16_t rowsof[16];   /* core rows through each repeated point */
} Str;

static void rank_sigs(int k, uint16_t sig[][13], int *col, int *ncol) {
    int idx[16];
    for (int i = 0; i < k; i++) idx[i] = i;
    for (int i = 1; i < k; i++) {                 /* insertion sort by signature */
        int v = idx[i], j = i - 1;
        while (j >= 0 && memcmp(sig[idx[j]], sig[v], sizeof sig[0]) > 0) { idx[j + 1] = idx[j]; j--; }
        idx[j + 1] = v;
    }
    int r = 0;
    for (int i = 0; i < k; i++) {
        if (i > 0 && memcmp(sig[idx[i - 1]], sig[idx[i]], sizeof sig[0]) != 0) r++;
        col[idx[i]] = r;
    }
    *ncol = r + 1;
}
/* big-endian comparison keys: memcmp order = lexicographic order of uint16 values */
static void put16(uint16_t *s, int i, unsigned v) { uint8_t *p = (uint8_t *)&s[i]; p[0] = v >> 8; p[1] = v & 255; }

static int refine(const Str *S, int *col, int ncol) {
    uint16_t sig[16][13];
    for (;;) {
        for (int v = 0; v < S->k; v++) {
            unsigned e[10]; int ne = 0;
            for (B m = S->rowsof[v]; m; m &= m - 1) {
                int j = lo(m);
                unsigned cs[2]; int nc = 0;
                for (B w = S->core[j]; w; w &= w - 1) if (lo(w) != v) cs[nc++] = col[lo(w)];
                if (nc == 1) cs[1] = 31;
                if (nc == 2 && cs[0] > cs[1]) { unsigned t = cs[0]; cs[0] = cs[1]; cs[1] = t; }
                e[ne++] = (nc << 10) | (cs[0] << 5) | cs[1];
            }
            for (int i = 1; i < ne; i++) { unsigned t = e[i]; int j = i - 1; while (j >= 0 && e[j] > t) { e[j + 1] = e[j]; j--; } e[j + 1] = t; }
            memset(sig[v], 0, sizeof sig[v]);
            put16(sig[v], 0, col[v]);
            put16(sig[v], 1, ne);
            for (int i = 0; i < ne; i++) put16(sig[v], 2 + i, e[i]);
        }
        int nc2;
        int col2[16];
        rank_sigs(S->k, sig, col2, &nc2);
        memcpy(col, col2, sizeof(int) * S->k);
        if (nc2 == ncol) return ncol;
        ncol = nc2;
    }
}

static void encode(const Str *S, const int *lab, int r, Code *out) {
    uint16_t m[10];
    for (int j = 0; j < S->c; j++) {
        unsigned x = 0;
        for (B w = S->core[j]; w; w &= w - 1) x |= 1u << lab[lo(w)];
        m[j] = x;
    }
    for (int i = 1; i < S->c; i++) { uint16_t t = m[i]; int j = i - 1; while (j >= 0 && m[j] > t) { m[j + 1] = m[j]; j--; } m[j + 1] = t; }
    memset(out, 0, sizeof *out);
    out->b[0] = r; out->b[1] = S->k; out->b[2] = S->c;
    for (int v = 0; v < S->k; v++) out->b[3 + lab[v]] = S->pet[v];
    for (int j = 0; j < S->c; j++) { out->b[18 + 2 * j] = m[j] >> 8; out->b[19 + 2 * j] = m[j] & 255; }
}

static long leaves_seen;
static void search(const Str *S, int *col, int ncol, int r, Code *best, int *bestlab, int *have) {
    ncol = refine(S, col, ncol);
    if (ncol == S->k) {
        Code c; leaves_seen++;
        encode(S, col, r, &c);
        if (!*have || memcmp(&c, best, sizeof c) < 0) { *best = c; memcpy(bestlab, col, sizeof(int) * S->k); *have = 1; }
        return;
    }
    int cnt[16] = {0};
    for (int v = 0; v < S->k; v++) cnt[col[v]]++;
    int tc = 0;
    while (cnt[tc] < 2) tc++;                     /* first non-singleton colour: invariant */
    for (int v = 0; v < S->k; v++) if (col[v] == tc) {
        int c2[16];
        uint16_t sig[16][13];
        for (int u = 0; u < S->k; u++) { memset(sig[u], 0, sizeof sig[u]); put16(sig[u], 0, 2 * col[u] + (col[u] == tc && u != v)); }
        int nc2;
        rank_sigs(S->k, sig, c2, &nc2);
        search(S, c2, nc2, r, best, bestlab, have);
    }
}

/* canonical code and canonical relabelled packing (points 0..s-1) */
static int canon(const B *rows, int r, Code *code, B *out) {
    if (r == 1) { memset(code, 0, sizeof *code); code->b[0] = 1; out[0] = 7; return 3; }
    int deg[32] = {0};
    B all = 0;
    for (int i = 0; i < r; i++) { all |= rows[i]; for (B w = rows[i]; w; w &= w - 1) deg[lo(w)]++; }
    Str S; memset(&S, 0, sizeof S);
    int idx[32];
    for (B w = all; w; w &= w - 1) { int x = lo(w); idx[x] = -1; if (deg[x] >= 2) idx[x] = S.k++; }
    for (int i = 0; i < r; i++) {
        unsigned m = 0;
        for (B w = rows[i]; w; w &= w - 1) if (idx[lo(w)] >= 0) m |= 1u << idx[lo(w)];
        if (pc(m) >= 2) { S.core[S.c] = m; for (B w = m; w; w &= w - 1) S.rowsof[lo(w)] |= 1u << S.c; S.c++; }
        else if (pc(m) == 1) S.pet[lo(m)]++;
        else { fprintf(stderr, "row with no repeated point\n"); exit(1); }
    }
    int col[16], ncol;
    uint16_t sig[16][13];
    for (int v = 0; v < S.k; v++) {
        int c2 = 0, c3 = 0;
        for (B m = S.rowsof[v]; m; m &= m - 1) { if (pc(S.core[lo(m)]) == 2) c2++; else c3++; }
        memset(sig[v], 0, sizeof sig[v]);
        put16(sig[v], 0, S.pet[v]); put16(sig[v], 1, c2); put16(sig[v], 2, c3);
    }
    rank_sigs(S.k, sig, col, &ncol);
    int lab[16], have = 0;
    search(&S, col, ncol, r, code, lab, &have);
    /* rebuild canonical packing from the code */
    int k = code->b[1], c = code->b[2], s = k, o = 0;
    for (int j = 0; j < c; j++) {
        B m = (code->b[18 + 2 * j] << 8) | code->b[19 + 2 * j];
        while (pc(m) < 3) m |= 1u << s++;
        out[o++] = m;
    }
    for (int v = 0; v < k; v++) for (int t = 0; t < code->b[3 + v]; t++) { out[o++] = (1u << v) | (1u << s) | (1u << (s + 1)); s += 2; }
    if (o != r || s != pc(all)) { fprintf(stderr, "canon rebuild mismatch\n"); exit(1); }
    return s;
}

/* ---------- hash set of codes ---------- */
typedef struct { Code *v; uint32_t *tab; size_t n, cap, mask; } Set;
static uint64_t hcode(const Code *c) { uint64_t h = 1469598103934665603ULL; for (int i = 0; i < KEY; i++) { h ^= c->b[i]; h *= 1099511628211ULL; } return h ^ (h >> 29); }
static void set_init(Set *S, size_t cap) { S->cap = cap; S->n = 0; S->v = malloc(sizeof(Code) * cap); size_t t = 1; while (t < 2 * cap) t <<= 1; S->mask = t - 1; S->tab = malloc(sizeof(uint32_t) * t); memset(S->tab, 0xff, sizeof(uint32_t) * t); }
static int set_add(Set *S, const Code *c) {
    size_t h = hcode(c) & S->mask;
    while (S->tab[h] != 0xffffffffu) { if (!memcmp(&S->v[S->tab[h]], c, KEY)) return 0; h = (h + 1) & S->mask; }
    if (S->n >= S->cap) { fprintf(stderr, "set full\n"); exit(1); }
    S->v[S->n] = *c; S->tab[h] = S->n++; return 1;
}

static int connected(const B *rows, int r) {
    unsigned seen = 1, grow = 1;
    while (grow) { grow = 0; for (int i = 0; i < r; i++) if (!(seen >> i & 1)) for (int j = 0; j < r; j++) if ((seen >> j & 1) && (rows[i] & rows[j])) { seen |= 1u << i; grow = 1; break; } }
    return seen == (1u << r) - 1;
}
static void check_packing(const B *rows, int r) {
    for (int i = 0; i < r; i++) { if (pc(rows[i]) != 3) { fprintf(stderr, "bad row\n"); exit(1); } for (int j = 0; j < i; j++) if (pc(rows[i] & rows[j]) > 1) { fprintf(stderr, "not a packing\n"); exit(1); } }
    if (!connected(rows, r)) { fprintf(stderr, "disconnected\n"); exit(1); }
}

/* children of one class: add a triple on old points 0..s-1 plus new points s, s+1 (in order) */
static void children(const B *rows, int r, int s, Set *S) {
    B ch[10]; memcpy(ch, rows, sizeof(B) * r);
    for (int a = 0; a < s + 2; a++) for (int b = a + 1; b < s + 2; b++) for (int c = b + 1; c < s + 2; c++) {
        if (a >= s) continue;                     /* at least one old point */
        if (c == s + 1 && b != s) continue;       /* new points used in order */
        B h = (1u << a) | (1u << b) | (1u << c);
        int ok = 1;
        for (int i = 0; i < r && ok; i++) if (pc(rows[i] & h) > 1) ok = 0;
        if (!ok) continue;
        ch[r] = h;
        Code code; B out[10];
        canon(ch, r + 1, &code, out);
        set_add(S, &code);
    }
}

static int support_of(const Code *c) {
    int k = c->b[1], n = c->b[2], s = k;
    if (c->b[0] == 1) return 3;
    for (int j = 0; j < n; j++) s += 3 - pc((c->b[18 + 2 * j] << 8) | c->b[19 + 2 * j]);
    for (int v = 0; v < k; v++) s += 2 * c->b[3 + v];
    return s;
}
static int cmpcode(const void *x, const void *y) { return memcmp(x, y, KEY); }

/* invariance test: random relabelling of points and rows of catalogue classes gives the same code */
static int test_mode(const char *cat, long samples) {
    FILE *f = fopen(cat, "rb"); fseek(f, 0, SEEK_END); long total = ftell(f) / 41;
    unsigned seed = 12345; long bad = 0;
    for (long t = 0; t < samples; t++) {
        seed = seed * 1103515245u + 12345u; long ci = (long)((seed >> 4) % (unsigned long)total);
        if (t < 2000) ci = total - 1 - t;                 /* include the densest (most symmetric) classes */
        unsigned char rec[41]; fseek(f, ci * 41, SEEK_SET); if (fread(rec, 41, 1, f) != 1) return 1;
        B rows[10], perm[10], out[10]; memcpy(rows, rec + 1, 40);
        int s = rec[0], pi[32];
        for (int i = 0; i < s; i++) pi[i] = i;
        for (int i = s - 1; i > 0; i--) { seed = seed * 1103515245u + 12345u; int j = (seed >> 8) % (i + 1); int x = pi[i]; pi[i] = pi[j]; pi[j] = x; }
        for (int r = 0; r < 10; r++) { B m = 0; for (B w = rows[r]; w; w &= w - 1) m |= 1u << pi[lo(w)]; perm[r] = m; }
        for (int i = 9; i > 0; i--) { seed = seed * 1103515245u + 12345u; int j = (seed >> 8) % (i + 1); B x = perm[i]; perm[i] = perm[j]; perm[j] = x; }
        Code c1, c2; canon(rows, 10, &c1, out); canon(perm, 10, &c2, out);
        if (memcmp(&c1, &c2, KEY)) bad++;
    }
    printf("invariance test: %ld relabelled samples, %ld code mismatches\n", samples, bad);
    return bad != 0;
}

int main(int argc, char **argv) {
    if (argc == 4 && argv[1][0] == 'T') return test_mode(argv[2], atol(argv[3]));
    if (argc != 3) { fprintf(stderr, "usage: gen P OUT\n"); return 2; }
    int P = atoi(argv[1]);
    if (P < 1 || P > 5 || strcmp(argv[2],"cat10.bin")) return 2;
    /* levels 1..9 in process */
    Code *lev = malloc(sizeof(Code)); size_t nlev = 1;
    { B r0 = 7; B o[1]; canon(&r0, 1, &lev[0], o); }
    printf("rows 1: 1 classes\n");
    for (int r = 1; r < 9; r++) {
        Set S; set_init(&S, 400000);
        for (size_t i = 0; i < nlev; i++) {
            B rows[10]; Code dummy;
            /* rebuild packing from code via canon on decoded rows */
            int k = lev[i].b[1], c = lev[i].b[2], s = k, o = 0;
            if (r == 1) { rows[0] = 7; s = 3; o = 1; }
            else {
                for (int j = 0; j < c; j++) { B m = (lev[i].b[18 + 2 * j] << 8) | lev[i].b[19 + 2 * j]; while (pc(m) < 3) m |= 1u << s++; rows[o++] = m; }
                for (int v = 0; v < k; v++) for (int t = 0; t < lev[i].b[3 + v]; t++) { rows[o++] = (1u << v) | (1u << s) | (1u << (s + 1)); s += 2; }
            }
            (void)dummy;
            check_packing(rows, r);
            children(rows, r, s, &S);
        }
        free(lev); lev = S.v; nlev = S.n; free(S.tab);
        long by[32] = {0};
        for (size_t i = 0; i < nlev; i++) by[support_of(&lev[i])]++;
        printf("rows %d: %zu classes;", r + 1, nlev);
        for (int s = 0; s < 32; s++) if (by[s]) printf(" %d:%ld", s, by[s]);
        printf("\n"); fflush(stdout);
    }
    if (P == 0) return 0;
    /* level 10 in P processes, parents split by index mod P */
    for (int p = 0; p < P; p++) {
        pid_t pid = fork();
        if (pid < 0) return 2;
        if (pid == 0) {
            Set S; set_init(&S, 3200000);
            for (size_t i = p; i < nlev; i += P) {
                B rows[10]; int k = lev[i].b[1], c = lev[i].b[2], s = k, o = 0;
                for (int j = 0; j < c; j++) { B m = (lev[i].b[18 + 2 * j] << 8) | lev[i].b[19 + 2 * j]; while (pc(m) < 3) m |= 1u << s++; rows[o++] = m; }
                for (int v = 0; v < k; v++) for (int t = 0; t < lev[i].b[3 + v]; t++) { rows[o++] = (1u << v) | (1u << s) | (1u << (s + 1)); s += 2; }
                check_packing(rows, 9);
                children(rows, 9, s, &S);
            }
            char fn[512]; snprintf(fn, sizeof fn, "%s.part%d", argv[2], p);
            FILE *f = fopen(fn, "wbx");
            if (!f || fwrite(S.v,sizeof(Code),S.n,f)!=S.n || fclose(f)) _exit(2);
            fprintf(stderr, "worker %d: %zu codes, %ld leaves\n", p, S.n, leaves_seen);
            _exit(0);
        }
    }
    for (int p = 0; p < P; p++) { int st; wait(&st); if (!WIFEXITED(st) || WEXITSTATUS(st)) { fprintf(stderr, "worker failed\n"); return 1; } }
    Set S; set_init(&S, 3200000);
    for (int p = 0; p < P; p++) {
        char fn[512]; snprintf(fn, sizeof fn, "%s.part%d", argv[2], p);
        FILE *f = fopen(fn, "rb"); Code c;
        if (!f) return 2;
        while (fread(&c, sizeof c, 1, f) == 1) set_add(&S, &c);
        if (ferror(f) || fclose(f) || unlink(fn)) return 2;
    }
    qsort(S.v, S.n, sizeof(Code), cmpcode);
    long by[32] = {0};
    FILE *f = fopen(argv[2], "wbx");
    if (!f) return 2;
    for (size_t i = 0; i < S.n; i++) {
        B rows[10], out[10];
        int k = S.v[i].b[1], c = S.v[i].b[2], s = k, o = 0;
        for (int j = 0; j < c; j++) { B m = (S.v[i].b[18 + 2 * j] << 8) | S.v[i].b[19 + 2 * j]; while (pc(m) < 3) m |= 1u << s++; rows[o++] = m; }
        for (int v = 0; v < k; v++) for (int t = 0; t < S.v[i].b[3 + v]; t++) { rows[o++] = (1u << v) | (1u << s) | (1u << (s + 1)); s += 2; }
        check_packing(rows, 10);
        Code again; canon(rows, 10, &again, out);          /* idempotence */
        if (memcmp(&again, &S.v[i], KEY)) { fprintf(stderr, "canon not idempotent\n"); return 1; }
        uint8_t sb = s; fwrite(&sb, 1, 1, f); fwrite(rows, sizeof(B), 10, f);
        by[s]++;
    }
    if (ferror(f) || fclose(f)) return 2;
    printf("rows 10: %zu classes;", S.n);
    for (int s = 0; s < 32; s++) if (by[s]) printf(" %d:%ld", s, by[s]);
    printf("\n");
    return 0;
}
