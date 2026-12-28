/* theircode.h -- the submission's canonical code (paper Sec. 5; checked against crosswalk.c, whose
   output reproduces their catalogue order on all 12,088 hint lines).  Used as the single tie-break
   order O2: M' is lower than M iff tc(M') < tc(M) lexicographically.  Their exchange bans
   (Conf::lower -> Better) use exactly this order, so records checked under O2 are consistent with
   their CNF/LRAT refutations. */
#ifndef THEIRCODE_H
#define THEIRCODE_H
#include <stdint.h>
#include <string.h>
typedef struct { uint32_t r[10]; } TCode;
static uint32_t tc_P[10], tc_grp[10], tc_best[10], tc_cur[10];
static int tc_lex(const uint32_t *a, const uint32_t *b, int len) { for (int i = 0; i < len; i++) if (a[i] != b[i]) return a[i] < b[i] ? -1 : 1; return 0; }
static void tc_rec(int d, uint32_t avail, int nc, const uint32_t *cells) {
    if (!avail) { if (tc_lex(tc_cur, tc_best, 10) < 0) memcpy(tc_best, tc_cur, sizeof tc_best); return; }
    uint32_t smallest = ~0u, ties = 0;
    for (uint32_t x = avail & tc_grp[d]; x; x &= x - 1) {
        int i = __builtin_ctz(x); uint32_t a = tc_P[i], score = 0; int at = 0;
        for (int j = 0; j < nc; j++) { int k = __builtin_popcount(cells[j] & a); score |= ((1u << k) - 1) << at; at += __builtin_popcount(cells[j]); }
        if (score < smallest) { smallest = score; ties = 0; }
        if (score == smallest) ties |= 1u << i;
    }
    tc_cur[d] = smallest;
    if (tc_lex(tc_best, tc_cur, d + 1) >= 0)
        for (uint32_t x = ties; x; x &= x - 1) {
            int i = __builtin_ctz(x); uint32_t a = tc_P[i], nx[24]; int nn = 0;
            for (int j = 0; j < nc; j++) { uint32_t u = cells[j] & a, v = cells[j] & ~a; if (u) nx[nn++] = u; if (v) nx[nn++] = v; }
            tc_rec(d + 1, avail ^ (1u << i), nn, nx);
        }
    tc_cur[d] = 0;
}
static TCode their_code(const uint32_t *rows) {           /* ten rows */
    uint32_t all = 0; int desc[10], key[10];
    for (int i = 0; i < 10; i++) { tc_P[i] = rows[i]; all |= rows[i]; }
    for (int i = 0; i < 10; i++) { int d = 0; for (int j = 0; j < 10; j++) d += 1 << (4 * __builtin_popcount(tc_P[i] & tc_P[j])); desc[i] = key[i] = d; }
    for (int i = 1; i < 10; i++) { int t = key[i], j = i - 1; while (j >= 0 && key[j] > t) { key[j + 1] = key[j]; j--; } key[j + 1] = t; }
    for (int i = 0; i < 10; i++) { tc_grp[i] = 0; for (int j = 0; j < 10; j++) if (desc[j] == key[i]) tc_grp[i] |= 1u << j; }
    for (int i = 0; i < 10; i++) { tc_best[i] = ~0u; tc_cur[i] = 0; }
    uint32_t cells[1] = {all};
    tc_rec(0, (1u << 10) - 1, 1, cells);
    TCode o; memcpy(o.r, tc_best, sizeof o.r); return o;
}
#endif
