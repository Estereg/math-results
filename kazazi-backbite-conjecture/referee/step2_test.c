/* Referee's independent test (STEP 2).  Written from the definitions in
 * REPORT.md sections 1-5 only; shares no code with the author's programs.
 *
 * Input: graph6 lines on stdin (n <= 12).
 * For every graph F and every ordered non-adjacent pair (u,v):
 *   J = F + uv.
 *   (a) Proposition 4, literally: any two Hamiltonian paths of F lying in the
 *       same component of R(J) lie in the same component of R(F).
 *   (b) Key Lemma, literally: for every Hamiltonian path P of J through e,
 *       written with u before v, every j in 2..n, j != m+1, p_1 ~ p_j in F,
 *       every exit of P and every exit of P' = (p_{j-1},..,p_1,p_j,..,p_n)
 *       are in the same component of R(F).
 *   plus the auxiliary claims of section 2:
 *       - every E_c(P) is a Hamiltonian path of F   (checked edge by edge)
 *       - Lemma 3: Exits(P) nonempty
 *       - mirror principle (exits computed on reversed sequence with roles
 *         of u,v exchanged are the same set of paths)
 *       - Remark: the backbites of P in J that remove e are exactly
 *         E_0(P) / E_n(P), and these exits, when they exist, are backbites.
 *
 * Usage: step2_test [mindeg_mode]
 *   mode 0 (default): require delta(F) >= n/2, abort-report on any failure.
 *   mode 1: no degree requirement (negative control); failures are counted.
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>

#define MAXN 12
typedef uint64_t u64;

static int n;
static unsigned adjF[MAXN], adjJ[MAXN];

/* ---- path encoding: 4 bits per vertex, first vertex most significant ---- */
static u64 enc(const int *p) {
    u64 x = 0;
    for (int i = 0; i < n; i++) x = (x << 4) | (u64)p[i];
    return x;
}
static u64 canon(const int *p) { /* orientation with smaller first vertex */
    int q[MAXN];
    if (p[0] < p[n - 1]) return enc(p);
    for (int i = 0; i < n; i++) q[i] = p[n - 1 - i];
    return enc(q);
}

typedef struct { u64 *a; int *par; long cnt, cap; } PathSet;

static void ps_push(PathSet *S, u64 x) {
    if (S->cnt == S->cap) {
        S->cap = S->cap ? 2 * S->cap : 1024;
        S->a = realloc(S->a, S->cap * sizeof(u64));
        if (!S->a) { fprintf(stderr, "oom\n"); exit(2); }
    }
    S->a[S->cnt++] = x;
}
static long ps_find(const PathSet *S, u64 x) {
    long lo = 0, hi = S->cnt - 1;
    while (lo <= hi) {
        long mid = (lo + hi) / 2;
        if (S->a[mid] == x) return mid;
        if (S->a[mid] < x) lo = mid + 1; else hi = mid - 1;
    }
    return -1;
}
static int uf(int *par, int x) {
    while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; }
    return x;
}
static void un(int *par, int a, int b) {
    a = uf(par, a); b = uf(par, b);
    if (a != b) par[a] = b;
}

/* enumerate Hamiltonian paths of graph adj, one orientation each (first<last),
 * in increasing order of encoding (DFS in increasing vertex order). */
static int cur[MAXN];
static void dfs(const unsigned *adj, PathSet *S, int len, unsigned used) {
    if (len == n) {
        if (cur[0] < cur[n - 1]) ps_push(S, enc(cur));
        return;
    }
    unsigned cand = adj[cur[len - 1]] & ~used;
    for (int w = 0; w < n; w++) if (cand >> w & 1) {
        cur[len] = w;
        dfs(adj, S, len + 1, used | (1u << w));
    }
}
static void enumerate(const unsigned *adj, PathSet *S) {
    S->cnt = 0;
    for (int s = 0; s < n; s++) { cur[0] = s; dfs(adj, S, 1, 1u << s); }
}

/* backbite at the first vertex with target index k (1-based, k>=3) */
static void bb_first(const int *p, int k, int *q) {
    for (int i = 1; i <= k - 1; i++) q[i - 1] = p[k - 1 - i]; /* p_{k-1},...,p_1 */
    for (int i = k; i <= n; i++) q[i - 1] = p[i - 1];
}
static void rev(const int *p, int *q) { for (int i = 0; i < n; i++) q[i] = p[n - 1 - i]; }
static void dec(u64 x, int *p) { for (int i = n - 1; i >= 0; i--) { p[i] = (int)(x & 15); x >>= 4; } }

/* components of R(G): union over all backbites at both ends */
static void components(const unsigned *adj, PathSet *S) {
    S->par = realloc(S->par, (S->cnt ? S->cnt : 1) * sizeof(int));
    for (long i = 0; i < S->cnt; i++) S->par[i] = (int)i;
    int p[MAXN], r[MAXN], q[MAXN];
    for (long i = 0; i < S->cnt; i++) {
        dec(S->a[i], p);
        rev(p, r);
        for (int side = 0; side < 2; side++) {
            const int *w = side ? r : p;
            for (int k = 3; k <= n; k++) if (adj[w[0]] >> w[k - 1] & 1) {
                bb_first(w, k, q);
                long t = ps_find(S, canon(q));
                if (t < 0) { fprintf(stderr, "INTERNAL: backbite result not a path\n"); exit(2); }
                un(S->par, (int)i, (int)t);
            }
        }
    }
}

/* ---- exits, straight from the definition in REPORT section 2 ----
 * seq = (p_1..p_n) with (p_m,p_{m+1}) = (uu,vv).  Returns number of exits,
 * writes canonical encodings to out[], exit index to idx[]. */
static int is_ham_path_of_F(const int *q) {
    unsigned seen = 0;
    for (int i = 0; i < n; i++) seen |= 1u << q[i];
    if (seen != (1u << n) - 1) return 0;
    for (int i = 0; i + 1 < n; i++) if (!(adjF[q[i]] >> q[i + 1] & 1)) return 0;
    return 1;
}
static long bad_exit_not_path = 0;
static int exits(const int *p, int uu, int vv, u64 *out, int *idx) {
    int m = -1;
    for (int i = 1; i < n; i++) if (p[i - 1] == uu && p[i] == vv) m = i;
    if (m < 0) { fprintf(stderr, "INTERNAL: sequence not canonical\n"); exit(2); }
    int cnt = 0, q[MAXN];
#define A(x, y) (adjF[(x)] >> (y) & 1)
#define P(i) p[(i) - 1]
    for (int c = 0; c <= n; c++) {
        if (c == m) continue;
        int ok = 0, t = 0;
        if (c < m) {
            ok = A(vv, P(c + 1)) && (c == 0 || A(uu, P(c)));
            if (ok) {
                for (int i = 1; i <= c; i++) q[t++] = P(i);
                for (int i = m; i >= c + 1; i--) q[t++] = P(i);
                for (int i = m + 1; i <= n; i++) q[t++] = P(i);
            }
        } else {
            ok = A(uu, P(c)) && (c == n || A(vv, P(c + 1)));
            if (ok) {
                for (int i = 1; i <= m; i++) q[t++] = P(i);
                for (int i = c; i >= m + 1; i--) q[t++] = P(i);
                for (int i = c + 1; i <= n; i++) q[t++] = P(i);
            }
        }
        if (ok) {
            if (t != n || !is_ham_path_of_F(q)) bad_exit_not_path++;
            out[cnt] = canon(q); idx[cnt] = c; cnt++;
        }
    }
#undef A
#undef P
    return cnt;
}

static int cmp64(const void *a, const void *b) {
    u64 x = *(const u64 *)a, y = *(const u64 *)b;
    return x < y ? -1 : x > y;
}

/* statistics */
static long nG, nPairs, nPe, nPj, nExitPairs, nExits;
static long failProp4, failKey, failLemma3, failMirror, failRemark, failKeepE;
static long maxCompF, discF;

static PathSet HF, HJ;

static void do_graph(const char *g6, int mode) {
    n = g6[0] - 63;
    if (n > MAXN) { fprintf(stderr, "n too large\n"); exit(2); }
    memset(adjF, 0, sizeof adjF);
    int bit = 0; const char *s = g6 + 1;
    for (int j = 1; j < n; j++) for (int i = 0; i < j; i++) {
        int byte = s[bit / 6] - 63;
        if (byte >> (5 - bit % 6) & 1) { adjF[i] |= 1u << j; adjF[j] |= 1u << i; }
        bit++;
    }
    int mind = n;
    for (int i = 0; i < n; i++) { int d = __builtin_popcount(adjF[i]); if (d < mind) mind = d; }
    if (mode == 0 && 2 * mind < n) { fprintf(stderr, "graph violates delta>=n/2: %s\n", g6); exit(2); }
    nG++;

    enumerate(adjF, &HF);
    components(adjF, &HF);
    long ncomp = 0;
    for (long i = 0; i < HF.cnt; i++) if (uf(HF.par, (int)i) == i) ncomp++;
    if (ncomp > maxCompF) maxCompF = ncomp;
    if (ncomp > 1) discF++;

    long fP4 = 0, fK = 0;
    for (int u = 0; u < n; u++) for (int v = 0; v < n; v++) {
        if (u == v || (adjF[u] >> v & 1)) continue;
        nPairs++;
        memcpy(adjJ, adjF, sizeof adjF);
        adjJ[u] |= 1u << v; adjJ[v] |= 1u << u;
        enumerate(adjJ, &HJ);

        /* (a) Proposition 4 (only once per unordered pair) */
        if (u < v) {
            components(adjJ, &HJ);
            int *rep = malloc((HJ.cnt + 1) * sizeof(int));
            for (long i = 0; i < HJ.cnt; i++) rep[i] = -1;
            for (long i = 0; i < HJ.cnt; i++) {
                long f = ps_find(&HF, HJ.a[i]);
                if (f < 0) continue;              /* uses e */
                int cj = uf(HJ.par, (int)i), cf = uf(HF.par, (int)f);
                if (rep[cj] < 0) rep[cj] = cf;
                else if (rep[cj] != cf) { failProp4++; fP4++; }
            }
            free(rep);
        }

        /* (b) Key Lemma and section-2 claims, for the ordered pair (u,v) */
        int p0[MAXN], p[MAXN], pr[MAXN], pp[MAXN], q[MAXN];
        u64 ex[MAXN + 1], ex2[MAXN + 1], exm[MAXN + 1];
        int ix[MAXN + 1], ix2[MAXN + 1], ixm[MAXN + 1];
        for (long i = 0; i < HJ.cnt; i++) {
            if (ps_find(&HF, HJ.a[i]) >= 0) continue;   /* path of F, not in P_e */
            dec(HJ.a[i], p0);
            int m = -1, needrev = 0;
            for (int t = 1; t < n; t++) {
                if (p0[t - 1] == u && p0[t] == v) m = t;
                if (p0[t - 1] == v && p0[t] == u) needrev = 1;
            }
            if (needrev) { rev(p0, p); for (int t = 1; t < n; t++) if (p[t - 1] == u && p[t] == v) m = t; }
            else memcpy(p, p0, sizeof p0);
            if (m < 0) { fprintf(stderr, "INTERNAL: e not on path\n"); exit(2); }
            nPe++;

            int ne = exits(p, u, v, ex, ix);
            nExits += ne;
            if (ne == 0) failLemma3++;
            /* comp ids of the exits in R(F) */
            int cf[MAXN + 1];
            for (int a = 0; a < ne; a++) {
                long f = ps_find(&HF, ex[a]);
                if (f < 0) { bad_exit_not_path++; cf[a] = -1; }
                else cf[a] = uf(HF.par, (int)f);
            }
            /* mirror principle: reversed sequence, roles exchanged */
            rev(p, pr);
            int nm = exits(pr, v, u, exm, ixm);
            {
                u64 s1[MAXN + 1], s2[MAXN + 1];
                memcpy(s1, ex, ne * sizeof(u64)); memcpy(s2, exm, nm * sizeof(u64));
                qsort(s1, ne, sizeof(u64), cmp64); qsort(s2, nm, sizeof(u64), cmp64);
                if (ne != nm || memcmp(s1, s2, ne * sizeof(u64))) failMirror++;
                /* index correspondence c <-> n-c and same path */
                for (int a = 0; a < ne; a++) {
                    int found = 0;
                    for (int b = 0; b < nm; b++) if (ixm[b] == n - ix[a] && exm[b] == ex[a]) found = 1;
                    if (!found) failMirror++;
                }
            }
            /* Remark: backbites of P in J that remove e */
            {
                u64 bbres[2]; int nb = 0;
                /* at p_1, target p_k removes (p_{k-1},p_k): equals e iff k = m+1 */
                if (m + 1 >= 3 && (adjJ[p[0]] >> p[m] & 1)) { bb_first(p, m + 1, q); bbres[nb++] = canon(q);
                    int okk = 0; for (int a = 0; a < ne; a++) if (ix[a] == 0 && ex[a] == canon(q)) okk = 1;
                    if (!okk) failRemark++; }
                else { for (int a = 0; a < ne; a++) if (ix[a] == 0) failRemark++; }
                /* at p_n, i.e. at first vertex of reversed sequence pr; pr_k = p_{n+1-k};
                   removes (pr_{k-1},pr_k) = (p_{n+2-k},p_{n+1-k}) = e iff n+1-k = m */
                int k = n + 1 - m;
                if (k >= 3 && (adjJ[pr[0]] >> pr[k - 1] & 1)) { bb_first(pr, k, q); bbres[nb++] = canon(q);
                    int okk = 0; for (int a = 0; a < ne; a++) if (ix[a] == n && ex[a] == canon(q)) okk = 1;
                    if (!okk) failRemark++; }
                else { for (int a = 0; a < ne; a++) if (ix[a] == n) failRemark++; }
                (void)bbres;
            }

            /* Key Lemma */
            for (int j = 2; j <= n; j++) {
                if (j == m + 1) continue;
                if (!(adjF[p[0]] >> p[j - 1] & 1)) continue;
                nPj++;
                bb_first(p, j, pp);              /* (p_{j-1},..,p_1,p_j,..,p_n) */
                /* P' is a Hamiltonian path of J through e */
                long tj = ps_find(&HJ, canon(pp));
                if (tj < 0 || ps_find(&HF, canon(pp)) >= 0) failKeepE++;
                /* exits of P': put P' in canonical orientation w.r.t. (u,v) */
                int ppc[MAXN], isrev = 0;
                for (int t = 1; t < n; t++) if (pp[t - 1] == v && pp[t] == u) isrev = 1;
                if (isrev) rev(pp, ppc); else memcpy(ppc, pp, sizeof pp);
                int ne2 = exits(ppc, u, v, ex2, ix2);
                if (ne2 == 0) failLemma3++;
                /* section 5 "orientation of P'": j<=m canonical with same m; j>m+1 reversed with m'=j-1-m */
                if (j <= m) { if (isrev || pp[m - 1] != u || pp[m] != v) failMirror++; }
                else { if (!isrev || pp[j - 1 - m - 1] != v || pp[j - 1 - m] != u) failMirror++;
                    /* formulas applied to the sequence P' with roles exchanged */
                    u64 e3[MAXN + 1]; int i3[MAXN + 1];
                    int n3 = exits(pp, v, u, e3, i3);
                    u64 s1[MAXN + 1], s2[MAXN + 1];
                    memcpy(s1, ex2, ne2 * sizeof(u64)); memcpy(s2, e3, n3 * sizeof(u64));
                    qsort(s1, ne2, sizeof(u64), cmp64); qsort(s2, n3, sizeof(u64), cmp64);
                    if (ne2 != n3 || memcmp(s1, s2, ne2 * sizeof(u64))) failMirror++;
                }
                for (int b = 0; b < ne2; b++) {
                    long f = ps_find(&HF, ex2[b]);
                    int c2 = f < 0 ? -2 : uf(HF.par, (int)f);
                    if (f < 0) bad_exit_not_path++;
                    for (int a = 0; a < ne; a++) {
                        nExitPairs++;
                        if (cf[a] != c2) { failKey++; fK++; }
                    }
                }
            }
        }
    }
    if (mode == 1 && (fP4 || fK))
        printf("FAILGRAPH %s mindeg=%d compsF=%ld prop4fail=%ld keyfail=%ld\n", g6, mind, ncomp, fP4, fK);
}

int main(int argc, char **argv) {
    int mode = argc > 1 ? atoi(argv[1]) : 0;
    char line[256];
    while (fgets(line, sizeof line, stdin)) {
        line[strcspn(line, "\r\n")] = 0;
        if (!line[0]) continue;
        do_graph(line, mode);
    }
    printf("graphs=%ld ordered_nonadjacent_pairs=%ld paths_in_Pe(with orientation role)=%ld exits=%ld (P,j)_pairs=%ld exit_pairs_checked=%ld\n",
           nG, nPairs, nPe, nExits, nPj, nExitPairs);
    printf("max_components_R(F)=%ld graphs_with_R(F)_disconnected=%ld\n", maxCompF, discF);
    printf("FAIL counts: prop4=%ld keylemma=%ld lemma3(no exit)=%ld exit_not_ham_path_of_F=%ld mirror=%ld remark=%ld Pprime_not_in_Pe=%ld\n",
           failProp4, failKey, failLemma3, bad_exit_not_path, failMirror, failRemark, failKeepE);
    long tot = failProp4 + failKey + failLemma3 + bad_exit_not_path + failMirror + failRemark + failKeepE;
    printf(mode == 0 ? (tot ? "RESULT: FAILURES FOUND\n" : "RESULT: ALL CHECKS PASSED\n") : "RESULT: (negative-control mode)\n");
    return mode == 0 && tot ? 1 : 0;
}
