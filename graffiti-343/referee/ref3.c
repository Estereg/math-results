/* Referee 3: independent check of Theorem B and literal WOWII 343.
 * Generator: Beyer-Hedetniemi level sequences of ALL rooted trees (every free
 * tree occurs at least once; rooted count checked against OEIS A000081).
 * Free trees are singled out by "root is a centre (+ canonical tie-break)" and
 * counted against OEIS A000055.
 * gamma_t: 4-state tree DP, cross-checked by subset brute force for n <= BF.
 * usage: ref3 nmin nmax [bruteforce_max]
 */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#define MAXN 26
#define INF 1000
static int n, L[MAXN + 2], par[MAXN + 2], deg[MAXN + 2];
static int nch[MAXN + 2], ch[MAXN + 2][MAXN];

static const long long A000081[] = {0, 1, 1, 2, 4, 9, 20, 48, 115, 286, 719, 1842, 4766, 12486,
    32973, 87811, 235381, 634847, 1721159, 4688676, 12826228, 35221832, 97055181, 268282855};
static const long long A000055[] = {1, 1, 1, 1, 2, 3, 6, 11, 23, 47, 106, 235, 551, 1301, 3159,
    7741, 19320, 48629, 123867, 317955, 823065, 2144505, 5623756, 14828074};

static int imin(int a, int b) { return a < b ? a : b; }

/* f[v][a][d]: min |D cap subtree(v)| s.t. every proper descendant of v is totally
 * dominated, a = [v in D], d = [v has a child in D]. */
static int gt_dp(void) {
    static int f[MAXN + 2][2][2];
    for (int v = n; v >= 1; v--) {
        for (int a = 0; a < 2; a++) {
            int g0 = a, g1 = INF; /* g0: no child in D so far, g1: some child in D */
            for (int j = 0; j < nch[v]; j++) {
                int c = ch[v][j];
                /* child c in state (i,dd) is allowed iff dd==1 or a==1 */
                int out = f[c][0][1], in = f[c][1][1];
                if (a) { out = imin(out, f[c][0][0]); in = imin(in, f[c][1][0]); }
                int h0 = g0 + out;
                int h1 = imin(imin(g1 + out, g1 + in), g0 + in);
                g0 = h0 > INF ? INF : h0;
                g1 = h1 > INF ? INF : h1;
            }
            f[v][a][0] = g0; f[v][a][1] = g1;
        }
    }
    return imin(f[1][0][1], f[1][1][1]);
}

static int gt_brute(void) {
    unsigned nb[MAXN + 2]; unsigned full = (1u << n) - 1; int best = INF;
    for (int v = 1; v <= n; v++) nb[v] = 0;
    for (int v = 2; v <= n; v++) { nb[v] |= 1u << (par[v] - 1); nb[par[v]] |= 1u << (v - 1); }
    for (unsigned S = 1; S <= full; S++) {
        int pc = __builtin_popcount(S);
        if (pc >= best) continue;
        int ok = 1;
        for (int v = 1; v <= n && ok; v++) if (!(nb[v] & S)) ok = 0;
        if (ok) best = pc;
    }
    return best;
}

/* annihilation number from a degree multiset (counting sort), m = #edges */
static int annih(const int *d, long m) {
    int cnt[MAXN + 2]; memset(cnt, 0, sizeof cnt);
    for (int v = 1; v <= n; v++) cnt[d[v]]++;
    long s = 0; int k = 0;
    for (int x = 0; x <= n; x++)
        for (int j = 0; j < cnt[x]; j++) { if (s + x <= m) { s += x; k++; } else return k; }
    return k;
}

/* canonical code of the subtree of v, skipping child `skip` */
static int cmpstr(const void *a, const void *b) { return strcmp(*(char *const *)a, *(char *const *)b); }
static char *code(int v, int skip) {
    char *parts[MAXN]; int k = 0; size_t len = 3;
    for (int j = 0; j < nch[v]; j++) if (ch[v][j] != skip) { parts[k] = code(ch[v][j], 0); len += strlen(parts[k]); k++; }
    qsort(parts, k, sizeof(char *), cmpstr);
    char *s = malloc(len); char *p = s; *p++ = '(';
    for (int j = 0; j < k; j++) { size_t l = strlen(parts[j]); memcpy(p, parts[j], l); p += l; free(parts[j]); }
    *p++ = ')'; *p = 0; return s;
}

/* 1 iff this rooted tree is the chosen representative of its free tree */
static int is_free_rep(void) {
    int h[MAXN + 2], diam = 0;
    for (int v = n; v >= 1; v--) {
        int m1 = 0, m2 = 0;
        for (int j = 0; j < nch[v]; j++) { int x = h[ch[v][j]] + 1; if (x > m1) { m2 = m1; m1 = x; } else if (x > m2) m2 = x; }
        h[v] = m1; if (m1 + m2 > diam) diam = m1 + m2;
    }
    if (h[1] != (diam + 1) / 2) return 0;
    if (diam % 2 == 0) return 1;
    int b = 0;
    for (int j = 0; j < nch[1]; j++) if (h[ch[1][j]] + 1 == h[1]) b = ch[1][j];
    char *A = code(1, b), *B = code(b, 0);
    int r = strcmp(A, B) >= 0; free(A); free(B); return r;
}

int main(int argc, char **argv) {
    int nmin = atoi(argv[1]), nmax = atoi(argv[2]), bf = argc > 3 ? atoi(argv[3]) : 0;
    int bad = 0;
    for (n = nmin; n <= nmax; n++) {
        long long rooted = 0, freec = 0, failB = 0, fail343 = 0, fail343nohyp = 0, failFloor = 0, failA = 0,
                  failAle = 0, eqB = 0, eq343 = 0, exc = 0, excEq = 0, bfmis = 0, failStrong = 0, noD2 = 0;
        int minslackB = INF, minslack343 = INF;
        for (int i = 1; i <= n; i++) L[i] = i;
        for (;;) {
            /* build */
            int last[MAXN + 2];
            for (int v = 1; v <= n; v++) { nch[v] = 0; deg[v] = 0; }
            par[1] = 0;
            for (int v = 1; v <= n; v++) {
                if (v > 1) { par[v] = last[L[v] - 1]; ch[par[v]][nch[par[v]]++] = v; deg[v]++; deg[par[v]]++; }
                last[L[v]] = v;
            }
            rooted++;
            int rep = is_free_rep(); freec += rep;
            int g = gt_dp();
            if (n <= bf && g != gt_brute()) bfmis++;
            /* c2 = #deg-2 vertices - #edges between deg-2 vertices */
            int c2 = 0, n2 = 0, maxdeg = 0;
            for (int v = 1; v <= n; v++) { if (deg[v] == 2) { c2++; n2++; if (v > 1 && deg[par[v]] == 2) c2--; } if (deg[v] > maxdeg) maxdeg = deg[v]; }
            int ispath = (maxdeg <= 2);
            int dc[MAXN + 2];
            for (int v = 1; v <= n; v++) dc[v] = n - 1 - deg[v];
            long mc = (long)n * (n - 1) / 2 - (n - 1);
            int Ac = annih(dc, mc), At = annih(deg, n - 1);
            if (Ac < n / 2 || At < n / 2) failA++;
            if (Ac > At) failAle++;
            int excp = ispath && (n % 4 == 2);
            if (excp) { exc += rep; if (2 * g == n + 2) excEq += rep; if (2 * g > n + 2) failB++; if (c2 != 1) failB++; }
            else {
                if (2 * g > n + c2) failB++;
                if (2 * g == n + c2) eqB += rep;
                if (n + c2 - 2 * g < minslackB) minslackB = n + c2 - 2 * g;
            }
            if (g > n / 2 + (c2 + 1) / 2) failFloor++;
            int rhs = Ac + (c2 + 1) / 2;
            if (g > rhs) { fail343nohyp++; if (n2 > 0) fail343++; }
            if (n2 == 0) noD2 += rep;
            if (n2 > 0) { if (g == rhs) eq343 += rep; if (rhs - g < minslack343) minslack343 = rhs - g; }
            /* is the ceiling needed? would gamma_t <= A(Tbar) + floor(c2/2) fail? */
            if (g > Ac + c2 / 2) failStrong += rep;
            /* successor */
            int p = n; while (p >= 1 && L[p] <= 2) p--;
            if (p < 2) break;
            int q = p - 1; while (L[q] != L[p] - 1) q--;
            for (int i = p; i <= n; i++) L[i] = L[i - (p - q)];
        }
        int okc = (rooted == A000081[n]) && (freec == A000055[n]);
        printf("n=%d rooted=%lld(%s) free=%lld(%s) | failB=%lld fail343=%lld fail343_nohyp=%lld failFloorForm=%lld failA>=n/2=%lld A(Tbar)>A(T):%lld bruteMismatch=%lld | exceptional=%lld (2gt=n+2: %lld) eqB=%lld minslackB=%d eq343=%lld minslack343=%d noD2=%lld floorVersionFails=%lld\n",
               n, rooted, rooted == A000081[n] ? "ok" : "BAD", freec, freec == A000055[n] ? "ok" : "BAD",
               failB, fail343, fail343nohyp, failFloor, failA, failAle, bfmis, exc, excEq, eqB, minslackB, eq343, minslack343, noD2, failStrong);
        fflush(stdout);
        if (!okc || failB || fail343 || fail343nohyp || failFloor || failA || bfmis) bad = 1;
    }
    printf(bad ? "RESULT: FAILURE FOUND\n" : "RESULT: no failure\n");
    return bad;
}
