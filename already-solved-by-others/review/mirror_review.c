/* Hostile brute force for A400778, written from the OEIS definition only.
 *
 * Usage: mirror_review n k   -> prints "n k T_ray T_gf2"
 *
 * Cells (i,j), 0<=i<n rows, 0<=j<k columns. Each cell holds four diagonal segments
 * joining midpoints of adjacent sides: 0=(top,right) 1=(right,bottom) 2=(bottom,left) 3=(left,top).
 * At an interior side with a mirror, or at the border, the two segments of the same cell that meet
 * there are joined (reflection). At an interior side without a mirror the ray goes straight on:
 *   vertical side between (i,j) and (i,j+1): seg0 of left cell continues as seg2 of right cell,
 *                                           seg1 of left cell continues as seg3 of right cell;
 *   horizontal side between (i,j) and (i+1,j): seg1 of upper continues as seg3 of lower,
 *                                             seg2 of upper continues as seg0 of lower.
 * (Same-cell pairs at a side: right side {0,1}, bottom {1,2}, left {2,3}, top {3,0}.)
 * T_ray = number of placements whose segments form a single component (one closed curve).
 *
 * T_gf2 uses a second characterisation, not the curve: the dot graph H with an edge between
 * neighbouring dots iff there is NO mirror on the side between them; count H whose reduced
 * Laplacian is invertible over GF(2) (odd number of spanning trees). Computed only if nk <= 63.
 */
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>

static int par[4 * 64];
static int find(int x) { while (par[x] != x) { par[x] = par[par[x]]; x = par[x]; } return x; }
static int comps;
static void uni(int a, int b) { a = find(a); b = find(b); if (a != b) { par[a] = b; comps--; } }

int main(int argc, char **argv) {
    int n = atoi(argv[1]), k = atoi(argv[2]);
    int nv = n * (k - 1), nh = (n - 1) * k, E = nv + nh;
    if (E > 34) { fprintf(stderr, "too large\n"); return 1; }
    uint64_t cnt_ray = 0, cnt_gf2 = 0;
#define S(i, j, s) (4 * ((i) * k + (j)) + (s))
    for (uint64_t m = 0; m < (1ULL << E); m++) {
        int N = 4 * n * k;
        for (int x = 0; x < N; x++) par[x] = x;
        comps = N;
        /* border reflections */
        for (int i = 0; i < n; i++) {
            uni(S(i, 0, 2), S(i, 0, 3));         /* left border */
            uni(S(i, k - 1, 0), S(i, k - 1, 1)); /* right border */
        }
        for (int j = 0; j < k; j++) {
            uni(S(0, j, 3), S(0, j, 0));         /* top border */
            uni(S(n - 1, j, 1), S(n - 1, j, 2)); /* bottom border */
        }
        int e = 0;
        for (int i = 0; i < n; i++)
            for (int j = 0; j + 1 < k; j++, e++) {
                if (m >> e & 1) { uni(S(i, j, 0), S(i, j, 1)); uni(S(i, j + 1, 2), S(i, j + 1, 3)); }
                else { uni(S(i, j, 0), S(i, j + 1, 2)); uni(S(i, j, 1), S(i, j + 1, 3)); }
            }
        for (int i = 0; i + 1 < n; i++)
            for (int j = 0; j < k; j++, e++) {
                if (m >> e & 1) { uni(S(i, j, 1), S(i, j, 2)); uni(S(i + 1, j, 3), S(i + 1, j, 0)); }
                else { uni(S(i, j, 1), S(i + 1, j, 3)); uni(S(i, j, 2), S(i + 1, j, 0)); }
            }
        if (comps == 1) cnt_ray++;
        /* GF(2) reduced Laplacian of H (edges where there is no mirror), delete vertex 0 */
        int V = n * k;
        if (V <= 64) {
            uint64_t row[64] = {0};
            e = 0;
            for (int i = 0; i < n; i++)
                for (int j = 0; j + 1 < k; j++, e++)
                    if (!(m >> e & 1)) {
                        int a = i * k + j, b = a + 1;
                        row[a] ^= 1ULL << a; row[b] ^= 1ULL << b; row[a] ^= 1ULL << b; row[b] ^= 1ULL << a;
                    }
            for (int i = 0; i + 1 < n; i++)
                for (int j = 0; j < k; j++, e++)
                    if (!(m >> e & 1)) {
                        int a = i * k + j, b = a + k;
                        row[a] ^= 1ULL << a; row[b] ^= 1ULL << b; row[a] ^= 1ULL << b; row[b] ^= 1ULL << a;
                    }
            /* drop row/col 0 */
            int r = 0, ok = 1;
            uint64_t M[64];
            for (int a = 1; a < V; a++) M[a - 1] = row[a] >> 1;
            int dim = V - 1;
            for (int c = 0; c < dim && ok; c++) {
                int p = -1;
                for (int a = r; a < dim; a++) if (M[a] >> c & 1) { p = a; break; }
                if (p < 0) { ok = 0; break; }
                uint64_t t = M[p]; M[p] = M[r]; M[r] = t;
                for (int a = 0; a < dim; a++) if (a != r && (M[a] >> c & 1)) M[a] ^= M[r];
                r++;
            }
            if (ok) cnt_gf2++;
        }
    }
    printf("%d %d %llu %llu\n", n, k, (unsigned long long)cnt_ray, (unsigned long long)cnt_gf2);
    return 0;
}
