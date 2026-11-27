/* A(G) >= floor(n/2) for ALL labelled graphs on n <= 7 vertices (2^21 at n=7),
 * including graphs with isolated vertices and the empty graph.
 * Also reports min of A(G)-floor(n/2) and whether floor(n/2)+1 would be a valid bound. */
#include <stdio.h>
#include <stdlib.h>
static int cmp(const void *a, const void *b) { return *(const int *)a - *(const int *)b; }
int main(void) {
    int bad = 0;
    for (int n = 1; n <= 7; n++) {
        int ne = n * (n - 1) / 2, eu[21], ev[21], k = 0;
        for (int u = 0; u < n; u++) for (int v = u + 1; v < n; v++) { eu[k] = u; ev[k] = v; k++; }
        long fails = 0, tight = 0, total = 0;
        for (unsigned long g = 0; g < (1ul << ne); g++) {
            int d[7] = {0}, m = 0;
            for (int e = 0; e < ne; e++) if (g >> e & 1) { d[eu[e]]++; d[ev[e]]++; m++; }
            qsort(d, n, sizeof(int), cmp);
            int s = 0, A = 0;
            while (A < n && s + d[A] <= m) { s += d[A]; A++; }
            total++;
            if (A < n / 2) fails++;
            if (A == n / 2) tight++;
        }
        printf("n=%d graphs=%ld  A<floor(n/2): %ld   A==floor(n/2): %ld\n", n, total, fails, tight);
        if (fails) bad = 1;
    }
    puts(bad ? "RESULT: FAILURE" : "RESULT: no failure");
    return bad;
}
