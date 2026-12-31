/* Compute the first N-1 with B(N) >= b, in order of increasing N.
   Build with clang -O3 -mpopcnt spans.c -o spans on x86 with POPCNT.
   The default bound is 25 sites. Optional argument up to 63 sites.
   Cost is exponential. No floating point or table of known answers. */
extern int printf(const char *, ...);
extern int atoi(const char *);
extern int fflush(void *);

typedef unsigned long long Word;
static int pc(Word x) {return __builtin_popcountll(x);}

int main(int argc, char **argv) {
    int limit = argc == 2 ? atoi(argv[1]) : 25;
    if (limit < 2 || limit > 63) return 1;
    int record = 1;
    printf("b diameter g marks_mask_hex\n");
    printf("1 1 1 3\n");
    for (int n = 3; n <= limit; ++n) {
        int b = record + 1;
        if (n < 2*b-1) continue;
        Word stop = 1ULL << n;
        for (Word a=(stop>>1)+1; a<stop; a+=2) {
            /* New records use both endpoints. Start with lag one. */
            if (pc(a & ~(a>>1)) < b) continue;
            int g = pc(a)-b;
            if (g < 1) continue;
            int d = 2;
            for (; d<n-g; ++d)
                if (pc(a & (a>>d)) > g) break;
            if (d>=n-g) {
                printf("%d %d %d %llx\n", b, n-1, g, a);
                fflush(0);
                ++record;
                break;
            }
        }
    }
    printf("Complete through %d sites\n", limit);
    return 0;
}
