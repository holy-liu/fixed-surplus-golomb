/* Independent one-sided check at b = 27. See Finite.md.
   Compile with a compiler supporting __uint128_t and __builtin_popcountll.
   Example: clang -O3 -mpopcnt -o twentyseven twentyseven.c
*/
extern int printf(const char *, ...);
typedef unsigned __int128 Word;
typedef unsigned long long Count;
enum { N = 92, B = 27, H = 15, M = 1 << H };
static const unsigned weight[H] = {
  950000, 897814, 822327, 728398, 624670, 522294, 421850, 331697,
  250100, 180975, 122259, 77786, 42906, 20488, 5124
};
static unsigned best[N+1][M], reward[M], target;
static Count leaves, solutions;

static int pop(Word w) {
  return __builtin_popcountll((Count) w) + __builtin_popcountll((Count) (w >> 64));
}

static void visit(unsigned k, Word w, unsigned score) {
  unsigned s = (unsigned) w % M;
  if (score + best[k][s] < target) return;
  if (k == 0) {
    ++leaves;
    int g = pop(w) - B;
    if (g < 1) return;
    for (unsigned j = 1; j < N; ++j)
      if (pop(w & (w >> j)) > g) return;
    ++solutions;
    return;
  }
  if (k > 1 && k < N) visit(k-1, w << 1, score);
  visit(k-1, (w << 1) + 1, score + reward[s]);
}

int main(void) {
  for (unsigned s = 0; s < M; ++s)
    for (unsigned i = 0; i < H; ++i)
      if (((s >> i) & 1) == 0) reward[s] += weight[i];
  target = B * reward[0];
  for (unsigned k = 1; k <= N; ++k)
    for (unsigned s = 0; s < M; ++s) {
      unsigned f = (2*s) % M;
      unsigned zero = best[k-1][f];
      unsigned one = reward[s] + best[k-1][f+1];
      best[k][s] = (k == 1 || k == N || one > zero) ? one : zero;
    }
  visit(N, 0, 0);
  printf("Surplus 27, target %u, maximum %u, candidates %llu, solutions %llu.\n",
         target, best[N][0], leaves, solutions);
  return !(best[N][0] == target + 42627 && leaves == 8247980 && solutions == 0);
}
