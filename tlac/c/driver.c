/* Generic test driver. Compile with -DTLAC_META='"Spec_meta.h"'.
 *   driver vec < states     one state per line (T_NVARS integers); for each, print the predicate
 *                           results and the outcome of every action applied to a copy
 *   driver trace SEED N [STATE]   run N pseudo-random action calls from Spec_init(), or from STATE */
#include TLAC_META
#include <inttypes.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

static void show(T_state *s) {
  for (int i = 0; i < T_NVARS; i++) printf(" %" PRId64, *T_field(s, i));
}

static int vec(void) {
  for (;;) {
    T_state s;
    memset(&s, 0, sizeof s);
    for (int i = 0; i < T_NVARS; i++) {
      int64_t z;
      if (scanf("%" SCNd64, &z) != 1) return i == 0 ? 0 : 2;
      *T_field(&s, i) = z;
    }
    printf("S");
    show(&s);
    printf("\nI %d", (int)T_is_init(&s));
    for (int i = 0; i < T_NINVS; i++) printf(" %d", (int)T_check(&s, i));
    printf("\n");
    for (int a = 0; a < T_NACTS; a++) {
      T_state t = s;
      const tlac_status r = T_step(&t, a);
      printf("%s %d", T_act_names[a], (int)r);
      show(&t);
      printf("\n");
    }
  }
}

static int trace(uint64_t x, long n, char **start) {
  T_state s;
  memset(&s, 0x5a, sizeof s); /* init must not depend on prior contents */
  if (T_init(&s) != TLAC_OK) return 3;
  for (int i = 0; start && i < T_NVARS; i++) *T_field(&s, i) = strtoll(start[i], 0, 10);
  if (T_is_init(&s) != TLAC_OK) return 4;
  printf("Init 0");
  show(&s);
  printf("\n");
  x = x * 2 + 1;
  for (long k = 0; k < n; k++) {
    x ^= x >> 12; x ^= x << 25; x ^= x >> 27; /* xorshift64* */
    const int a = (int)(((x * UINT64_C(2685821657736338717)) >> 33) % T_NACTS);
    const tlac_status r = T_step(&s, a);
    printf("%s %d", T_act_names[a], (int)r);
    show(&s);
    printf("\n");
  }
  return 0;
}

int main(int argc, char **argv) {
  if (argc == 2 && !strcmp(argv[1], "vec")) return vec();
  if ((argc == 4 || argc == 4 + T_NVARS) && !strcmp(argv[1], "trace"))
    return trace(strtoull(argv[2], 0, 10), atol(argv[3]), argc == 4 ? 0 : argv + 4);
  fprintf(stderr, "usage: driver vec | driver trace SEED N [STATE]\n");
  return 64;
}
