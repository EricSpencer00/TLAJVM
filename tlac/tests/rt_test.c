/* Runtime helpers against 128-bit reference arithmetic. */
#include "tlac_rt.h"
#include <stdio.h>
typedef __int128 wide;
static const int64_t E[] = {INT64_MIN, INT64_MIN + 1, INT64_MIN / 2, -4294967296, -13, -7, -3, -2, -1, 0,
                            1, 2, 3, 7, 12, 4294967296, INT64_MAX / 2, INT64_MAX - 1, INT64_MAX};
#define N ((int)(sizeof E / sizeof *E))
static int bad;
static void chk(const char *op, int64_t a, int64_t b, wide want, int64_t got, int ovf) {
  const int o = want > INT64_MAX || want < INT64_MIN;
  if (o != ovf || got != (o ? 0 : (int64_t)want)) {
    printf("%s(%lld,%lld) wrong\n", op, (long long)a, (long long)b);
    bad = 1;
  }
}
int main(void) {
  for (int i = 0; i < N; i++)
    for (int j = 0; j < N; j++) {
      const int64_t a = E[i], b = E[j];
      int o = 0; int64_t r = tlac_add(a, b, &o); chk("add", a, b, (wide)a + b, r, o);
      o = 0; r = tlac_sub(a, b, &o); chk("sub", a, b, (wide)a - b, r, o);
      o = 0; r = tlac_mul(a, b, &o); chk("mul", a, b, (wide)a * b, r, o);
      o = 1; (void)tlac_add(1, 1, &o); if (!o) bad = 1; /* sticky */
      if (b > 0) {
        const int64_t q = tlac_div(a, b), m = tlac_mod(a, b);
        if (m < 0 || m >= b || (wide)q * b + m != a) { printf("div/mod(%lld,%lld) wrong\n", (long long)a, (long long)b); bad = 1; }
      }
    }
  printf(bad ? "runtime: FAIL\n" : "runtime: ok\n");
  return bad;
}
