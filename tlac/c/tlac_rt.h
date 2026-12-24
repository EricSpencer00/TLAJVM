/* Runtime for tlac output. TRUSTED: these helpers implement the MiniC primitives of
 * Tlac/MiniC.lean by hand. They are tested (tests/rt_test.c), not proved. */
#ifndef TLAC_RT_H
#define TLAC_RT_H
#include <stdint.h>

typedef enum { TLAC_OK = 0, TLAC_NO = 1, TLAC_OVERFLOW = 2 } tlac_status;

/* Exact result, or 0 with the sticky flag raised. GCC and Clang builtins. */
static inline int64_t tlac_add(int64_t a, int64_t b, int *ovf) {
  int64_t r;
  if (__builtin_add_overflow(a, b, &r)) { *ovf = 1; return 0; }
  return r;
}
static inline int64_t tlac_sub(int64_t a, int64_t b, int *ovf) {
  int64_t r;
  if (__builtin_sub_overflow(a, b, &r)) { *ovf = 1; return 0; }
  return r;
}
static inline int64_t tlac_mul(int64_t a, int64_t b, int *ovf) {
  int64_t r;
  if (__builtin_mul_overflow(a, b, &r)) { *ovf = 1; return 0; }
  return r;
}
/* Floor division and modulus for k > 0, as in TLA+; C itself truncates towards zero. */
static inline int64_t tlac_mod(int64_t a, int64_t k) {
  const int64_t r = a % k;
  return r < 0 ? r + k : r;
}
static inline int64_t tlac_div(int64_t a, int64_t k) {
  const int64_t q = a / k;
  return a % k < 0 ? q - 1 : q;
}
#endif
