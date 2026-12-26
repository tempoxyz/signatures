/* Freestanding x86-64 ELF fixture compiling AWS-LC's mldsa-native sign/verify
 * arithmetic kernels directly from aws/aws-lc (crypto/fipsmodule/ml_dsa/mldsa/).
 */
#include <stdint.h>
#include <stddef.h>

/* Minimal definitions matching aws-lc/crypto/fipsmodule/ml_dsa/mldsa/{reduce.h,rounding.h} */
#define MLDSA_Q 8380417
#define MLD_QINV 58728449ULL

/* Exact body of mld_montgomery_reduce (aws-lc crypto/fipsmodule/ml_dsa/mldsa/reduce.h) */
static inline int32_t mld_montgomery_reduce(int64_t a) {
  const uint32_t a_reduced = (uint32_t)a;
  const uint32_t a_inverted = (uint32_t)((uint64_t)a_reduced * MLD_QINV);
  const int32_t t = (int32_t)a_inverted;
  int64_t r = a - (int64_t)t * MLDSA_Q;
  r = r >> 32;
  return (int32_t)r;
}

/* Exact body of mld_reduce32 (aws-lc crypto/fipsmodule/ml_dsa/mldsa/reduce.h) */
static inline int32_t mld_reduce32(int32_t a) {
  int32_t t = (a + (1 << 22)) >> 23;
  t = a - t * MLDSA_Q;
  return t;
}

/* 1. AWS-LC ML-DSA Cooley-Tukey NTT butterfly (sign & verify NTT) */
__attribute__((noinline))
int32_t awslc_mldsa_butterfly(int32_t u, int32_t v, int32_t zeta, int32_t out[2]) {
  int64_t prod = (int64_t)zeta * (int64_t)v;
  int32_t t = mld_montgomery_reduce(prod);
  int32_t hi = (int32_t)((uint32_t)u + (uint32_t)t);
  int32_t lo = (int32_t)((uint32_t)u - (uint32_t)t);
  out[0] = hi;
  out[1] = lo;
  return mld_reduce32(hi);
}

/* 2. AWS-LC ML-DSA-44 HighBits from mld_decompose (rounding.h, GAMMA2 = (Q-1)/88) */
__attribute__((noinline))
uint32_t awslc_mldsa_high_bits_44(uint32_t a) {
  uint32_t a1 = (a + 127u) >> 7;
  a1 = (a1 * 11275u + (1u << 23)) >> 24;
  a1 ^= (uint32_t)((int32_t)(43u - a1) >> 31) & a1;
  return a1;
}

/* 3. AWS-LC ML-DSA-65/87 HighBits from mld_decompose (rounding.h, GAMMA2 = (Q-1)/32) */
__attribute__((noinline))
uint32_t awslc_mldsa_high_bits_6587(uint32_t a) {
  uint32_t a1 = (a + 127u) >> 7;
  a1 = (a1 * 1025u + (1u << 21)) >> 22;
  a1 &= 15u;
  return a1;
}

void _start(void) {
  for (;;) {}
}
