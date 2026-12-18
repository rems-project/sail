/****************************************************************************/
/*     Sail                                                                 */
/*                                                                          */
/*  Sail and the Sail architecture models here, comprising all files and    */
/*  directories except the ASL-derived Sail code in the aarch64 directory,  */
/*  are subject to the BSD two-clause licence below.                        */
/*                                                                          */
/*  The ASL derived parts of the ARMv8.3 specification in                   */
/*  aarch64/no_vector and aarch64/full are copyright ARM Ltd.               */
/*                                                                          */
/*  Copyright (c) 2013-2021                                                 */
/*    Kathyrn Gray                                                          */
/*    Shaked Flur                                                           */
/*    Stephen Kell                                                          */
/*    Gabriel Kerneis                                                       */
/*    Robert Norton-Wright                                                  */
/*    Christopher Pulte                                                     */
/*    Peter Sewell                                                          */
/*    Alasdair Armstrong                                                    */
/*    Brian Campbell                                                        */
/*    Thomas Bauereiss                                                      */
/*    Anthony Fox                                                           */
/*    Jon French                                                            */
/*    Dominic Mulligan                                                      */
/*    Stephen Kell                                                          */
/*    Mark Wassell                                                          */
/*    Alastair Reid (Arm Ltd)                                               */
/*                                                                          */
/*  All rights reserved.                                                    */
/*                                                                          */
/*  This work was partially supported by EPSRC grant EP/K008528/1 <a        */
/*  href="http://www.cl.cam.ac.uk/users/pes20/rems">REMS: Rigorous          */
/*  Engineering for Mainstream Systems</a>, an ARM iCASE award, EPSRC IAA   */
/*  KTF funding, and donations from Arm.  This project has received         */
/*  funding from the European Research Council (ERC) under the European     */
/*  Union’s Horizon 2020 research and innovation programme (grant           */
/*  agreement No 789108, ELVER).                                            */
/*                                                                          */
/*  This software was developed by SRI International and the University of  */
/*  Cambridge Computer Laboratory (Department of Computer Science and       */
/*  Technology) under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV")        */
/*  and FA8750-10-C-0237 ("CTSRD").                                         */
/*                                                                          */
/*  SPDX-License-Identifier: BSD-2-Clause                                   */
/****************************************************************************/

#ifndef SAIL_H
#define SAIL_H

#include <assert.h>
#include <inttypes.h>
#include <stdlib.h>
#include <stdio.h>
#include <stdbool.h>
#include <gmp.h>

#include <time.h>

#ifdef __cplusplus
extern "C" {
#endif

static inline void *sail_malloc(size_t size)
{
  return malloc(size);
}

static inline void sail_free(void *ptr)
{
  free(ptr);
}

#define sail_new(type) (type *)(sail_malloc(sizeof(type)))
#define sail_new_array(type, len) (type *)(sail_malloc((len) * sizeof(type)))

/*
 * Called by the RTS to initialise and clear any library state.
 */
void setup_library(void);
void cleanup_library(void);

/*
 * The Sail compiler expects functions to follow a specific naming
 * convention for allocation, deallocation, and (deep)-copying. These
 * macros implement this naming convention.
 */

/* Allocate a new instance of the type. */
#define CREATE(type) create_ ## type
/* Deallocate an instance of the type (it must be valid) and then
   allocate a new one. Equivalent to KILL(type); CREATE(type);
   except it can be more efficient because it is allowed to
   reuse allocations. */
#define RECREATE(type) recreate_ ## type
/* Allocate a new instance of the type and set its value to type2.
   Equivalent to CREATE(type1); CONVERT_OF(type1, type2); but
   it can be more efficient. */
#define CREATE_OF(type1, type2) create_ ## type1 ## _of_ ## type2
/* Equivalent to KILL(type1); CREATE(type1); CONVERT_OF(type1; type2);
   but more efficient. */
#define RECREATE_OF(type1, type2) recreate_ ## type1 ## _of_ ## type2
/* Set type1 = type2. Both must have already been CREATE()ed.
   The types can be different, and a conversion will be performed. */
#define CONVERT_OF(type1, type2) convert_ ## type1 ## _of_ ## type2
/* Like CONVERT_OF() but the types must be the same and it is just
   copied without any conversion. */
#define COPY(type) copy_ ## type
/* Deallocate an instance of the type. It is not safe to call KILL()
   on a value that has already been KILL()ed or has never been CREATE()ed. */
#define KILL(type) kill_ ## type
/* Set a value to the `undefined` Sail value (it can be anything).
   The instance must have been CREATE()ed. */
#define UNDEFINED(type) undefined_ ## type
/* Return true if two instances of the type are semantically equal
   (e.g. two strings are compared by values, not by their addresses). */
#define EQUAL(type) eq_ ## type

#define SAIL_BUILTIN_TYPE_IMPL(type, const_type)\
  void create_ ## type(type *);\
  void recreate_ ## type(type *);\
  void copy_ ## type(type *, const_type);\
  void kill_ ## type(type *);
#define SAIL_BUILTIN_TYPE(type) SAIL_BUILTIN_TYPE_IMPL(type, const type)
/* ***** Sail unit type ***** */

typedef int unit;

#define UNIT 0

unit UNDEFINED(unit)(const unit);
bool EQUAL(unit)(const unit, const unit);

unit skip(const unit);

/* ***** Sail booleans ***** */

/*
 * and_bool and or_bool are special-cased by the compiler to ensure
 * short-circuiting evaluation.
 */
#ifndef __cplusplus
static inline bool not(bool b)
{
     return !b;
}
#endif
bool EQUAL(bool)(const bool, const bool);
bool UNDEFINED(bool)(const unit);

/* ***** Sail strings ***** */

/*
 * Sail strings are just C strings.
 */
typedef char *sail_string;
typedef const char *const_sail_string;

SAIL_BUILTIN_TYPE_IMPL(sail_string, const_sail_string)


void undefined_string(sail_string *str, const unit u);

bool eq_string(const_sail_string, const_sail_string);
bool EQUAL(sail_string)(const_sail_string, const_sail_string);

void concat_str(sail_string *stro, const_sail_string str1, const_sail_string str2);
bool string_startswith(const_sail_string s, const_sail_string prefix);

/* ***** Sail integers ***** */

typedef int64_t mach_int;

bool EQUAL(mach_int)(const mach_int, const mach_int);

#if GMP_NUMB_BITS != 64
#error "The Sail runtime requires 64-bit GMP limbs without nails"
#endif

/*
 * With GCC and clang, use builtins. Otherwise use portable C. Define
 * SAIL_NO_BUILTINS to test the portable code.
 */
#if (defined(__GNUC__) || defined(__clang__)) && !defined(SAIL_NO_BUILTINS)
#define SAIL_HAVE_BUILTINS 1
#define SAIL_LIKELY(x) __builtin_expect(!!(x), 1)
#define SAIL_UNLIKELY(x) __builtin_expect(!!(x), 0)
#else
#define SAIL_LIKELY(x) (x)
#define SAIL_UNLIKELY(x) (x)
#endif

/*
 * 64-bit add, subtract and multiply that return true on overflow. The
 * portable add and subtract use unsigned arithmetic, which wraps without
 * undefined behaviour.
 */
static inline bool sail_add_overflow(const int64_t a, const int64_t b, int64_t *r)
{
#ifdef SAIL_HAVE_BUILTINS
  return __builtin_add_overflow(a, b, r);
#else
  const uint64_t s = (uint64_t)a + (uint64_t)b;
  *r = (int64_t)s;
  return (int64_t)((s ^ (uint64_t)a) & (s ^ (uint64_t)b)) < 0;
#endif
}

static inline bool sail_sub_overflow(const int64_t a, const int64_t b, int64_t *r)
{
#ifdef SAIL_HAVE_BUILTINS
  return __builtin_sub_overflow(a, b, r);
#else
  const uint64_t s = (uint64_t)a - (uint64_t)b;
  *r = (int64_t)s;
  return (int64_t)(((uint64_t)a ^ (uint64_t)b) & (s ^ (uint64_t)a)) < 0;
#endif
}

static inline bool sail_mul_overflow(const int64_t a, const int64_t b, int64_t *r)
{
#ifdef SAIL_HAVE_BUILTINS
  return __builtin_mul_overflow(a, b, r);
#else
  /* Values in [-2^31, 2^31) cannot overflow. */
  const uint64_t off = UINT64_C(1) << 31, lim = UINT64_C(1) << 32;
  if ((uint64_t)a + off >= lim || (uint64_t)b + off >= lim) {
    if (a != 0 && b != 0) {
      if ((a == -1 && b == INT64_MIN) || (b == -1 && a == INT64_MIN)) return true;
      if (a > 0 ? (b > 0 ? a > INT64_MAX / b : b < INT64_MIN / a) : (b > 0 ? a < INT64_MIN / b : b < INT64_MAX / a))
        return true;
    }
  }
  *r = a * b;
  return false;
#endif
}

/*
 * An arbitrary-precision integer.
 *
 * If big is NULL, the value is val. Otherwise the value is *big,
 * and it does not fit in an int64_t. Thus each value has exactly one
 * representation.
 *
 * A sail_int passed by value shares big with the original. Do not
 * keep it after the original changes.
 */
typedef struct {
  int64_t val;
  mpz_ptr big;
} sail_int;

/*
 * Get and put mpz_t values from big. These are out of line, as they
 * are only used on the slow path.
 */
mpz_ptr sail_mpz_alloc(void);
void sail_mpz_release(mpz_ptr z);

/*
 * Set rop from a GMP integer. rop and op must not share storage.
 */
void sail_int_set_mpz(sail_int *rop, const mpz_t op);

/*
 * Set rop (initialized by the caller) to the value of op.
 */
void sail_int_get_mpz(mpz_t rop, const sail_int op);

/*
 * A read-only GMP view of a sail_int, which needs no allocation.
 * The view is valid while both the view object and op are valid.
 *
 * Code outside Sail can use SAIL_HAVE_MPZ_VIEW to find this runtime
 * representation, and use sail_int_view and sail_lbits_view to read values.
 */
#define SAIL_HAVE_MPZ_VIEW 1

typedef struct {
  mpz_t z;
  mp_limb_t limb;
} sail_mpz_view;

static inline mpz_srcptr sail_int_view(sail_mpz_view *v, const sail_int op)
{
  if (op.big) return op.big;
  uint64_t mag = op.val < 0 ? -(uint64_t)op.val : (uint64_t)op.val;
  v->limb = mag;
  return mpz_roinit_n(v->z, &v->limb, op.val < 0 ? -1 : (op.val == 0 ? 0 : 1));
}

static inline void sail_int_set_small(sail_int *rop, const int64_t op)
{
  if (SAIL_UNLIKELY(rop->big != NULL)) {
    sail_mpz_release(rop->big);
    rop->big = NULL;
  }
  rop->val = op;
}

/*
 * Same as mpz_get_ui: the low 64 bits of the absolute value.
 */
static inline uint64_t sail_int_get_ui(const sail_int op)
{
  if (SAIL_LIKELY(op.big == NULL)) {
    return op.val < 0 ? -(uint64_t)op.val : (uint64_t)op.val;
  }
  return mpz_get_ui(op.big);
}

#define SAIL_INT_FUNCTION(fname, rtype, ...) void fname(rtype*, __VA_ARGS__)

static inline void CREATE(sail_int)(sail_int *rop)
{
  rop->val = 0;
  rop->big = NULL;
}

static inline void RECREATE(sail_int)(sail_int *rop)
{
  sail_int_set_small(rop, 0);
}

static inline void KILL(sail_int)(sail_int *rop)
{
  if (SAIL_UNLIKELY(rop->big != NULL)) sail_mpz_release(rop->big);
}

void sail_int_copy_slow(sail_int *rop, const sail_int op);

static inline void COPY(sail_int)(sail_int *rop, const sail_int op)
{
  if (SAIL_LIKELY(op.big == NULL)) {
    sail_int_set_small(rop, op.val);
  } else {
    sail_int_copy_slow(rop, op);
  }
}

static inline void CREATE_OF(sail_int, mach_int)(sail_int *rop, const mach_int op)
{
  rop->val = op;
  rop->big = NULL;
}

static inline void RECREATE_OF(sail_int, mach_int)(sail_int *rop, const mach_int op)
{
  sail_int_set_small(rop, op);
}

static inline void CONVERT_OF(sail_int, mach_int)(sail_int *rop, const mach_int op)
{
  sail_int_set_small(rop, op);
}

/* Same as mpz_get_si when the value does not fit. */
static inline mach_int CONVERT_OF(mach_int, sail_int)(const sail_int op)
{
  if (SAIL_LIKELY(op.big == NULL)) return op.val;
  return mpz_get_si(op.big);
}

static inline mach_int CREATE_OF(mach_int, sail_int)(const sail_int op)
{
  if (SAIL_LIKELY(op.big == NULL)) return op.val;
  return (mach_int)mpz_get_ui(op.big);
}

void CREATE_OF(sail_int, sail_string)(sail_int *, const_sail_string);
void RECREATE_OF(sail_int, sail_string)(sail_int *, const_sail_string);
void CONVERT_OF(sail_int, sail_string)(sail_int *, const_sail_string);

void dec_str(sail_string *str, const sail_int n);
void hex_str(sail_string *str, const sail_int n);
void hex_str_upper(sail_string *str, const sail_int n);

/*
 * Comparison operators for integers
 */
int sail_int_cmp_slow(const sail_int, const sail_int);

static inline int sail_int_cmp(const sail_int op1, const sail_int op2)
{
  if (SAIL_LIKELY(op1.big == NULL && op2.big == NULL)) {
    return (op1.val > op2.val) - (op1.val < op2.val);
  }
  return sail_int_cmp_slow(op1, op2);
}

static inline bool eq_int(const sail_int op1, const sail_int op2)
{
  if (SAIL_LIKELY(op1.big == NULL && op2.big == NULL)) return op1.val == op2.val;
  return sail_int_cmp_slow(op1, op2) == 0;
}

static inline bool EQUAL(sail_int)(const sail_int op1, const sail_int op2)
{
  return eq_int(op1, op2);
}

static inline bool lt(const sail_int op1, const sail_int op2)
{
  return sail_int_cmp(op1, op2) < 0;
}

static inline bool gt(const sail_int op1, const sail_int op2)
{
  return sail_int_cmp(op1, op2) > 0;
}

static inline bool lteq(const sail_int op1, const sail_int op2)
{
  return sail_int_cmp(op1, op2) <= 0;
}

static inline bool gteq(const sail_int op1, const sail_int op2)
{
  return sail_int_cmp(op1, op2) >= 0;
}

/*
 * Left and right shift for integers
 */
mach_int shl_mach_int(const mach_int, const mach_int);
mach_int shr_mach_int(const mach_int, const mach_int);
SAIL_INT_FUNCTION(shl_int, sail_int, const sail_int, const sail_int);
SAIL_INT_FUNCTION(shr_int, sail_int, const sail_int, const sail_int);

/*
 * undefined_int and undefined_range can't use the UNDEFINED(TYPE)
 * macro, because they're slightly magical. They take extra parameters
 * to ensure that no undefined int can violate any type-guaranteed
 * constraints.
 */
SAIL_INT_FUNCTION(undefined_int, sail_int, const int);
SAIL_INT_FUNCTION(undefined_nat, sail_int, const unit);
SAIL_INT_FUNCTION(undefined_range, sail_int, const sail_int, const sail_int);

/*
 * Arithmetic operations in integers. We include functions for both
 * truncating towards zero, and rounding towards -infinity (floor) as
 * fdiv/fmod and tdiv/tmod respectively.
 */
SAIL_INT_FUNCTION(add_int_slow, sail_int, const sail_int, const sail_int);
SAIL_INT_FUNCTION(sub_int_slow, sail_int, const sail_int, const sail_int);
SAIL_INT_FUNCTION(mult_int_slow, sail_int, const sail_int, const sail_int);

static inline void add_int(sail_int *rop, const sail_int op1, const sail_int op2)
{
  int64_t r;
  if (SAIL_LIKELY(op1.big == NULL && op2.big == NULL && !sail_add_overflow(op1.val, op2.val, &r))) {
    sail_int_set_small(rop, r);
  } else {
    add_int_slow(rop, op1, op2);
  }
}

static inline void sub_int(sail_int *rop, const sail_int op1, const sail_int op2)
{
  int64_t r;
  if (SAIL_LIKELY(op1.big == NULL && op2.big == NULL && !sail_sub_overflow(op1.val, op2.val, &r))) {
    sail_int_set_small(rop, r);
  } else {
    sub_int_slow(rop, op1, op2);
  }
}

static inline void sub_nat(sail_int *rop, const sail_int op1, const sail_int op2)
{
  sub_int(rop, op1, op2);
  if (rop->big == NULL ? rop->val < 0 : mpz_sgn(rop->big) < 0) {
    sail_int_set_small(rop, 0);
  }
}

static inline void mult_int(sail_int *rop, const sail_int op1, const sail_int op2)
{
  int64_t r;
  if (SAIL_LIKELY(op1.big == NULL && op2.big == NULL && !sail_mul_overflow(op1.val, op2.val, &r))) {
    sail_int_set_small(rop, r);
  } else {
    mult_int_slow(rop, op1, op2);
  }
}

SAIL_INT_FUNCTION(ediv_int, sail_int, const sail_int, const sail_int);
SAIL_INT_FUNCTION(emod_int, sail_int, const sail_int, const sail_int);
SAIL_INT_FUNCTION(tdiv_int, sail_int, const sail_int, const sail_int);
SAIL_INT_FUNCTION(tmod_int_slow, sail_int, const sail_int, const sail_int);

static inline void tmod_int(sail_int *rop, const sail_int op1, const sail_int op2)
{
  if (SAIL_LIKELY(op1.big == NULL && op2.big == NULL && op2.val > 0)) {
    sail_int_set_small(rop, op1.val % op2.val);
  } else {
    tmod_int_slow(rop, op1, op2);
  }
}
SAIL_INT_FUNCTION(fdiv_int, sail_int, const sail_int, const sail_int);
SAIL_INT_FUNCTION(fmod_int, sail_int, const sail_int, const sail_int);

static inline void max_int(sail_int *rop, const sail_int op1, const sail_int op2)
{
  COPY(sail_int)(rop, lt(op1, op2) ? op2 : op1);
}

static inline void min_int(sail_int *rop, const sail_int op1, const sail_int op2)
{
  COPY(sail_int)(rop, gt(op1, op2) ? op2 : op1);
}

SAIL_INT_FUNCTION(neg_int, sail_int, const sail_int);
SAIL_INT_FUNCTION(abs_int, sail_int, const sail_int);

SAIL_INT_FUNCTION(pow_int, sail_int, const sail_int, const sail_int);

SAIL_INT_FUNCTION(pow2, sail_int, const sail_int);

void make_the_value(sail_int *, const sail_int);
void size_itself_int(sail_int *, const sail_int);

/* ***** Sail bitvectors ***** */

typedef uint64_t fbits;

bool eq_bit(const fbits a, const fbits b);

static inline bool bit_to_bool(const fbits a)
{
  return (bool) a;
}

bool EQUAL(fbits)(const fbits, const fbits);
bool EQUAL(ref_fbits)(const fbits*, const fbits*);

typedef struct {
  uint64_t len;
  uint64_t bits;
} sbits;

/*
 * A bitvector of any length.
 *
 * If len <= 64, the bits are in word, and the bits above len are zero.
 * Otherwise the bits are in *big, which is in the range [0, 2^len).
 *
 * An lbits passed by value shares big with the original. Do not keep
 * it after the original changes.
 */
typedef struct {
  mp_bitcnt_t len;
  union {
    uint64_t word;
    mpz_ptr big;
  };
} lbits;

// For backwards compatibility
typedef uint64_t mach_bits;
typedef lbits sail_bits;

static inline uint64_t sail_mask64(const uint64_t len)
{
  return len >= 64 ? UINT64_MAX : (UINT64_C(1) << len) - 1;
}

/*
 * Set rop to the low len bits of op. rop and op must not share storage.
 */
void sail_lbits_set_mpz(lbits *rop, const mp_bitcnt_t len, const mpz_t op);

/*
 * Set rop (initialized by the caller) to the value of op.
 */
void sail_lbits_get_mpz(mpz_t rop, const lbits op);

static inline mpz_srcptr sail_lbits_view(sail_mpz_view *v, const lbits op)
{
  if (op.len > 64) return op.big;
  v->limb = op.word;
  return mpz_roinit_n(v->z, &v->limb, op.word != 0);
}

/* Set rop to a value with len <= 64, where op has no bits above len. */
static inline void sail_lbits_set_small(lbits *rop, const uint64_t len, const uint64_t op)
{
  if (SAIL_UNLIKELY(rop->len > 64)) sail_mpz_release(rop->big);
  rop->len = len;
  rop->word = op;
}

/* Set rop to the zero-extended value op, with any length. */
void sail_lbits_set_u64_slow(lbits *rop, const uint64_t len, const uint64_t op);

static inline void sail_lbits_set_u64(lbits *rop, const uint64_t len, const uint64_t op)
{
  if (SAIL_LIKELY(len <= 64)) {
    sail_lbits_set_small(rop, len, op & sail_mask64(len));
  } else {
    sail_lbits_set_u64_slow(rop, len, op);
  }
}

static inline uint64_t sail_lbits_low64(const lbits op)
{
  if (SAIL_LIKELY(op.len <= 64)) return op.word;
  return mpz_getlimbn(op.big, 0);
}

static inline void CREATE(lbits)(lbits *rop)
{
  rop->len = 0;
  rop->word = 0;
}

static inline void RECREATE(lbits)(lbits *rop)
{
  sail_lbits_set_small(rop, 0, 0);
}

static inline void KILL(lbits)(lbits *rop)
{
  if (SAIL_UNLIKELY(rop->len > 64)) sail_mpz_release(rop->big);
}

void sail_lbits_copy_slow(lbits *rop, const lbits op);

static inline void COPY(lbits)(lbits *rop, const lbits op)
{
  if (SAIL_LIKELY(op.len <= 64)) {
    sail_lbits_set_small(rop, op.len, op.word);
  } else {
    sail_lbits_copy_slow(rop, op);
  }
}

static inline void CREATE_OF(lbits, fbits)(lbits *rop, const fbits op, const uint64_t len, const bool direction)
{
  CREATE(lbits)(rop);
  sail_lbits_set_u64(rop, len, op);
}

static inline void RECREATE_OF(lbits, fbits)(lbits *rop, const fbits op, const uint64_t len, const bool direction)
{
  sail_lbits_set_u64(rop, len, op);
}

static inline void CREATE_OF(lbits, sbits)(lbits *rop, const sbits op, const bool direction)
{
  CREATE(lbits)(rop);
  sail_lbits_set_u64(rop, op.len, op.bits);
}

static inline void RECREATE_OF(lbits, sbits)(lbits *rop, const sbits op, const bool direction)
{
  sail_lbits_set_u64(rop, op.len, op.bits);
}

static inline sbits CREATE_OF(sbits, lbits)(const lbits op, const bool direction)
{
  sbits rop;
  rop.bits = sail_lbits_low64(op);
  rop.len = op.len;
  return rop;
}

static inline fbits CREATE_OF(fbits, lbits)(const lbits op, const bool direction)
{
  return sail_lbits_low64(op);
}

static inline sbits CREATE_OF(sbits, fbits)(const fbits op, const uint64_t len, const bool direction)
{
  sbits rop;
  rop.bits = op;
  rop.len = len;
  return rop;
}

/* Bitvector conversions */

static inline fbits CONVERT_OF(fbits, lbits)(const lbits op, const bool direction)
{
  return sail_lbits_low64(op);
}

static inline fbits CONVERT_OF(fbits, sbits)(const sbits op, const bool direction)
{
  return op.bits;
}

static inline void CONVERT_OF(lbits, fbits)(lbits *rop, const fbits op, const uint64_t len, const bool direction)
{
  sail_lbits_set_u64(rop, len, op);
}

static inline void CONVERT_OF(lbits, sbits)(lbits *rop, const sbits op, const bool direction)
{
  sail_lbits_set_u64(rop, op.len, op.bits);
}

static inline sbits CONVERT_OF(sbits, fbits)(const fbits op, const uint64_t len, const bool direction)
{
  sbits rop;
  rop.len = len;
  rop.bits = op;
  return rop;
}

static inline sbits CONVERT_OF(sbits, lbits)(const lbits op, const bool direction)
{
  sbits rop;
  rop.len = op.len;
  rop.bits = sail_lbits_low64(op);
  return rop;
}

void UNDEFINED(lbits)(lbits *, const sail_int len);
fbits UNDEFINED(fbits)(const unit);

sbits undefined_sbits(void);

/*
 * Wrapper around >> operator to avoid UB when shift amount is greater
 * than or equal to 64.
 */
fbits safe_rshift(const fbits, const fbits);

/*
 * Used internally to construct large bitvector literals.
 */
void append_64(lbits *rop, const lbits op, const fbits chunk);

void add_bits(lbits *rop, const lbits op1, const lbits op2);
void sub_bits(lbits *rop, const lbits op1, const lbits op2);

void add_bits_int_slow(lbits *rop, const lbits op1, const sail_int op2);

static inline void add_bits_int(lbits *rop, const lbits op1, const sail_int op2)
{
  if (SAIL_LIKELY(op1.len <= 64 && op2.big == NULL)) {
    sail_lbits_set_small(rop, op1.len, (op1.word + (uint64_t)op2.val) & sail_mask64(op1.len));
  } else {
    add_bits_int_slow(rop, op1, op2);
  }
}
void sub_bits_int_slow(lbits *rop, const lbits op1, const sail_int op2);

static inline void sub_bits_int(lbits *rop, const lbits op1, const sail_int op2)
{
  if (SAIL_LIKELY(op1.len <= 64 && op2.big == NULL)) {
    sail_lbits_set_small(rop, op1.len, (op1.word - (uint64_t)op2.val) & sail_mask64(op1.len));
  } else {
    sub_bits_int_slow(rop, op1, op2);
  }
}

/* Add or subtract a 64-bit integer to a bitvector of at most 64 bits, modulo 2^len. */
static inline fbits sail_add_fbits_int(const fbits op1, const mach_int op2, const uint64_t len)
{
  return (op1 + (uint64_t)op2) & sail_mask64(len);
}

static inline fbits sail_sub_fbits_int(const fbits op1, const mach_int op2, const uint64_t len)
{
  return (op1 - (uint64_t)op2) & sail_mask64(len);
}

static inline sbits sail_add_sbits_int(const sbits op1, const mach_int op2)
{
  sbits rop = {op1.len, (op1.bits + (uint64_t)op2) & sail_mask64(op1.len)};
  return rop;
}

static inline sbits sail_sub_sbits_int(const sbits op1, const mach_int op2)
{
  sbits rop = {op1.len, (op1.bits - (uint64_t)op2) & sail_mask64(op1.len)};
  return rop;
}

void and_bits(lbits *rop, const lbits op1, const lbits op2);
void or_bits(lbits *rop, const lbits op1, const lbits op2);
void xor_bits(lbits *rop, const lbits op1, const lbits op2);
void not_bits_slow(lbits *rop, const lbits op);

static inline void not_bits(lbits *rop, const lbits op)
{
  if (SAIL_LIKELY(op.len <= 64)) {
    sail_lbits_set_small(rop, op.len, ~op.word & sail_mask64(op.len));
  } else {
    not_bits_slow(rop, op);
  }
}

void mults_vec(lbits *rop, const lbits op1, const lbits op2);
void mult_vec(lbits *rop, const lbits op1, const lbits op2);

void zeros_slow(lbits *rop, const sail_int op);

static inline void zeros(lbits *rop, const sail_int op)
{
  if (SAIL_LIKELY(op.big == NULL && (uint64_t)op.val <= 64)) {
    sail_lbits_set_small(rop, (uint64_t)op.val, 0);
  } else {
    zeros_slow(rop, op);
  }
}

void zero_extend_slow(lbits *rop, const lbits op, const sail_int len);

static inline void zero_extend(lbits *rop, const lbits op, const sail_int len)
{
  if (SAIL_LIKELY(len.big == NULL && (uint64_t)len.val <= 64 && op.len <= (uint64_t)len.val)) {
    sail_lbits_set_small(rop, (uint64_t)len.val, op.word);
  } else {
    zero_extend_slow(rop, op, len);
  }
}
fbits fast_zero_extend(const sbits op, const uint64_t n);
void sign_extend_slow(lbits *rop, const lbits op, const sail_int len);

static inline void sign_extend(lbits *rop, const lbits op, const sail_int len)
{
  if (SAIL_LIKELY(len.big == NULL && (uint64_t)len.val <= 64 && op.len > 0 && op.len <= (uint64_t)len.val)) {
    uint64_t w = op.word;
    if (op.len < 64 && (w >> (op.len - 1)) & 1) w |= sail_mask64((uint64_t)len.val) & ~sail_mask64(op.len);
    sail_lbits_set_small(rop, (uint64_t)len.val, w);
  } else {
    sign_extend_slow(rop, op, len);
  }
}
fbits fast_sign_extend(const fbits op, const uint64_t n, const uint64_t m);
fbits fast_sign_extend2(const sbits op, const uint64_t m);

void length_lbits(sail_int *rop, const lbits op);
void count_leading_zeros(sail_int *rop, const lbits op);
void count_trailing_zeros(sail_int *rop, const lbits op);

bool eq_bits_slow(const lbits op1, const lbits op2);

static inline bool eq_bits(const lbits op1, const lbits op2)
{
  assert(op1.len == op2.len);
  if (SAIL_LIKELY(op1.len <= 64 && op2.len <= 64)) return op1.word == op2.word;
  return eq_bits_slow(op1, op2);
}

static inline bool EQUAL(lbits)(const lbits op1, const lbits op2)
{
  return eq_bits(op1, op2);
}

static inline bool EQUAL(ref_lbits)(const lbits *op1, const lbits *op2)
{
  return eq_bits(*op1, *op2);
}

static inline bool neq_bits(const lbits op1, const lbits op2)
{
  return !eq_bits(op1, op2);
}

void vector_subrange_lbits_slow(lbits *rop,
                           const lbits op,
                           const sail_int n_mpz,
                           const sail_int m_mpz);

static inline void vector_subrange_lbits(lbits *rop, const lbits op, const sail_int n_mpz, const sail_int m_mpz)
{
  uint64_t n = (uint64_t)n_mpz.val, m = (uint64_t)m_mpz.val;
  if (SAIL_LIKELY(op.len <= 64 && n_mpz.big == NULL && m_mpz.big == NULL && m <= n && n < 64)) {
    uint64_t len = n - m + 1;
    sail_lbits_set_small(rop, len, (op.word >> m) & sail_mask64(len));
  } else {
    vector_subrange_lbits_slow(rop, op, n_mpz, m_mpz);
  }
}

void vector_subrange_inc_lbits(lbits *rop,
			       const lbits op,
			       const sail_int n_mpz,
			       const sail_int m_mpz);

void sail_truncate_slow(lbits *rop, const lbits op, const sail_int len);

static inline void sail_truncate(lbits *rop, const lbits op, const sail_int len)
{
  if (SAIL_LIKELY(op.len <= 64 && len.big == NULL && (uint64_t)len.val <= op.len)) {
    sail_lbits_set_small(rop, (uint64_t)len.val, op.word & sail_mask64((uint64_t)len.val));
  } else {
    sail_truncate_slow(rop, op, len);
  }
}
void sail_truncateLSB_slow(lbits *rop, const lbits op, const sail_int len);

static inline void sail_truncateLSB(lbits *rop, const lbits op, const sail_int len)
{
  if (SAIL_LIKELY(op.len <= 64 && len.big == NULL && len.val > 0 && (uint64_t)len.val <= op.len)) {
    uint64_t rlen = (uint64_t)len.val;
    sail_lbits_set_small(rop, rlen, (op.word >> (op.len - rlen)) & sail_mask64(rlen));
  } else {
    sail_truncateLSB_slow(rop, op, len);
  }
}

fbits bitvector_access(const lbits op, const sail_int n_mpz);
fbits bitvector_access_inc(const lbits op, const sail_int n_mpz);

fbits update_fbits(const fbits op, const uint64_t n, const fbits bit);

void sail_unsigned_slow(sail_int *rop, const lbits op);

static inline void sail_unsigned(sail_int *rop, const lbits op)
{
  if (SAIL_LIKELY(op.len <= 64 && op.word <= (uint64_t)INT64_MAX)) {
    sail_int_set_small(rop, (int64_t)op.word);
  } else {
    sail_unsigned_slow(rop, op);
  }
}

static inline mach_int fast_min_int(const mach_int op1, const mach_int op2)
{
  return op1 < op2 ? op1 : op2;
}

static inline mach_int fast_max_int(const mach_int op1, const mach_int op2)
{
  return op1 > op2 ? op1 : op2;
}

/* Extend a bitvector of at most 64 bits to len bits, where len <= 64. */
static inline sbits sail_zero_extend_fbits_sbits(const fbits op, const mach_int len)
{
  sbits rop = {(uint64_t)len, op};
  return rop;
}

static inline sbits sail_zero_extend_sbits_sbits(const sbits op, const mach_int len)
{
  sbits rop = {(uint64_t)len, op.bits};
  return rop;
}

static inline sbits sail_sign_extend_fbits_sbits(const fbits op, const mach_int op_len, const mach_int len)
{
  sbits rop = {(uint64_t)len, 0};
  if (op_len > 0) {
    unsigned sh = 64 - (unsigned)op_len;
    rop.bits = (uint64_t)((int64_t)(op << sh) >> sh);
    if (len < 64) rop.bits &= (UINT64_C(1) << len) - 1;
  }
  return rop;
}

static inline sbits sail_sign_extend_sbits_sbits(const sbits op, const mach_int len)
{
  return sail_sign_extend_fbits_sbits(op.bits, (mach_int)op.len, len);
}

void sail_unsigned_u64_slow(sail_int *rop, const uint64_t op);

static inline void sail_unsigned_fbits(sail_int *rop, const fbits op)
{
  if (SAIL_LIKELY(op <= (uint64_t)INT64_MAX)) {
    sail_int_set_small(rop, (int64_t)op);
  } else {
    sail_unsigned_u64_slow(rop, op);
  }
}

static inline void sail_unsigned_sbits(sail_int *rop, const sbits op)
{
  sail_unsigned_fbits(rop, op.bits);
}

/*
 * 128-bit machine integers, for integer ranges that do not fit in 64 bits
 * but fit in 128 bits, for example unsigned(bits(64)) * 4. The type range
 * makes sure that the values fit. The C backend uses these only with the
 * --c-int128 option, for C compilers that have __int128.
 */
#ifdef __SIZEOF_INT128__
/* __extension__ stops -pedantic warnings, because __int128 is not ISO C. */
__extension__ typedef __int128 mach_int128;
__extension__ typedef unsigned __int128 mach_uint128;

static inline bool EQUAL(mach_int128)(const mach_int128 op1, const mach_int128 op2)
{
  return op1 == op2;
}

static inline mach_int128 CONVERT_OF(mach_int128, mach_int)(const mach_int op)
{
  return op;
}

static inline mach_int CONVERT_OF(mach_int, mach_int128)(const mach_int128 op)
{
  return (mach_int)op;
}

void sail_int_set_i128_slow(sail_int *rop, const mach_int128 op);
mach_int128 sail_int_get_i128_slow(const sail_int op);

static inline void CONVERT_OF(sail_int, mach_int128)(sail_int *rop, const mach_int128 op)
{
  if (SAIL_LIKELY(op >= INT64_MIN && op <= INT64_MAX)) {
    sail_int_set_small(rop, (int64_t)op);
  } else {
    sail_int_set_i128_slow(rop, op);
  }
}

static inline void CREATE_OF(sail_int, mach_int128)(sail_int *rop, const mach_int128 op)
{
  rop->val = 0;
  rop->big = NULL;
  CONVERT_OF(sail_int, mach_int128)(rop, op);
}

static inline void RECREATE_OF(sail_int, mach_int128)(sail_int *rop, const mach_int128 op)
{
  CONVERT_OF(sail_int, mach_int128)(rop, op);
}

static inline mach_int128 CONVERT_OF(mach_int128, sail_int)(const sail_int op)
{
  if (SAIL_LIKELY(op.big == NULL)) return op.val;
  return sail_int_get_i128_slow(op);
}

static inline mach_int128 add_int128(const mach_int128 op1, const mach_int128 op2)
{
  return op1 + op2;
}

static inline mach_int128 sub_int128(const mach_int128 op1, const mach_int128 op2)
{
  return op1 - op2;
}

static inline mach_int128 mult_int128(const mach_int128 op1, const mach_int128 op2)
{
  return op1 * op2;
}

static inline mach_int128 sail_unsigned128_fbits(const uint64_t op)
{
  return (mach_int128)op;
}

static inline mach_int128 sail_unsigned128_sbits(const sbits op)
{
  return (mach_int128)op.bits;
}

mach_int128 tmod_int128_int_slow(const mach_int128 op1, const sail_int op2);

/* Truncating remainder of a 128-bit integer by an arbitrary-precision integer. */
static inline mach_int128 tmod_int128_int(const mach_int128 op1, const sail_int op2)
{
  if (SAIL_LIKELY(op2.big == NULL && op2.val > 0 && op1 >= 0 && op1 <= (mach_int128)UINT64_MAX)) {
    /* A 64-bit remainder is much faster than a 128-bit one. */
    return (mach_int128)((uint64_t)op1 % (uint64_t)op2.val);
  }
  /* INT128_MIN % -1 is undefined, so negative divisors use the slow path. */
  if (op2.big == NULL && op2.val > 0) return op1 % op2.val;
  return tmod_int128_int_slow(op1, op2);
}
#endif

void sail_signed(sail_int *rop, const lbits op);

mach_int fast_signed(const fbits, const uint64_t);
mach_int fast_unsigned(const fbits);

void append(lbits *rop, const lbits op1, const lbits op2);

sbits append_sf(const sbits, const fbits, const uint64_t);
sbits append_fs(const fbits, const uint64_t, const sbits);
sbits append_ss(const sbits, const sbits);

void replicate_bits(lbits *rop, const lbits op1, const sail_int op2);
fbits fast_replicate_bits(const fbits shift, const fbits v, const mach_int times);

void get_slice_int_slow(lbits *rop, const sail_int len_mpz, const sail_int n, const sail_int start_mpz);

static inline void get_slice_int(lbits *rop, const sail_int len_mpz, const sail_int n, const sail_int start_mpz)
{
  if (SAIL_LIKELY(len_mpz.big == NULL && (uint64_t)len_mpz.val <= 64 && n.big == NULL && start_mpz.big == NULL
                  && (uint64_t)start_mpz.val < 64)) {
    uint64_t len = (uint64_t)len_mpz.val;
    sail_lbits_set_small(rop, len, (uint64_t)(n.val >> start_mpz.val) & sail_mask64(len));
  } else {
    get_slice_int_slow(rop, len_mpz, n, start_mpz);
  }
}

void set_slice_int(sail_int *rop,
		   const sail_int len_mpz,
		   const sail_int n,
		   const sail_int start_mpz,
		   const lbits slice);

void update_lbits(lbits *rop, const lbits op, const sail_int n_mpz, const uint64_t bit);
void update_lbits_inc(lbits *rop, const lbits op, const sail_int n_mpz, const uint64_t bit);

void vector_update_subrange_lbits(lbits *rop,
                                  const lbits op,
                                  const sail_int n_mpz,
                                  const sail_int m_mpz,
                                  const lbits slice);

void vector_update_subrange_inc_lbits(lbits *rop,
				      const lbits op,
				      const sail_int n_mpz,
				      const sail_int m_mpz,
				      const lbits slice);

fbits fast_update_subrange(const fbits op,
			   const mach_int n,
			   const mach_int m,
			   const fbits slice);

void slice_slow(lbits *rop, const lbits op, const sail_int start_mpz, const sail_int len_mpz);

static inline void slice(lbits *rop, const lbits op, const sail_int start_mpz, const sail_int len_mpz)
{
  uint64_t start = (uint64_t)start_mpz.val, len = (uint64_t)len_mpz.val;
  if (SAIL_LIKELY(op.len <= 64 && start_mpz.big == NULL && len_mpz.big == NULL && start < 64 && len <= 64
                  && start + len <= op.len)) {
    sail_lbits_set_small(rop, len, (op.word >> start) & sail_mask64(len));
  } else {
    slice_slow(rop, op, start_mpz, len_mpz);
  }
}
void slice_inc(lbits *rop, const lbits op, const sail_int start_mpz, const sail_int len_mpz);

sbits sslice(const fbits op, const mach_int start, const mach_int len);

void set_slice(lbits *rop,
	       const sail_int len_mpz,
	       const sail_int slen_mpz,
	       const lbits op,
	       const sail_int start_mpz,
	       const lbits slice);

void shift_bits_left(lbits *rop, const lbits op1, const lbits op2);
void shift_bits_right(lbits *rop, const lbits op1, const lbits op2);
void shift_bits_right_arith(lbits *rop, const lbits op1, const lbits op2);

void shiftl(lbits *rop, const lbits op1, const sail_int op2);
void shiftr(lbits *rop, const lbits op1, const sail_int op2);
void arith_shiftr(lbits *rop, const lbits op1, const sail_int op2);

void reverse_endianness(lbits*, lbits);

/*
 * Set the bits of op that are in mask << start to slice << start.
 * slice must have no bits outside mask.
 */
static inline sbits sbits_set_slice(const sbits op, const uint64_t start, const uint64_t mask, const fbits slice)
{
  sbits rop;
  rop.len = op.len;
  rop.bits = (op.bits & ~(mask << start)) | (slice << start);
  return rop;
}

bool eq_sbits(const sbits op1, const sbits op2);
bool neq_sbits(const sbits op1, const sbits op2);
sbits not_sbits(const sbits op);
sbits xor_sbits(const sbits op1, const sbits op2);
sbits or_sbits(const sbits op1, const sbits op2);
sbits and_sbits(const sbits op1, const sbits op2);
sbits add_sbits(const sbits op1, const sbits op2);
sbits sub_sbits(const sbits op1, const sbits op2);

/* ***** Sail reals ***** */

typedef mpq_t real;

SAIL_BUILTIN_TYPE(real)

void CREATE_OF(real, sail_string)(real *rop, const_sail_string op);
void CONVERT_OF(real, sail_string)(real *rop, const_sail_string op);

void UNDEFINED(real)(real *rop, unit u);

void neg_real(real *rop, const real op);

void mult_real(real *rop, const real op1, const real op2);
void sub_real(real *rop, const real op1, const real op2);
void add_real(real *rop, const real op1, const real op2);
void div_real(real *rop, const real op1, const real op2);

void sqrt_real(real *rop, const real op);
void abs_real(real *rop, const real op);

void round_up(sail_int *rop, const real op);
void round_down(sail_int *rop, const real op);

void to_real(real *rop, const sail_int op);
void frac_to_real(real *rop, const sail_int num, const sail_int den);

bool EQUAL(real)(const real op1, const real op2);

bool lt_real(const real op1, const real op2);
bool gt_real(const real op1, const real op2);
bool lteq_real(const real op1, const real op2);
bool gteq_real(const real op1, const real op2);

void real_power(real *rop, const real base, const sail_int exp);

unit print_real(const_sail_string, const real);
unit prerr_real(const_sail_string, const real);

void random_real(real *rop, unit);

/* ***** String utilities ***** */

void string_length(sail_int *len, const_sail_string s);
void string_drop(sail_string *dst, const_sail_string s, sail_int len);
void string_take(sail_string *dst, const_sail_string s, sail_int len);


/* ***** Printing ***** */

void string_of_int(sail_string *str, const sail_int i);
void string_of_lbits(sail_string *str, const lbits op);
void string_of_fbits(sail_string *str, const fbits op);
void decimal_string_of_lbits(sail_string *str, const lbits op);
void decimal_string_of_fbits(sail_string *str, const fbits op);

/* ***** Mapping support ***** */

void parse_dec_bits(lbits *res, const sail_int n, const char *dec);

bool valid_dec_bits(const sail_int n, const char *dec);

void parse_hex_bits(lbits *stro, const sail_int n, const_sail_string str);

bool valid_hex_bits(const sail_int n, const_sail_string str);

/*
 * Utility function not callable from Sail!
 */
void fprint_bits(const_sail_string pre,
		 const lbits op,
		 const_sail_string post,
		 FILE *stream);

unit print_bits(const_sail_string str, const lbits op);
unit prerr_bits(const_sail_string str, const lbits op);

unit print(const_sail_string str);
unit print_endline(const_sail_string str);

unit prerr(const_sail_string str);
unit prerr_endline(const_sail_string str);

unit print_int(const_sail_string str, const sail_int op);
unit fast_print_int(const_sail_string str, const int64_t op);
unit prerr_int(const_sail_string str, const sail_int op);

unit sail_putchar(const sail_int op);

/* ***** Misc ***** */

void get_time_ns(sail_int*, const unit);

/* ***** ARM optimisations ***** */

void arm_align(lbits *, const lbits, const sail_int);

#ifdef __cplusplus
}
#endif

#endif
