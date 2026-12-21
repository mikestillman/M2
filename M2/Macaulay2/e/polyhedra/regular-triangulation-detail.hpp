// Copyright 2026.  The Macaulay2 authors.

#ifndef _polyhedra_regular_triangulation_detail_hpp_
#define _polyhedra_regular_triangulation_detail_hpp_

// Code shared by the two regular triangulation algorithms
// (regular-triangulation.cpp: the subset algorithm;
// regular-triangulation-incremental.cpp: the incremental algorithm): exact
// integer arithmetic, the input checks, and the choice of arithmetic.  Not
// part of the engine interface.
//
// The computations are templates over an arithmetic policy Arith, which
// provides:
//   Arith::Value                      the integer type
//   Arith::Buffer                     owns n Values (initialized to 0,
//                                     cleared on destruction), movable, not
//                                     copyable; Buffer(n), operator[](i),
//                                     data(), size()
//   set_si(x, int64_t a)              x = a
//   set(x, a)                         x = a
//   neg(x, a)                         x = -a
//   mul(x, a, b)                      x = a*b
//   addmul(x, a, b)                   x += a*b
//   fmms(x, a, b, c, d)               x = a*b - c*d
//   divexact(x, a, b)                 x = a/b         (b divides a)
//   sgn(a)                            -1, 0, 1
//   swap(a, b)                        exchange the values
// Results go to the first argument, as in FLINT.

#include <flint/flint.h>  // for slong, ulong
#include <flint/fmpz.h>   // for fmpz, and fmpz arithmetic

#include <cstddef>  // for size_t
#include <cstdint>  // for int64_t, uint64_t
#include <utility>  // for std::swap, std::exchange
#include <vector>   // for std::vector

#include "exceptions.hpp"                       // for exc::engine_error, exc::overflow_exception
#include "polyhedra/regular-triangulation.hpp"  // for RegularTriangulationArithmetic

namespace M2::polyhedra::detail {

#ifdef __SIZEOF_INT128__
struct Int128Arithmetic
{
  using Value = __int128;

  class Buffer
  {
   public:
    explicit Buffer(size_t n = 0) : mData(n, 0) {}
    Value& operator[](size_t i) { return mData[i]; }
    const Value& operator[](size_t i) const { return mData[i]; }
    Value* data() { return mData.data(); }
    size_t size() const { return mData.size(); }

   private:
    std::vector<Value> mData;
  };

  static void set_si(Value& x, int64_t a) { x = a; }
  static void set(Value& x, const Value& a) { x = a; }
  static void neg(Value& x, const Value& a) { x = -a; }
  static void mul(Value& x, const Value& a, const Value& b) { x = a * b; }
  static void addmul(Value& x, const Value& a, const Value& b) { x += a * b; }
  static void fmms(Value& x,
                   const Value& a,
                   const Value& b,
                   const Value& c,
                   const Value& d)
  {
    x = a * b - c * d;
  }
  static void divexact(Value& x, const Value& a, const Value& b) { x = a / b; }
  static int sgn(const Value& a) { return (a > 0) - (a < 0); }
  static void swap(Value& a, Value& b) { std::swap(a, b); }
};
#endif

struct FmpzArithmetic
{
  using Value = fmpz;

  class Buffer
  {
   public:
    explicit Buffer(size_t n = 0) : mData(n == 0 ? nullptr : new fmpz[n]), mSize(n)
    {
      for (size_t i = 0; i < mSize; i++) fmpz_init(&mData[i]);
    }
    ~Buffer() { release(); }
    Buffer(const Buffer&) = delete;
    Buffer& operator=(const Buffer&) = delete;
    Buffer(Buffer&& other) noexcept
        : mData(std::exchange(other.mData, nullptr)),
          mSize(std::exchange(other.mSize, 0))
    {
    }
    Buffer& operator=(Buffer&& other) noexcept
    {
      if (this != &other)
        {
          release();
          mData = std::exchange(other.mData, nullptr);
          mSize = std::exchange(other.mSize, 0);
        }
      return *this;
    }
    Value& operator[](size_t i) { return mData[i]; }
    const Value& operator[](size_t i) const { return mData[i]; }
    Value* data() { return mData; }
    size_t size() const { return mSize; }

   private:
    void release()
    {
      for (size_t i = 0; i < mSize; i++) fmpz_clear(&mData[i]);
      delete[] mData;
    }
    fmpz* mData;
    size_t mSize;
  };

  static void set_si(Value& x, int64_t a)
  {
    if constexpr (sizeof(slong) >= sizeof(int64_t))
      fmpz_set_si(&x, static_cast<slong>(a));
    else
      {
        // slong is 32 bits: build |a| from two 32-bit halves
        const uint64_t u = a < 0 ? 0 - static_cast<uint64_t>(a)
                                 : static_cast<uint64_t>(a);
        fmpz_set_ui(&x, static_cast<ulong>(u >> 32));
        fmpz_mul_2exp(&x, &x, 32);
        fmpz_add_ui(&x, &x, static_cast<ulong>(u & 0xffffffffu));
        if (a < 0) fmpz_neg(&x, &x);
      }
  }
  static void set(Value& x, const Value& a) { fmpz_set(&x, &a); }
  static void neg(Value& x, const Value& a) { fmpz_neg(&x, &a); }
  static void mul(Value& x, const Value& a, const Value& b)
  {
    fmpz_mul(&x, &a, &b);
  }
  static void addmul(Value& x, const Value& a, const Value& b)
  {
    fmpz_addmul(&x, &a, &b);
  }
  static void fmms(Value& x,
                   const Value& a,
                   const Value& b,
                   const Value& c,
                   const Value& d)
  {
    fmpz_fmms(&x, &a, &b, &c, &d);
  }
  static void divexact(Value& x, const Value& a, const Value& b)
  {
    fmpz_divexact(&x, &a, &b);
  }
  static int sgn(const Value& a) { return fmpz_sgn(&a); }
  static void swap(Value& a, Value& b) { fmpz_swap(&a, &b); }
};

// det = determinant of the m x m matrix a (row-major), by fraction-free
// (Bareiss) elimination with row pivoting.  a is overwritten; tmp is used as
// scratch; one must be 1.  Every intermediate entry is a minor of the input,
// and every product formed is a product of two minors (this is what the
// __int128 bound relies on).  m >= 1.
template <typename Arith>
void bareissDet(typename Arith::Value& det,
                typename Arith::Value* a,
                int m,
                typename Arith::Value& tmp,
                const typename Arith::Value& one)
{
  using Value = typename Arith::Value;
  bool negate = false;
  const Value* prev = &one;
  for (int k = 0; k < m - 1; k++)
    {
      if (Arith::sgn(a[k * m + k]) == 0)
        {
          int i = k + 1;
          while (i < m and Arith::sgn(a[i * m + k]) == 0) i++;
          if (i == m)
            {
              Arith::set_si(det, int64_t{0});
              return;
            }
          for (int j = k; j < m; j++) Arith::swap(a[k * m + j], a[i * m + j]);
          negate = not negate;
        }
      // Row k and column k are not changed in this step, and rows < k are
      // not changed (or swapped) after it: so piv, a[i*m+k] and *prev stay
      // valid while row i is updated.
      const Value& piv = a[k * m + k];
      for (int i = k + 1; i < m; i++)
        for (int j = k + 1; j < m; j++)
          {
            Arith::fmms(tmp, a[i * m + j], piv, a[i * m + k], a[k * m + j]);
            Arith::divexact(a[i * m + j], tmp, *prev);
          }
      prev = &piv;
    }
  if (negate)
    Arith::neg(det, a[m * m - 1]);
  else
    Arith::set(det, a[m * m - 1]);
}

// Whether all values computed by either algorithm fit comfortably in
// __int128 (see regular-triangulation.cpp for the bound).
bool fitsInt128Bound(int r,
                     int n,
                     const std::vector<int64_t>& V,
                     const std::vector<int64_t>& H);

// Throws exc::engine_error if the sizes are inconsistent, r < 1, n < r,
// k < 0, or two columns of V are equal.  (Rank V < r is detected by the
// algorithms.)
void checkRegularTriangulationInput(int r,
                                    int n,
                                    const std::vector<int64_t>& V,
                                    int k,
                                    const std::vector<int64_t>& H);

// Checks the input, then runs Computation<Arith>(r, n, V, k, H).compute()
// with the arithmetic Arith chosen by arith, as described in
// regular-triangulation.hpp.
template <template <typename> class Computation>
std::vector<std::vector<int>> runRegularTriangulation(
    int r,
    int n,
    const std::vector<int64_t>& V,
    int k,
    const std::vector<int64_t>& H,
    RegularTriangulationArithmetic arith)
{
  checkRegularTriangulationInput(r, n, V, k, H);
  if (arith == RegularTriangulationArithmetic::Fmpz)
    return Computation<FmpzArithmetic>(r, n, V, k, H).compute();
#ifdef __SIZEOF_INT128__
  if (fitsInt128Bound(r, n, V, H))
    return Computation<Int128Arithmetic>(r, n, V, k, H).compute();
  if (arith == RegularTriangulationArithmetic::Int128)
    throw exc::overflow_exception(
        "regularTriangulation: entries too large for 128-bit arithmetic");
#else
  if (arith == RegularTriangulationArithmetic::Int128)
    throw exc::engine_error(
        "regularTriangulation: __int128 is not available");
#endif
  return Computation<FmpzArithmetic>(r, n, V, k, H).compute();
}

}  // namespace M2::polyhedra::detail

#endif
