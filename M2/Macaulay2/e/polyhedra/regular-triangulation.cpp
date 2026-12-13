// Copyright 2026.  The Macaulay2 authors.

#include "polyhedra/regular-triangulation.hpp"

#include <flint/flint.h>  // for slong, ulong
#include <flint/fmpz.h>   // for fmpz, and fmpz arithmetic

#include <cmath>    // for std::log2, std::fabs
#include <cstddef>  // for size_t
#include <string>   // for std::string, std::to_string
#include <utility>  // for std::swap
#include <vector>   // for std::vector

#include "exceptions.hpp"                       // for exc::engine_error, exc::overflow_exception
#include "interrupted.hpp"                      // for system_interrupted
#include "matrices/matrix.hpp"                  // for Matrix (n_rows, n_cols)
#include "polyhedra/zz-matrix-conversions.hpp"  // for toInt64RowMajor, columnsToMatrix

namespace M2::polyhedra {

namespace {

////////////////////////////////////////////////////////////////////////
// Exact integer arithmetic.
//
// The computation below is a template over an arithmetic policy Arith,
// which provides:
//   Arith::Value                      the integer type
//   Arith::Buffer                     owns n Values (initialized to 0,
//                                     cleared on destruction), not copyable;
//                                     Buffer(n), operator[](i), data()
//   set(x, int64_t a)                 x = a
//   set(x, a)                         x = a
//   neg(x, a)                         x = -a
//   mul(x, a, b)                      x = a*b
//   addmul(x, a, b)                   x += a*b
//   fmms(x, a, b, c, d)               x = a*b - c*d
//   divexact(x, a, b)                 x = a/b         (b divides a)
//   sgn(a)                            -1, 0, 1
//   swap(a, b)                        exchange the values
// Results go to the first argument, as in FLINT.
////////////////////////////////////////////////////////////////////////

#ifdef __SIZEOF_INT128__
struct Int128Arithmetic
{
  using Value = __int128;

  class Buffer
  {
   public:
    explicit Buffer(size_t n) : mData(n, 0) {}
    Value& operator[](size_t i) { return mData[i]; }
    const Value& operator[](size_t i) const { return mData[i]; }
    Value* data() { return mData.data(); }

   private:
    std::vector<Value> mData;
  };

  static void set(Value& x, int64_t a) { x = a; }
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
    explicit Buffer(size_t n) : mData(new fmpz[n]), mSize(n)
    {
      for (size_t i = 0; i < mSize; i++) fmpz_init(&mData[i]);
    }
    ~Buffer()
    {
      for (size_t i = 0; i < mSize; i++) fmpz_clear(&mData[i]);
      delete[] mData;
    }
    Buffer(const Buffer&) = delete;
    Buffer& operator=(const Buffer&) = delete;
    Value& operator[](size_t i) { return mData[i]; }
    const Value& operator[](size_t i) const { return mData[i]; }
    Value* data() { return mData; }

   private:
    fmpz* mData;
    size_t mSize;
  };

  static void set(Value& x, int64_t a)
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

////////////////////////////////////////////////////////////////////////
// The computation (see regular-triangulation.tex for the notation)
////////////////////////////////////////////////////////////////////////

template <typename Arith>
class RegularTriangulationComputation
{
  using Value = typename Arith::Value;
  using Buffer = typename Arith::Buffer;

 public:
  RegularTriangulationComputation(int r,
                                  int n,
                                  const std::vector<int64_t>& V,
                                  int k,
                                  const std::vector<int64_t>& H)
      : mR(r),
        mN(n),
        mK(k),
        mV(static_cast<size_t>(r) * n),
        mH(static_cast<size_t>(k) * n),
        mY(static_cast<size_t>(k) * (r + 1)),
        mYComputed(k, false),
        mScratch(static_cast<size_t>(r) * r),
        mTemps(NUM_TEMPS)
  {
    for (size_t i = 0; i < V.size(); i++) Arith::set(mV[i], V[i]);
    for (size_t i = 0; i < H.size(); i++) Arith::set(mH[i], H[i]);
    Arith::set(mTemps[ONE], int64_t{1});
  }

  std::vector<std::vector<int>> compute()
  {
    std::vector<std::vector<int>> cells;
    bool someBasis = false;
    std::vector<int> S(mR);
    for (int i = 0; i < mR; i++) S[i] = i;
    std::vector<bool> inS(mN, false);
    for (unsigned long count = 0;; count++)
      {
        // there may be very many subsets: allow interruption (the first
        // subset is checked too, which the unit tests rely on)
        if (count % 1024 == 0 and system_interrupted())
          throw exc::engine_error("regularTriangulation: interrupted");
        for (int s : S) inS[s] = true;
        if (setSubset(S))
          {
            someBasis = true;
            bool isCell = true;
            for (int q = 0; q < mN and isCell; q++)
              if (not inS[q] and not isAbove(q)) isCell = false;
            if (isCell) cells.push_back(S);
          }
        for (int s : S) inS[s] = false;
        // next r-subset in lexicographic order
        int i = mR - 1;
        while (i >= 0 and S[i] == mN - mR + i) i--;
        if (i < 0) break;
        S[i]++;
        for (int j = i + 1; j < mR; j++) S[j] = S[j - 1] + 1;
      }
    if (not someBasis)
      throw exc::engine_error(
          "regularTriangulation: the vectors do not span ZZ^r (rank < r)");
    return cells;
  }

 private:
  // indices into mTemps
  enum { ONE, D, VAL, TMP, NUM_TEMPS };

  const Value& v(int i, int j) const { return mV[static_cast<size_t>(i) * mN + j]; }
  const Value& h(int l, int j) const { return mH[static_cast<size_t>(l) * mN + j]; }

  // det = determinant of the m x m matrix mScratch (row-major), by
  // fraction-free (Bareiss) elimination with row pivoting.  mScratch is
  // overwritten; mTemps[TMP] is used.  Every intermediate entry is a minor of
  // the input, and every product formed is a product of two minors (this is
  // what the __int128 bound relies on).
  void bareissDet(Value& det)
  {
    const int m = mR;
    Value* a = mScratch.data();
    Value& tmp = mTemps[TMP];
    bool negate = false;
    const Value* prev = &mTemps[ONE];
    for (int k = 0; k < m - 1; k++)
      {
        if (Arith::sgn(a[k * m + k]) == 0)
          {
            int i = k + 1;
            while (i < m and Arith::sgn(a[i * m + k]) == 0) i++;
            if (i == m)
              {
                Arith::set(det, int64_t{0});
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

  // Sets the current subset and computes D_S.  Returns D_S != 0.
  bool setSubset(const std::vector<int>& S)
  {
    mS = &S;
    for (int i = 0; i < mR; i++)
      for (int c = 0; c < mR; c++) Arith::set(mScratch[i * mR + c], v(i, S[c]));
    bareissDet(mTemps[D]);
    for (int l = 0; l < mK; l++) mYComputed[l] = false;
    return Arith::sgn(mTemps[D]) != 0;
  }

  // y_S(H_l): cofactors of the last column of the (r+1) x (r+1) matrix with
  // columns (v_s, H_{l,s}), s in S, then (x, x_r).  So that
  //   det = sum_i y_i x_i.
  // y_i = (-1)^(i+r) * det(A with row i deleted), where A is the (r+1) x r
  // matrix with columns (v_s, H_{l,s}); y_r = D_S.
  const Value* y(int l)
  {
    Value* Y = &mY[static_cast<size_t>(l) * (mR + 1)];
    if (mYComputed[l]) return Y;
    const std::vector<int>& S = *mS;
    for (int del = 0; del < mR; del++)  // delete row del of A (a V row)
      {
        int row = 0;
        for (int i = 0; i <= mR; i++)
          {
            if (i == del) continue;
            for (int c = 0; c < mR; c++)
              Arith::set(mScratch[row * mR + c], i < mR ? v(i, S[c]) : h(l, S[c]));
            row++;
          }
        bareissDet(Y[del]);
        if ((del + mR) % 2 != 0) Arith::neg(Y[del], Y[del]);
      }
    Arith::set(Y[mR], mTemps[D]);
    mYComputed[l] = true;
    return Y;
  }

  // C = C_s(q) = det(v_S with column c (the position of s in S) replaced by
  // v_q)
  void cramer(Value& C, int c, int q)
  {
    const std::vector<int>& S = *mS;
    for (int i = 0; i < mR; i++)
      for (int cc = 0; cc < mR; cc++)
        Arith::set(mScratch[i * mR + cc], v(i, cc == c ? q : S[cc]));
    bareissDet(C);
  }

  // f_{S,q}(eps) > 0 for small eps > 0?  (q not in S, D_S != 0)
  bool isAbove(int q)
  {
    const int sD = Arith::sgn(mTemps[D]);
    Value& val = mTemps[VAL];
    // the height levels: D_S * a_l = det M_{S,q}(H_l) = <y_S(H_l), (v_q, H_{l,q})>
    for (int l = 0; l < mK; l++)
      {
        const Value* Y = y(l);
        Arith::mul(val, Y[mR], h(l, q));
        for (int i = 0; i < mR; i++) Arith::addmul(val, Y[i], v(i, q));
        const int s = Arith::sgn(val);
        if (s != 0) return sD * s > 0;
      }
    // the index level: the indices of S u {q} in increasing order.  The
    // coefficient for q is 1 (so q is above if it comes first); for s in S
    // it is -lambda_s(q) = -C_s(q)/D_S.
    const std::vector<int>& S = *mS;
    for (int c = 0; c < mR and S[c] < q; c++)
      {
        cramer(val, c, q);
        const int s = Arith::sgn(val);
        if (s != 0) return sD * s < 0;
      }
    return true;
  }

  const int mR, mN, mK;
  Buffer mV;  // r x n, row-major
  Buffer mH;  // k x n, row-major
  const std::vector<int>* mS = nullptr;
  Buffer mY;  // k blocks of r+1 entries
  std::vector<bool> mYComputed;
  Buffer mScratch;  // r x r
  Buffer mTemps;
};

// Whether all values computed fit comfortably in __int128.
//
// Every determinant computed is a minor of some M_{S,q}(H_l) (the
// (r+1) x (r+1) matrix with columns (v_s, H_{l,s}) and (v_q, H_{l,q})), and has
// at most one height row.  With N = max_j |v_j| (Euclidean norm, at least 1)
// and G = max |H_{l,j}| (at least 1), Hadamard's bound, after expanding along
// the height row, gives |minor| <= B := (r+1) G N^r.  Bareiss forms
// differences of two products of minors (<= 2 B^2), and the dot products
// <y, x> are sums of r+1 products of a minor and an entry (<= (r+1) B^2).
// We require (r+2) B^2 < 2^126.
bool fitsInt128Bound(int r,
                     int n,
                     const std::vector<int64_t>& V,
                     const std::vector<int64_t>& H)
{
  long double maxNormSq = 1;
  for (int j = 0; j < n; j++)
    {
      long double s = 0;
      for (int i = 0; i < r; i++)
        {
          long double x =
              static_cast<long double>(V[static_cast<size_t>(i) * n + j]);
          s += x * x;
        }
      if (s > maxNormSq) maxNormSq = s;
    }
  long double G = 1;
  for (int64_t x : H)
    {
      long double a = std::fabs(static_cast<long double>(x));
      if (a > G) G = a;
    }
  const long double log2B = std::log2(static_cast<long double>(r + 1))
                            + std::log2(G) + 0.5L * r * std::log2(maxNormSq);
  return 2 * log2B + std::log2(static_cast<long double>(r + 2)) < 126;
}

}  // namespace

bool regularTriangulationHasInt128()
{
#ifdef __SIZEOF_INT128__
  return true;
#else
  return false;
#endif
}

std::vector<std::vector<int>> regularTriangulation(
    int r,
    int n,
    const std::vector<int64_t>& V,
    int k,
    const std::vector<int64_t>& H,
    RegularTriangulationArithmetic arith)
{
  if (r < 1 or n < r or k < 0)
    throw exc::engine_error(
        "regularTriangulation: expected r >= 1, n >= r, k >= 0");
  if (V.size() != static_cast<size_t>(r) * n)
    throw exc::engine_error(
        "regularTriangulation: V should have r*n entries");
  if (H.size() != static_cast<size_t>(k) * n)
    throw exc::engine_error(
        "regularTriangulation: H should have k*n entries");
  for (int j1 = 0; j1 < n; j1++)
    for (int j2 = j1 + 1; j2 < n; j2++)
      {
        int i = 0;
        while (i < r
               and V[static_cast<size_t>(i) * n + j1]
                       == V[static_cast<size_t>(i) * n + j2])
          i++;
        if (i == r)
          throw exc::engine_error("regularTriangulation: columns "
                                      + std::to_string(j1) + " and "
                                      + std::to_string(j2) + " are equal");
      }

  if (arith == RegularTriangulationArithmetic::Fmpz)
    return RegularTriangulationComputation<FmpzArithmetic>(r, n, V, k, H)
        .compute();

#ifdef __SIZEOF_INT128__
  if (fitsInt128Bound(r, n, V, H))
    return RegularTriangulationComputation<Int128Arithmetic>(r, n, V, k, H)
        .compute();
  if (arith == RegularTriangulationArithmetic::Int128)
    throw exc::overflow_exception(
        "regularTriangulation: entries too large for 128-bit arithmetic");
#else
  if (arith == RegularTriangulationArithmetic::Int128)
    throw exc::engine_error(
        "regularTriangulation: __int128 is not available");
#endif
  return RegularTriangulationComputation<FmpzArithmetic>(r, n, V, k, H)
      .compute();
}

const Matrix* regularTriangulation(const Matrix* V, const Matrix* H)
{
  const int r = V->n_rows();
  const int n = V->n_cols();
  const int k = H->n_rows();
  if (H->n_cols() != n)
    throw exc::engine_error(
        "regularTriangulation: V and H should have the same number of columns");
  std::vector<int64_t> Vvec = toInt64RowMajor(V, "regularTriangulation: V");
  std::vector<int64_t> Hvec = toInt64RowMajor(H, "regularTriangulation: H");
  return columnsToMatrix(r, regularTriangulation(r, n, Vvec, k, Hvec));
}

}  // namespace M2::polyhedra
