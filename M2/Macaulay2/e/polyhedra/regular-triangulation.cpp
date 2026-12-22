// Copyright 2026.  The Macaulay2 authors.

#include "polyhedra/regular-triangulation.hpp"

#include <cmath>    // for std::log2, std::fabs
#include <cstddef>  // for size_t
#include <string>   // for std::string, std::to_string
#include <vector>   // for std::vector

#include "exceptions.hpp"                       // for exc::engine_error, exc::overflow_exception
#include "interrupted.hpp"                      // for system_interrupted
#include "matrices/matrix.hpp"                  // for Matrix (n_rows, n_cols)
#include "polyhedra/regular-triangulation-detail.hpp"  // for bareissDet, runRegularTriangulation
#include "polyhedra/zz-matrix-conversions.hpp"  // for toInt64RowMajor, columnsToMatrix

namespace M2::polyhedra {

namespace {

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
    for (size_t i = 0; i < V.size(); i++) Arith::set_si(mV[i], V[i]);
    for (size_t i = 0; i < H.size(); i++) Arith::set_si(mH[i], H[i]);
    Arith::set_si(mTemps[ONE], int64_t{1});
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
          "the configuration has rank less than its number of rows (" +
          std::to_string(mR) + ")");
    return cells;
  }

 private:
  // indices into mTemps
  enum { ONE, D, VAL, TMP, NUM_TEMPS };

  const Value& v(int i, int j) const { return mV[static_cast<size_t>(i) * mN + j]; }
  const Value& h(int l, int j) const { return mH[static_cast<size_t>(l) * mN + j]; }

  // det = determinant of the r x r matrix mScratch (row-major); mScratch is
  // overwritten.
  void bareissDet(Value& det)
  {
    detail::bareissDet<Arith>(det, mScratch.data(), mR, mTemps[TMP], mTemps[ONE]);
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


}  // namespace

namespace detail {
// Whether all values computed fit comfortably in __int128 (declared in
// exact-arithmetic.hpp; it applies to both algorithms).
//
// Every determinant computed is a minor of some M_{S,q}(H_l) (the
// (r+1) x (r+1) matrix with columns (v_s, H_{l,s}) and (v_q, H_{l,q})), and has
// at most one height row.  With N = max_j |v_j| (Euclidean norm, at least 1)
// and G = max |H_{l,j}| (at least 1), Hadamard's bound, after expanding along
// the height row, gives |minor| <= B := (r+1) G N^r.  Bareiss forms
// differences of two products of minors (<= 2 B^2), and the dot products
// <y, x> are sums of r+1 products of a minor and an entry (<= (r+1) B^2).
// We require (r+2) B^2 < 2^126.  The incremental algorithm computes the same
// kinds of values (and minors of V of size < r).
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

void checkRegularTriangulationInput(int r,
                                    int n,
                                    const std::vector<int64_t>& V,
                                    int k,
                                    const std::vector<int64_t>& H)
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
          throw exc::engine_error("columns "
                                      + std::to_string(j1) + " and "
                                      + std::to_string(j2) + " of the configuration are equal");
      }
}

}  // namespace detail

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
  return detail::runRegularTriangulation<RegularTriangulationComputation>(
      r, n, V, k, H, arith);
}

const Matrix* regularTriangulation(const Matrix* V,
                                   const Matrix* H,
                                   RegularTriangulationAlgorithm algorithm)
{
  const int r = V->n_rows();
  const int n = V->n_cols();
  const int k = H->n_rows();
  if (H->n_cols() != n)
    throw exc::engine_error(
        "regularTriangulation: V and H should have the same number of columns");
  std::vector<int64_t> Vvec = toInt64RowMajor(V, "the configuration");
  std::vector<int64_t> Hvec = toInt64RowMajor(H, "the heights");
  return columnsToMatrix(
      r,
      algorithm == RegularTriangulationAlgorithm::Subset
          ? regularTriangulation(r, n, Vvec, k, Hvec)
          : regularTriangulationIncremental(r, n, Vvec, k, Hvec));
}

}  // namespace M2::polyhedra
