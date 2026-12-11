// Copyright 2026.  The Macaulay2 authors.

#include "cytools/regular-triangulation.hpp"

#include <cmath>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

namespace M2::cytools {

namespace {

using Int = __int128;

int sign(Int a) { return (a > 0) - (a < 0); }

// Determinant of the m x m matrix a (row-major), by fraction-free (Bareiss)
// elimination with row pivoting.  a is overwritten.  Every intermediate entry
// is a minor of the input, and every product formed is a product of two
// minors, so the bound in regularTriangulation() rules out overflow.
Int bareissDet(Int* a, int m)
{
  if (m == 0) return 1;
  Int sgn = 1;
  Int prev = 1;
  for (int k = 0; k < m - 1; k++)
    {
      if (a[k * m + k] == 0)
        {
          int i = k + 1;
          while (i < m and a[i * m + k] == 0) i++;
          if (i == m) return 0;
          for (int j = k; j < m; j++) std::swap(a[k * m + j], a[i * m + j]);
          sgn = -sgn;
        }
      const Int piv = a[k * m + k];
      for (int i = k + 1; i < m; i++)
        {
          const Int aik = a[i * m + k];
          for (int j = k + 1; j < m; j++)
            a[i * m + j] = (a[i * m + j] * piv - aik * a[k * m + j]) / prev;
        }
      prev = piv;
    }
  return sgn * a[m * m - 1];
}

class RegularTriangulationComputation
{
 public:
  RegularTriangulationComputation(int r,
                                  int n,
                                  const std::vector<int64_t>& V,
                                  int k,
                                  const std::vector<int64_t>& H)
      : mR(r), mN(n), mK(k), mV(V), mH(H),
        mY(static_cast<size_t>(k) * (r + 1)),
        mYComputed(k),
        mScratch(static_cast<size_t>(r) * r)
  {
  }

  std::vector<std::vector<int>> compute()
  {
    std::vector<std::vector<int>> cells;
    bool someBasis = false;
    std::vector<int> S(mR);
    for (int i = 0; i < mR; i++) S[i] = i;
    std::vector<bool> inS(mN, false);
    while (true)
      {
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
      throw std::invalid_argument(
          "regularTriangulation: the vectors do not span ZZ^r (rank < r)");
    return cells;
  }

 private:
  int64_t v(int i, int j) const { return mV[static_cast<size_t>(i) * mN + j]; }
  int64_t h(int l, int j) const { return mH[static_cast<size_t>(l) * mN + j]; }

  // Sets the current subset; computes D_S.  Returns D_S != 0.
  bool setSubset(const std::vector<int>& S)
  {
    mS = &S;
    for (int i = 0; i < mR; i++)
      for (int c = 0; c < mR; c++) mScratch[i * mR + c] = v(i, S[c]);
    mD = bareissDet(mScratch.data(), mR);
    for (int l = 0; l < mK; l++) mYComputed[l] = false;
    return mD != 0;
  }

  // y_S(H_l): cofactors of the last column of the (r+1) x (r+1) matrix with
  // columns (v_s, H_{l,s}), s in S, then (x, x_r).  So that
  //   det = sum_i y_i x_i.
  // y_i = (-1)^(i+r) * det(A with row i deleted), where A is the (r+1) x r
  // matrix with columns (v_s, H_{l,s}); y_r = D_S.
  const Int* y(int l)
  {
    Int* Y = &mY[static_cast<size_t>(l) * (mR + 1)];
    if (mYComputed[l]) return Y;
    const std::vector<int>& S = *mS;
    for (int del = 0; del < mR; del++)  // delete row del of A (a V row)
      {
        int row = 0;
        for (int i = 0; i <= mR; i++)
          {
            if (i == del) continue;
            for (int c = 0; c < mR; c++)
              mScratch[row * mR + c] = (i < mR ? v(i, S[c]) : h(l, S[c]));
            row++;
          }
        Int d = bareissDet(mScratch.data(), mR);
        Y[del] = ((del + mR) % 2 == 0) ? d : -d;
      }
    Y[mR] = mD;
    mYComputed[l] = true;
    return Y;
  }

  // C_s(q) = det(v_S with column c (the position of s in S) replaced by v_q)
  Int cramer(int c, int q)
  {
    const std::vector<int>& S = *mS;
    for (int i = 0; i < mR; i++)
      for (int cc = 0; cc < mR; cc++)
        mScratch[i * mR + cc] = v(i, cc == c ? q : S[cc]);
    return bareissDet(mScratch.data(), mR);
  }

  // f_{S,q}(eps) > 0 for small eps > 0?  (q not in S, D_S != 0)
  bool isAbove(int q)
  {
    const int sD = sign(mD);
    // the height levels: D_S * a_l = det M_{S,q}(H_l) = <y_S(H_l), (v_q, H_{l,q})>
    for (int l = 0; l < mK; l++)
      {
        const Int* Y = y(l);
        Int val = Y[mR] * h(l, q);
        for (int i = 0; i < mR; i++) val += Y[i] * v(i, q);
        if (val != 0) return sD * sign(val) > 0;
      }
    // the index level: the indices of S u {q} in increasing order.  The
    // coefficient for q is 1 (so q is above if it comes first); for s in S
    // it is -lambda_s(q) = -C_s(q)/D_S.
    const std::vector<int>& S = *mS;
    for (int c = 0; c < mR and S[c] < q; c++)
      {
        Int C = cramer(c, q);
        if (C != 0) return sD * sign(-C) > 0;
      }
    return true;
  }

  const int mR, mN, mK;
  const std::vector<int64_t>& mV;
  const std::vector<int64_t>& mH;
  const std::vector<int>* mS = nullptr;
  Int mD = 0;
  std::vector<Int> mY;  // k blocks of r+1 entries
  std::vector<bool> mYComputed;
  std::vector<Int> mScratch;  // r x r
};

// Checks that all minors that occur fit comfortably in __int128.
//
// Every determinant computed is a minor of some M_{S,q}(H_l) (the
// (r+1) x (r+1) matrix with columns (v_s, H_{l,s}) and (v_q, H_{l,q})), and has
// at most one height row.  With N = max_j |v_j| (Euclidean norm, at least 1)
// and G = max |H_{l,j}| (at least 1), Hadamard's bound, after expanding along
// the height row, gives |minor| <= B := (r+1) G N^r.  Bareiss forms
// differences of two products of minors (<= 2 B^2), and the dot products
// <y, x> are sums of r+1 products of a minor and an entry (<= (r+1) B^2).
// We require (r+2) B^2 < 2^126.
void checkBound(int r, int n, const std::vector<int64_t>& V, int k,
                const std::vector<int64_t>& H)
{
  long double maxNormSq = 1;
  for (int j = 0; j < n; j++)
    {
      long double s = 0;
      for (int i = 0; i < r; i++)
        {
          long double x = static_cast<long double>(V[static_cast<size_t>(i) * n + j]);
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
  const long double log2B =
      std::log2(static_cast<long double>(r + 1)) + std::log2(G)
      + 0.5L * r * std::log2(maxNormSq);
  if (2 * log2B + std::log2(static_cast<long double>(r + 2)) >= 126)
    throw std::overflow_error(
        "regularTriangulation: entries too large for 128-bit arithmetic");
}

}  // namespace

std::vector<std::vector<int>> regularTriangulation(int r,
                                                   int n,
                                                   const std::vector<int64_t>& V,
                                                   int k,
                                                   const std::vector<int64_t>& H)
{
  if (r < 1 or n < r or k < 0)
    throw std::invalid_argument(
        "regularTriangulation: expected r >= 1, n >= r, k >= 0");
  if (V.size() != static_cast<size_t>(r) * n)
    throw std::invalid_argument("regularTriangulation: V should have r*n entries");
  if (H.size() != static_cast<size_t>(k) * n)
    throw std::invalid_argument("regularTriangulation: H should have k*n entries");
  for (int j1 = 0; j1 < n; j1++)
    for (int j2 = j1 + 1; j2 < n; j2++)
      {
        int i = 0;
        while (i < r and V[static_cast<size_t>(i) * n + j1] == V[static_cast<size_t>(i) * n + j2]) i++;
        if (i == r)
          throw std::invalid_argument(
              "regularTriangulation: columns " + std::to_string(j1) + " and "
              + std::to_string(j2) + " are equal");
      }
  checkBound(r, n, V, k, H);
  RegularTriangulationComputation C(r, n, V, k, H);
  return C.compute();
}

}  // namespace M2::cytools
