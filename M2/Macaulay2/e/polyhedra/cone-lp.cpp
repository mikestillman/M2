// Copyright 2026.  The Macaulay2 authors.

#include "polyhedra/cone-lp.hpp"

#include <glpk.h>  // for glp_prob, glp_* functions, GLP_* constants

#include <algorithm>  // for std::sort, std::adjacent_find, std::lower_bound, std::copy, std::copy_n, std::max
#include <cmath>      // for std::abs, std::floor, std::llround
#include <cstddef>    // for size_t
#include <cstdint>    // for int64_t, uint64_t
#include <numeric>    // for std::gcd
#include <string>     // for std::to_string
#include <utility>    // for std::move

#include "exceptions.hpp"                              // for exc::engine_error
#include "polyhedra/regular-triangulation-detail.hpp"  // for Int128Arithmetic, FmpzArithmetic

namespace M2::polyhedra {

////////////////////////////////////////////////////////////////////////
// The GLPK solver
////////////////////////////////////////////////////////////////////////

namespace {

// GLPK prints some messages (e.g. in glp_adv_basis) regardless of msg_lev;
// this silences terminal output in a scope, restoring the previous setting.
class GlpkQuiet
{
 public:
  GlpkQuiet() : mPrevious(glp_term_out(GLP_OFF)) {}
  ~GlpkQuiet() { glp_term_out(mPrevious); }
  GlpkQuiet(const GlpkQuiet&) = delete;
  GlpkQuiet& operator=(const GlpkQuiet&) = delete;

 private:
  int mPrevious;
};

// GLPK numbers rows and columns from 1.  Columns 1..n are x, column n+1 is t.
//
// Deleting rows.  The simplex basis has one basic variable per row.  A row
// whose slack is basic can be deleted with its slack: the rest of the basis
// is still a basis, and still primal feasible.  A row whose slack is
// nonbasic (the row is tight at the current optimum) cannot: that would
// leave one basic variable too many, and GLPK would have to construct a new
// basis (glp_adv_basis), which is nearly a solve from scratch.  Such a row
// is instead made free (it no longer constrains anything; the basis stays
// valid and primal feasible), and is deleted later, after a solve in which
// its slack became basic.  So the GLPK problem may hold more rows than the
// caller's: mRow maps the caller's positions to GLPK's row numbers.
class GlpkConeLPSolver : public ConeLPSolver
{
 public:
  explicit GlpkConeLPSolver(int n) : mLP(glp_create_prob()), mN(n)
  {
    glp_set_obj_dir(mLP, GLP_MAX);
    glp_add_cols(mLP, n + 1);
    for (int j = 1; j <= n; j++) glp_set_col_bnds(mLP, j, GLP_DB, -1.0, 1.0);
    glp_set_col_bnds(mLP, n + 1, GLP_LO, 0.0, 0.0);
    glp_set_obj_coef(mLP, n + 1, 1.0);
  }
  ~GlpkConeLPSolver() override { glp_delete_prob(mLP); }
  GlpkConeLPSolver(const GlpkConeLPSolver&) = delete;
  GlpkConeLPSolver& operator=(const GlpkConeLPSolver&) = delete;

  void addRows(int k, const int64_t* Z) override
  {
    if (k == 0) return;
    const int first = glp_add_rows(mLP, k);
    // glp_set_mat_row uses ind[1..len], val[1..len].
    std::vector<int> ind(mN + 2);
    std::vector<double> val(mN + 2);
    for (int i = 0; i < k; i++)
      {
        const int64_t* z = Z + static_cast<size_t>(i) * mN;
        int len = 0;
        for (int j = 0; j < mN; j++)
          if (z[j] != 0)
            {
              len++;
              ind[len] = j + 1;
              val[len] = static_cast<double>(z[j]);
            }
        len++;
        ind[len] = mN + 1;
        val[len] = -1.0;
        const int r = first + i;
        glp_set_row_bnds(mLP, r, GLP_LO, 0.0, 0.0);
        glp_set_mat_row(mLP, r, len, ind.data(), val.data());
        // A basic slack keeps the old basis valid (and dual feasible).
        glp_set_row_stat(mLP, r, GLP_BS);
        mRow.push_back(r);
      }
  }

  void deleteRows(const std::vector<int>& positions) override
  {
    if (positions.empty()) return;
    std::vector<int> remove;  // GLPK rows to delete now
    for (int p : positions)
      {
        const int r = mRow[p];
        if (glp_get_row_stat(mLP, r) == GLP_BS)
          remove.push_back(r);
        else
          {
            glp_set_row_bnds(mLP, r, GLP_FR, 0.0, 0.0);
            mFreed.push_back(r);
          }
      }
    // drop the positions from mRow (positions is sorted)
    size_t q = 0, dst = 0;
    for (size_t src = 0; src < mRow.size(); src++)
      {
        if (q < positions.size() and positions[q] == static_cast<int>(src))
          {
            q++;
            continue;
          }
        mRow[dst++] = mRow[src];
      }
    mRow.resize(dst);
    deleteGlpkRows(remove);
  }

  Solution solve() override
  {
    GlpkQuiet quiet;
    Solution sol;
    glp_smcp params;
    glp_init_smcp(&params);
    params.msg_lev = GLP_MSG_OFF;
    // Dual simplex: after adding rows the old basis is dual feasible.  (After
    // freeing rows it is primal feasible; GLPK then switches to the primal
    // simplex.)
    params.meth = GLP_DUALP;
    params.presolve = GLP_OFF;  // presolve would discard the basis
    if (not basisHasRightSize())  // should not happen
      {
        glp_adv_basis(mLP, 0);
        sol.coldRestart = true;
      }
    int ret = glp_simplex(mLP, &params);
    if (ret == GLP_EBADB or ret == GLP_ESING or ret == GLP_ECOND)
      {
        glp_adv_basis(mLP, 0);
        sol.coldRestart = true;
        ret = glp_simplex(mLP, &params);
      }
    if (ret != 0 or glp_get_status(mLP) != GLP_OPT) return sol;
    sol.ok = true;
    sol.t = glp_get_col_prim(mLP, mN + 1);
    sol.x.resize(mN);
    for (int j = 0; j < mN; j++) sol.x[j] = glp_get_col_prim(mLP, j + 1);
    sol.y.resize(mRow.size());
    // For a row >= 0 in a maximization the dual is <= 0 in GLPK's
    // convention; we report y >= 0.
    for (size_t i = 0; i < mRow.size(); i++)
      sol.y[i] = std::abs(glp_get_row_dual(mLP, mRow[i]));
    // Delete the freed rows whose slacks are now basic (this keeps the
    // basis optimal: their duals are 0).
    std::vector<int> remove, keep;
    for (int r : mFreed)
      (glp_get_row_stat(mLP, r) == GLP_BS ? remove : keep).push_back(r);
    mFreed = std::move(keep);
    deleteGlpkRows(remove);
    return sol;
  }

 private:
  // Deletes these GLPK rows (all with basic slacks), and renumbers mRow and
  // mFreed as GLPK does.
  void deleteGlpkRows(std::vector<int> rows)
  {
    if (rows.empty()) return;
    std::sort(rows.begin(), rows.end());
    std::vector<int> num(rows.size() + 1);  // num[1..k]
    std::copy(rows.begin(), rows.end(), num.begin() + 1);
    glp_del_rows(mLP, static_cast<int>(rows.size()), num.data());
    // new number of row r = r - #{deleted rows < r}
    auto renumber = [&rows](int r) {
      return r - static_cast<int>(std::lower_bound(rows.begin(), rows.end(), r) - rows.begin());
    };
    for (int& r : mRow) r = renumber(r);
    for (int& r : mFreed) r = renumber(r);
  }

  bool basisHasRightSize() const
  {
    const int m = glp_get_num_rows(mLP);
    int basic = 0;
    for (int i = 1; i <= m; i++)
      if (glp_get_row_stat(mLP, i) == GLP_BS) basic++;
    for (int j = 1; j <= mN + 1; j++)
      if (glp_get_col_stat(mLP, j) == GLP_BS) basic++;
    return basic == m;
  }

  glp_prob* mLP;
  int mN;
  std::vector<int> mRow;    // the caller's rows (by position) -> GLPK row numbers
  std::vector<int> mFreed;  // GLPK rows deleted by the caller, made free, not yet deleted
};

////////////////////////////////////////////////////////////////////////
// Exact sign test
////////////////////////////////////////////////////////////////////////

uint64_t absValue(int64_t a)
{
  return a < 0 ? 0 - static_cast<uint64_t>(a) : static_cast<uint64_t>(a);
}

int bitLength(uint64_t a)
{
  int b = 0;
  while (a != 0)
    {
      b++;
      a >>= 1;
    }
  return b;
}

// Is z_i . w > 0 for every row i of the m x n matrix Z (row-major)?
template <typename Arith>
bool allRowsPositive(int m, int n, const int64_t* Z, const int64_t* w)
{
  typename Arith::Buffer buf(3);  // acc, a, b
  auto& acc = buf[0];
  auto& a = buf[1];
  auto& b = buf[2];
  for (int i = 0; i < m; i++)
    {
      const int64_t* z = Z + static_cast<size_t>(i) * n;
      Arith::set_si(acc, int64_t{0});
      for (int j = 0; j < n; j++)
        {
          if (z[j] == 0 or w[j] == 0) continue;
          Arith::set_si(a, z[j]);
          Arith::set_si(b, w[j]);
          Arith::addmul(acc, a, b);
        }
      if (Arith::sgn(acc) <= 0) return false;
    }
  return true;
}

}  // namespace

std::unique_ptr<ConeLPSolver> makeConeLPSolver(ConeLPSolverType type, int n)
{
  switch (type)
    {
      case ConeLPSolverType::GLPK:
        return std::make_unique<GlpkConeLPSolver>(n);
    }
  throw exc::engine_error("makeConeLPSolver: unknown solver type");
}

////////////////////////////////////////////////////////////////////////
// LiveConeLP
////////////////////////////////////////////////////////////////////////

LiveConeLP::LiveConeLP(int n, ConeLPSolverType type) : mN(n)
{
  if (n < 0) throw exc::engine_error("LiveConeLP: expected n >= 0");
  mSolver = makeConeLPSolver(type, n);
}

LiveConeLP::~LiveConeLP() = default;

std::vector<int64_t> LiveConeLP::addRows(int k, const std::vector<int64_t>& Z)
{
  if (k < 0 or Z.size() != static_cast<size_t>(k) * mN)
    throw exc::engine_error("LiveConeLP::addRows: expected a " +
                            std::to_string(k) + " x " + std::to_string(mN) +
                            " matrix");
  mSolver->addRows(k, Z.data());
  mRows.insert(mRows.end(), Z.begin(), Z.end());
  std::vector<int64_t> ids(k);
  for (int i = 0; i < k; i++)
    {
      ids[i] = mNextId++;
      mPosition.emplace(ids[i], static_cast<int>(mIds.size()));
      mIds.push_back(ids[i]);
    }
  return ids;
}

void LiveConeLP::deleteRows(const std::vector<int64_t>& ids)
{
  std::vector<int> positions;
  positions.reserve(ids.size());
  for (int64_t id : ids)
    {
      auto it = mPosition.find(id);
      if (it == mPosition.end())
        throw exc::engine_error("LiveConeLP::deleteRows: " + std::to_string(id) +
                                " is not the id of a row");
      positions.push_back(it->second);
    }
  std::sort(positions.begin(), positions.end());
  if (std::adjacent_find(positions.begin(), positions.end()) != positions.end())
    throw exc::engine_error("LiveConeLP::deleteRows: an id occurs twice");
  if (positions.empty()) return;

  mSolver->deleteRows(positions);
  // Compact mRows and mIds, keeping the order (as the solver does).
  const int m = numRows();
  int dst = 0;
  size_t p = 0;
  for (int src = 0; src < m; src++)
    {
      if (p < positions.size() and positions[p] == src)
        {
          p++;
          continue;
        }
      if (dst != src)
        {
          std::copy_n(mRows.begin() + static_cast<size_t>(src) * mN, mN,
                      mRows.begin() + static_cast<size_t>(dst) * mN);
          mIds[dst] = mIds[src];
        }
      dst++;
    }
  mRows.resize(static_cast<size_t>(dst) * mN);
  mIds.resize(dst);
  mPosition.clear();
  for (int i = 0; i < dst; i++) mPosition.emplace(mIds[i], i);
}

bool LiveConeLP::isInterior(const std::vector<int64_t>& w) const
{
  if (w.size() != static_cast<size_t>(mN))
    throw exc::engine_error("LiveConeLP::isInterior: expected a vector of length " +
                            std::to_string(mN));
  const int m = numRows();
  if (m == 0) return true;
  uint64_t maxZ = 0, maxW = 0;
  for (int64_t a : mRows) maxZ = std::max(maxZ, absValue(a));
  for (int64_t a : w) maxW = std::max(maxW, absValue(a));
  // |z_i . w| <= n maxZ maxW < 2^(bits(n) + bits(maxZ) + bits(maxW)).
#ifdef __SIZEOF_INT128__
  if (bitLength(static_cast<uint64_t>(mN)) + bitLength(maxZ) + bitLength(maxW) <= 126)
    return allRowsPositive<detail::Int128Arithmetic>(m, mN, mRows.data(), w.data());
#endif
  return allRowsPositive<detail::FmpzArithmetic>(m, mN, mRows.data(), w.data());
}

// As cilpExactInterior in Triangulations.m2: with v = x/t, z_i . v >= 1 for
// every row (up to floating point error), so z_i . round(s v) >=
// s - |z_i|_1 / 2 > 0 once s > max_i |z_i|_1 / 2.  Small scales are tried
// first, to get a small witness.  Returns the witness divided by its gcd, or
// an empty vector if no scale works.
std::vector<int64_t> LiveConeLP::roundWitness(const std::vector<double>& x,
                                              double t) const
{
  std::vector<double> v(mN);
  double maxV = 0.0;
  for (int j = 0; j < mN; j++)
    {
      v[j] = x[j] / t;
      maxV = std::max(maxV, std::abs(v[j]));
    }
  double maxL1 = 0.0;
  for (int i = 0; i < numRows(); i++)
    {
      double l1 = 0.0;
      for (int j = 0; j < mN; j++) l1 += std::abs(static_cast<double>(row(i)[j]));
      maxL1 = std::max(maxL1, l1);
    }
  const double B = 1.0 + std::floor(maxL1 / 2.0);
  std::vector<double> scales;
  for (int s = 1; s <= 20 and s <= B; s++) scales.push_back(s);
  if (B > 20.0)
    for (double s : {B, 2.0 * B, 4.0 * B}) scales.push_back(s);
  const double limit = 4611686018427387904.0;  // 2^62: s v_j must fit in int64_t
  std::vector<int64_t> w(mN);
  for (double s : scales)
    {
      if (s * maxV >= limit) break;
      for (int j = 0; j < mN; j++) w[j] = std::llround(s * v[j]);
      if (isInterior(w))
        {
          int64_t g = 0;
          for (int64_t a : w) g = std::gcd(g, a);  // std::gcd returns |gcd|
          if (g > 1)
            for (int64_t& a : w) a /= g;
          return w;
        }
    }
  return {};
}

LiveConeLP::Result LiveConeLP::solve()
{
  Result result;
  const int m = numRows();
  if (m == 0)
    {
      result.status = Status::Interior;
      result.w.assign(mN, 0);
      return result;
    }
  if (mN == 0)
    {
      // Every row is 0 = z_0: y = e_0 is a certificate.
      result.status = Status::Empty;
      result.y.assign(m, 0.0);
      result.y[0] = 1.0;
      return result;
    }
  mStats.solves++;
  ConeLPSolver::Solution sol = mSolver->solve();
  if (sol.coldRestart) mStats.coldRestarts++;
  if (not sol.ok)
    {
      mStats.failures++;
      return result;  // Unknown
    }
  result.t = sol.t;
  result.x = std::move(sol.x);
  const double tol = 1e-8;  // as in coneInteriorPoint
  if (result.t > tol)
    {
      result.w = roundWitness(result.x, result.t);
      if (not result.w.empty()) result.status = Status::Interior;
    }
  else
    {
      result.y = std::move(sol.y);
      result.status = Status::Empty;
    }
  return result;
}

}  // namespace M2::polyhedra
