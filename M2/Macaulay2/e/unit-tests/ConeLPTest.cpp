// Tests for M2::polyhedra::LiveConeLP (polyhedra/cone-lp.hpp): the live,
// warm-started LP for the open cone {x : z_i . x > 0 for all rows z_i}.
//
// The answers are checked independently:
//   - Interior: z_i . w > 0 for every row, recomputed here in __int128 (the
//     entries are small), and gcd(w) = 1;
//   - Empty: y >= 0, y != 0, sum_i y_i z_i ~ 0 (floating point);
//   - the status agrees with the one-shot coneInteriorPoint
//     (cytools/cone-interior-point.hpp);
//   - after any sequence of addRows/deleteRows, the warm-started solve
//     agrees (status and t*) with a fresh LiveConeLP holding the same rows.

#include <algorithm>  // for std::max, std::shuffle
#include <cmath>      // for std::abs
#include <cstdint>    // for int64_t, INT64_MAX
#include <numeric>    // for std::gcd
#include <random>     // for std::mt19937, std::uniform_int_distribution
#include <vector>     // for std::vector

#include <gtest/gtest.h>  // for TEST, EXPECT_*, ASSERT_*

#include "cytools/cone-interior-point.hpp"  // for coneInteriorPoint, ConeResult
#include "exceptions.hpp"                   // for exc::engine_error
#include "polyhedra/cone-lp.hpp"            // for LiveConeLP

using M2::polyhedra::LiveConeLP;
using Status = LiveConeLP::Status;

namespace {

using Row = std::vector<int64_t>;

std::vector<int64_t> flatten(const std::vector<Row>& rows)
{
  std::vector<int64_t> Z;
  for (const Row& r : rows) Z.insert(Z.end(), r.begin(), r.end());
  return Z;
}

// The rows of L, by position.
std::vector<Row> rowsOf(const LiveConeLP& L)
{
  std::vector<Row> rows;
  for (int i = 0; i < L.numRows(); i++)
    rows.emplace_back(L.row(i), L.row(i) + L.numVariables());
  return rows;
}

// Checks a result of L.solve() independently of LiveConeLP.
void checkResult(const LiveConeLP::Result& res, const std::vector<Row>& rows, int n)
{
  if (res.status == Status::Interior)
    {
      ASSERT_EQ(res.w.size(), static_cast<size_t>(n));
      for (const Row& z : rows)
        {
          __int128 s = 0;
          for (int j = 0; j < n; j++) s += static_cast<__int128>(z[j]) * res.w[j];
          EXPECT_GT(s, 0);
        }
      if (not rows.empty())
        {
          int64_t g = 0;
          for (int64_t a : res.w) g = std::gcd(g, a);
          EXPECT_EQ(g, 1);
        }
    }
  else if (res.status == Status::Empty)
    {
      ASSERT_EQ(res.y.size(), rows.size());
      double ymax = 0.0, zmax = 1.0;
      for (double a : res.y)
        {
          EXPECT_GE(a, 0.0);
          ymax = std::max(ymax, a);
        }
      EXPECT_GT(ymax, 0.0);
      for (const Row& z : rows)
        for (int64_t a : z) zmax = std::max(zmax, std::abs(static_cast<double>(a)));
      for (int j = 0; j < n; j++)
        {
          double s = 0.0;
          for (size_t i = 0; i < rows.size(); i++) s += res.y[i] * rows[i][j];
          EXPECT_LE(std::abs(s), 1e-7 * ymax * zmax * rows.size());
        }
    }
}

// The status of a fresh LP with these rows.
LiveConeLP::Result freshSolve(const std::vector<Row>& rows, int n)
{
  LiveConeLP L(n);
  L.addRows(static_cast<int>(rows.size()), flatten(rows));
  return L.solve();
}

// Random rows with entries in [-c, c]; with probability `bias` a row with
// z . h < 0 is negated, for a hidden h, so that both outcomes occur.
struct RowGenerator
{
  RowGenerator(int n, int c, double bias, unsigned seed)
      : mN(n), mGen(seed), mEntry(-c, c), mBias(bias)
  {
    for (int j = 0; j < n; j++) mH.push_back(mEntry(mGen));
  }
  Row operator()()
  {
    Row z(mN);
    int64_t d = 0;
    for (int j = 0; j < mN; j++)
      {
        z[j] = mEntry(mGen);
        d += z[j] * mH[j];
      }
    if (d < 0 and std::uniform_real_distribution<double>(0, 1)(mGen) < mBias)
      for (int64_t& a : z) a = -a;
    return z;
  }
  int mN;
  std::mt19937 mGen;
  std::uniform_int_distribution<int> mEntry;
  double mBias;
  Row mH;
};

}  // namespace

TEST(ConeLP, smallExamples)
{
  {
    LiveConeLP L(2);
    std::vector<int64_t> ids = L.addRows(3, {1, 0, 0, 1, 1, 1});
    EXPECT_EQ(ids, (std::vector<int64_t>{0, 1, 2}));
    LiveConeLP::Result res = L.solve();
    ASSERT_EQ(res.status, Status::Interior);
    EXPECT_EQ(res.w, (Row{1, 1}));
    EXPECT_NEAR(res.t, 1.0, 1e-9);
  }
  {
    // x_1 >= 0 and -x_1 >= 0 force x_1 = 0: y = (1, 1, 0) up to scaling.
    LiveConeLP L(2);
    L.addRows(3, {1, 0, -1, 0, 0, 1});
    LiveConeLP::Result res = L.solve();
    ASSERT_EQ(res.status, Status::Empty);
    checkResult(res, rowsOf(L), 2);
    EXPECT_NEAR(res.y[0], res.y[1], 1e-9);
    EXPECT_NEAR(res.y[2], 0.0, 1e-9);
  }
}

TEST(ConeLP, edgeCases)
{
  {
    LiveConeLP L(3);  // no rows
    LiveConeLP::Result res = L.solve();
    EXPECT_EQ(res.status, Status::Interior);
    EXPECT_EQ(res.w, (Row{0, 0, 0}));
    EXPECT_TRUE(L.isInterior({5, -1, 0}));
    EXPECT_EQ(L.stats().solves, 0);
  }
  {
    LiveConeLP L(0);
    LiveConeLP::Result res = L.solve();
    EXPECT_EQ(res.status, Status::Interior);
    EXPECT_TRUE(res.w.empty());
    L.addRows(2, {});
    res = L.solve();
    EXPECT_EQ(res.status, Status::Empty);
    EXPECT_EQ(res.y, (std::vector<double>{1.0, 0.0}));
    EXPECT_FALSE(L.isInterior({}));
  }
  {
    LiveConeLP L(2);  // a zero row
    L.addRows(2, {1, 1, 0, 0});
    LiveConeLP::Result res = L.solve();
    ASSERT_EQ(res.status, Status::Empty);
    checkResult(res, rowsOf(L), 2);
    EXPECT_GT(res.y[1], 0.0);
    // deleting the zero row makes it feasible again
    L.deleteRows({1});
    res = L.solve();
    EXPECT_EQ(res.status, Status::Interior);
    EXPECT_EQ(res.w, (Row{1, 1}));
  }
}

TEST(ConeLP, errors)
{
  EXPECT_THROW(LiveConeLP(-1), exc::engine_error);
  LiveConeLP L(2);
  EXPECT_THROW(L.addRows(2, {1, 2, 3}), exc::engine_error);
  EXPECT_THROW(L.addRows(-1, {}), exc::engine_error);
  std::vector<int64_t> ids = L.addRows(2, {1, 0, 0, 1});
  EXPECT_THROW(L.deleteRows({ids[0], 17}), exc::engine_error);
  EXPECT_THROW(L.deleteRows({ids[1], ids[1]}), exc::engine_error);
  EXPECT_EQ(L.numRows(), 2);  // nothing was deleted
  EXPECT_THROW(L.isInterior({1}), exc::engine_error);
  L.deleteRows({ids[0]});
  EXPECT_THROW(L.deleteRows({ids[0]}), exc::engine_error);  // already deleted
  EXPECT_EQ(L.rowIds(), (std::vector<int64_t>{ids[1]}));
}

// isInterior on entries whose products overflow __int128 when summed:
// z = (M, M, -M), w = (M, M, M - 1) with M = 2^63 - 1, z . w = M (M + 1) > 0.
TEST(ConeLP, isInteriorLargeEntries)
{
  const int64_t M = INT64_MAX;
  LiveConeLP L(3);
  L.addRows(1, {M, M, -M});
  EXPECT_TRUE(L.isInterior({M, M, M - 1}));
  EXPECT_FALSE(L.isInterior({M - 1, 0, M}));       // z . w = -M
  EXPECT_FALSE(L.isInterior({M, -M, 0}));          // z . w = 0
  L.addRows(1, {-M, -M, M});  // z . w = -M (M + 1)
  EXPECT_FALSE(L.isInterior({M, M, M - 1}));
}

TEST(ConeLP, largeEntriesLP)
{
  const int64_t a = int64_t{1} << 40;
  LiveConeLP L(2);
  L.addRows(2, {a, -1, -1, a});
  LiveConeLP::Result res = L.solve();
  ASSERT_EQ(res.status, Status::Interior);
  checkResult(res, rowsOf(L), 2);
}

// Agreement with the one-shot coneInteriorPoint on random systems.
TEST(ConeLP, randomAgainstConeInteriorPoint)
{
  std::mt19937 gen(12345);
  int counts[3] = {0, 0, 0};
  for (int trial = 0; trial < 400; trial++)
    {
      const int n = std::uniform_int_distribution<int>(1, 6)(gen);
      const int m = std::uniform_int_distribution<int>(1, 3 * n + 2)(gen);
      RowGenerator next(n, 3, 0.7, gen());
      std::vector<Row> rows;
      for (int i = 0; i < m; i++) rows.push_back(next());
      LiveConeLP::Result res = freshSolve(rows, n);
      counts[static_cast<int>(res.status)]++;
      checkResult(res, rows, n);
      std::vector<int> A;
      for (const Row& z : rows)
        for (int64_t a : z) A.push_back(static_cast<int>(a));
      ConeResult cr = coneInteriorPoint(m, n, A);
      EXPECT_EQ(res.status == Status::Interior, cr.fullDimensional)
          << "trial " << trial;
      EXPECT_NEAR(res.t, cr.tStar, 1e-7);
    }
  EXPECT_GT(counts[static_cast<int>(Status::Interior)], 50);
  EXPECT_GT(counts[static_cast<int>(Status::Empty)], 50);
  EXPECT_EQ(counts[static_cast<int>(Status::Unknown)], 0);
}

// Random add/delete sequences: the warm-started answers agree with fresh ones.
TEST(ConeLP, warmSequences)
{
  std::mt19937 gen(2026);
  long interior = 0, empty = 0;
  for (int seq = 0; seq < 40; seq++)
    {
      const int n = std::uniform_int_distribution<int>(2, 8)(gen);
      RowGenerator next(n, 4, 0.9, gen());
      LiveConeLP L(n);
      for (int step = 0; step < 60; step++)
        {
          const bool add = L.numRows() < n or std::uniform_int_distribution<int>(0, 2)(gen) > 0;
          if (add)
            {
              const int k = std::uniform_int_distribution<int>(1, 4)(gen);
              std::vector<Row> block;
              for (int i = 0; i < k; i++) block.push_back(next());
              std::vector<int64_t> ids = L.addRows(k, flatten(block));
              ASSERT_EQ(ids.size(), static_cast<size_t>(k));
            }
          else
            {
              std::vector<int64_t> ids = L.rowIds();
              std::shuffle(ids.begin(), ids.end(), gen);
              const int k = std::uniform_int_distribution<int>(1, std::min<int>(3, ids.size()))(gen);
              ids.resize(k);
              L.deleteRows(ids);
            }
          std::vector<Row> rows = rowsOf(L);
          LiveConeLP::Result warm = L.solve();
          LiveConeLP::Result fresh = freshSolve(rows, n);
          checkResult(warm, rows, n);
          ASSERT_EQ(warm.status, fresh.status) << "seq " << seq << " step " << step;
          EXPECT_NEAR(warm.t, fresh.t, 1e-7 * (1.0 + fresh.t));
          (warm.status == Status::Interior ? interior : empty)++;
        }
    }
  EXPECT_GT(interior, 200);
  EXPECT_GT(empty, 200);
}

// Deleting the rows that are tight at the optimum (their slacks are
// nonbasic): the GLPK solver frees them instead of deleting them, so the
// basis stays valid (no cold restart), and the answers stay right.
TEST(ConeLP, deleteTightRows)
{
  std::mt19937 gen(7);
  long coldRestarts = 0, used = 0;
  for (int trial = 0; trial < 50; trial++)
    {
      const int n = std::uniform_int_distribution<int>(2, 6)(gen);
      RowGenerator next(n, 4, 1.0, gen());  // usually feasible
      std::vector<Row> rows;
      for (int i = 0; i < 4 * n; i++) rows.push_back(next());
      LiveConeLP L(n);
      L.addRows(static_cast<int>(rows.size()), flatten(rows));
      LiveConeLP::Result res = L.solve();
      if (res.status != Status::Interior) continue;  // a row orthogonal to h
      used++;
      std::vector<int64_t> tight;
      for (int i = 0; i < L.numRows(); i++)
        {
          double s = -res.t;
          for (int j = 0; j < n; j++) s += L.row(i)[j] * res.x[j];
          if (s < 1e-9) tight.push_back(L.rowIds()[i]);
        }
      ASSERT_FALSE(tight.empty());
      const long before = L.stats().coldRestarts;
      L.deleteRows(tight);
      LiveConeLP::Result warm = L.solve();
      coldRestarts += L.stats().coldRestarts - before;
      LiveConeLP::Result fresh = freshSolve(rowsOf(L), n);
      checkResult(warm, rowsOf(L), n);
      ASSERT_EQ(warm.status, fresh.status);
      EXPECT_NEAR(warm.t, fresh.t, 1e-7 * (1.0 + fresh.t));
    }
  EXPECT_GT(used, 30);
  EXPECT_EQ(coldRestarts, 0);
}

