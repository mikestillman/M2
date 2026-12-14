// Tests for M2::polyhedra::regularTriangulation (polyhedra/regular-triangulation.hpp):
// regular triangulations of point and vector configurations from height
// levels, with the symbolic index tie-break.
//
// Besides fixed expected answers (the examples in the notes), the results
// are checked independently:
//   - point configurations: the cells form a pseudomanifold whose boundary
//     faces lie on the boundary of conv, and sum |det v_S| over the cells is
//     the same for every choice of heights (it is the normalized volume);
//   - complete fans: every codimension-1 face lies in exactly two cells, on
//     opposite sides;
//   - the one-call FRST (heights (1; h)) equals the per-facet computation.
// Every call goes through both arithmetics (__int128, when available and
// within its bound, and FLINT fmpz), which must agree.

#include <algorithm>  // for std::sort, std::remove, std::shuffle, std::min
#include <cstdint>    // for int64_t, INT64_MAX
#include <cstdlib>    // for std::abs
#include <map>        // for std::map
#include <random>     // for std::mt19937, std::uniform_int_distribution
#include <set>        // for std::set
#include <stdexcept>  // for std::invalid_argument
#include <string>     // for std::string
#include <utility>    // for std::swap
#include <vector>     // for std::vector

#include <gtest/gtest.h>      // for TEST, EXPECT_*, ASSERT_*
#include <M2/math-include.h>  // for mpz_t, and mpz arithmetic

#include "error.h"                              // for error, error_message
#include "exceptions.hpp"                       // for exc::engine_error, exc::overflow_exception
#include "interface/polyhedra.h"                // for rawRegularTriangulation
#include "matrices/matrix-con.hpp"              // for MatrixConstructor
#include "matrices/matrix.hpp"                  // for Matrix (n_rows, n_cols, elem, get_ring)
#include "polyhedra/regular-triangulation.hpp"  // for regularTriangulation, regularTriangulationIncremental,
                                                //     RegularTriangulationAlgorithm,
                                                //     RegularTriangulationArithmetic,
                                                //     regularTriangulationHasInt128
#include "polyhedra/zz-matrix-conversions.hpp"  // for toInt64RowMajor, columnsToMatrix
#include "rings/ZZ.hpp"                         // for RingZZ (from_long, from_int, make_FreeModule)
#include "rings/ZZp.hpp"                        // for Z_mod::create
#include "rings/ring.hpp"                       // for Ring, globalZZ
#include "rings/ringelem.hpp"                   // for ring_elem::get_mpz

using M2::polyhedra::regularTriangulation;
using M2::polyhedra::regularTriangulationIncremental;
using M2::polyhedra::RegularTriangulationAlgorithm;
using M2::polyhedra::RegularTriangulationArithmetic;
using M2::polyhedra::regularTriangulationHasInt128;

namespace {

using Cells = std::vector<std::vector<int>>;
using Column = std::vector<int64_t>;

// Calls regularTriangulation (or, if incremental, regularTriangulationIncremental)
// with V given as a list of columns and H as a list of height levels, with
// the given arithmetic.
Cells regTriWith(RegularTriangulationArithmetic arith,
                 const std::vector<Column>& cols,
                 const std::vector<std::vector<int64_t>>& levels,
                 bool incremental = false)
{
  const int n = static_cast<int>(cols.size());
  const int r = static_cast<int>(cols[0].size());
  std::vector<int64_t> V(static_cast<size_t>(r) * n);
  for (int j = 0; j < n; j++)
    for (int i = 0; i < r; i++) V[i * n + j] = cols[j][i];
  std::vector<int64_t> H;
  for (const auto& lev : levels) H.insert(H.end(), lev.begin(), lev.end());
  const int k = static_cast<int>(levels.size());
  return incremental ? regularTriangulationIncremental(r, n, V, k, H, arith)
                     : regularTriangulation(r, n, V, k, H, arith);
}

// The same, with the default (Automatic) arithmetic.  Also runs the fmpz
// path, and the __int128 path if it applies, of both algorithms, and checks
// that all agree.
Cells regTri(const std::vector<Column>& cols,
             const std::vector<std::vector<int64_t>>& levels)
{
  Cells T = regTriWith(RegularTriangulationArithmetic::Automatic, cols, levels);
  for (bool incremental : {false, true})
    {
      EXPECT_EQ(regTriWith(RegularTriangulationArithmetic::Fmpz, cols, levels, incremental), T)
          << (incremental ? "incremental" : "subset");
      if (regularTriangulationHasInt128())
        {
          try
            {
              EXPECT_EQ(regTriWith(RegularTriangulationArithmetic::Int128, cols, levels, incremental),
                        T)
                  << (incremental ? "incremental" : "subset");
          } catch (const exc::overflow_exception&)
            {
              // outside the __int128 bound: only fmpz applies
            }
        }
    }
  EXPECT_EQ(regTriWith(RegularTriangulationArithmetic::Automatic, cols, levels, true), T)
      << "incremental";
  return T;
}

// Determinant of the matrix with the given columns (small entries only).
int64_t det(const std::vector<Column>& cols)
{
  const int m = static_cast<int>(cols.size());
  std::vector<int64_t> a(m * m);
  for (int i = 0; i < m; i++)
    for (int j = 0; j < m; j++) a[i * m + j] = cols[j][i];
  int64_t sgn = 1, prev = 1;
  for (int k = 0; k < m - 1; k++)
    {
      if (a[k * m + k] == 0)
        {
          int i = k + 1;
          while (i < m and a[i * m + k] == 0) i++;
          if (i == m) return 0;
          for (int j = 0; j < m; j++) std::swap(a[k * m + j], a[i * m + j]);
          sgn = -sgn;
        }
      for (int i = k + 1; i < m; i++)
        for (int j = k + 1; j < m; j++)
          a[i * m + j] =
              (a[i * m + j] * a[k * m + k] - a[i * m + k] * a[k * m + j]) / prev;
      prev = a[k * m + k];
    }
  return sgn * a[m * m - 1];
}

int sign(int64_t a) { return (a > 0) - (a < 0); }

int64_t volume(const std::vector<Column>& cols, const Cells& cells)
{
  int64_t vol = 0;
  for (const auto& S : cells)
    {
      std::vector<Column> vs;
      for (int s : S) vs.push_back(cols[s]);
      vol += std::abs(det(vs));
    }
  return vol;
}

// For each codimension-1 face F of a cell (r-1 indices), the side on which
// the cell lies: sign det(v_F, v_opposite).  Each face is in at most 2 cells.
std::map<std::vector<int>, std::vector<int>> faceSides(
    const std::vector<Column>& cols,
    const Cells& cells)
{
  std::map<std::vector<int>, std::vector<int>> sides;
  for (const auto& S : cells)
    for (size_t omit = 0; omit < S.size(); omit++)
      {
        std::vector<int> F;
        std::vector<Column> vs;
        for (size_t c = 0; c < S.size(); c++)
          if (c != omit)
            {
              F.push_back(S[c]);
              vs.push_back(cols[S[c]]);
            }
        vs.push_back(cols[S[omit]]);
        sides[F].push_back(sign(det(vs)));
      }
  return sides;
}

// Every cell is a basis; every face is in two cells on opposite sides, or in
// one cell and (if allowBoundary) on the boundary of pos/conv of all columns.
void expectPseudomanifold(const std::vector<Column>& cols,
                          const Cells& cells,
                          bool allowBoundary)
{
  ASSERT_FALSE(cells.empty());
  for (const auto& S : cells)
    {
      std::vector<Column> vs;
      for (int s : S) vs.push_back(cols[s]);
      EXPECT_NE(det(vs), 0);
    }
  for (const auto& [F, sides] : faceSides(cols, cells))
    {
      ASSERT_LE(sides.size(), 2u);
      if (sides.size() == 2)
        {
          EXPECT_EQ(sides[0] + sides[1], 0) << "two cells on the same side";
          continue;
        }
      ASSERT_TRUE(allowBoundary) << "a face of a complete fan in only one cell";
      for (const auto& v : cols)
        {
          std::vector<Column> vs;
          for (int f : F) vs.push_back(cols[f]);
          vs.push_back(v);
          EXPECT_NE(sign(det(vs)), -sides[0]) << "boundary face not on the boundary";
        }
    }
}

// The unit square, homogenized: p_1..p_4 of the notes (0-based here).
const std::vector<Column> square = {{1, 0, 0}, {1, 1, 0}, {1, 0, 1}, {1, 1, 1}};

// The unit cube, homogenized.
std::vector<Column> cube()
{
  std::vector<Column> cols;
  for (int x = 0; x < 2; x++)
    for (int y = 0; y < 2; y++)
      for (int z = 0; z < 2; z++) cols.push_back({1, x, y, z});
  return cols;
}

}  // namespace

TEST(RegularTriangulation, SquareIndexTieBreak)
{
  // Example 1 of the notes: h = w = 0, only the index decides.
  Cells expected = {{0, 1, 2}, {1, 2, 3}};
  EXPECT_EQ(regTri(square, {}), expected);
  EXPECT_EQ(regTri(square, {{0, 0, 0, 0}, {0, 0, 0, 0}}), expected);
}

TEST(RegularTriangulation, SquareHeightsDecide)
{
  // Example 2 of the notes: h = (0,1,0,0) raises p_2 (index 1).
  Cells expected = {{0, 1, 3}, {0, 2, 3}};
  EXPECT_EQ(regTri(square, {{0, 1, 0, 0}}), expected);
  // w is not used when h decides
  EXPECT_EQ(regTri(square, {{0, 1, 0, 0}, {0, 0, 0, 7}}), expected);
  // w breaks the tie of h = 0
  EXPECT_EQ(regTri(square, {{0, 0, 0, 0}, {0, 1, 0, 0}}), expected);
}

TEST(RegularTriangulation, AffineHeightsAreInertForPointConfigurations)
{
  // h_j = 2 + 3x - y is affine on the square: same as no heights
  EXPECT_EQ(regTri(square, {{2, 5, 1, 4}}), regTri(square, {}));
  EXPECT_EQ(regTri(square, {{2, 5, 1, 4}, {0, 1, 0, 0}}),
            regTri(square, {{0, 1, 0, 0}}));
}

TEST(RegularTriangulation, NonFine)
{
  // the square plus its center (2*center = (2,1,1)), center lifted high: not
  // used.  Coordinates doubled so the center is a lattice point.
  std::vector<Column> cols = {{1, 0, 0}, {1, 2, 0}, {1, 0, 2}, {1, 2, 2}, {1, 1, 1}};
  Cells T = regTri(cols, {{0, 0, 0, 0, 5}});
  EXPECT_EQ(T, (Cells{{0, 1, 2}, {1, 2, 3}}));
  // center lifted low: 4 cells around it
  T = regTri(cols, {{0, 0, 0, 0, -5}});
  EXPECT_EQ(T, (Cells{{0, 1, 4}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4}}));
  // center at height 0 (on the flat square): the index tie-break lifts it
  // least (largest index), so it is used
  EXPECT_EQ(regTri(cols, {{0, 0, 0, 0, 0}}), T);
}

TEST(RegularTriangulation, CubeVariousHeights)
{
  const auto C = cube();  // index = 4x + 2y + z
  std::vector<std::vector<std::vector<int64_t>>> heightChoices = {
      {},                                 // index only
      {{0, 0, 0, 0, 0, 0, 0, 0}},         // constant
      {{1, 2, 3, 4, 5, 6, 7, 8}},         // affine (= 1 + 4x + 2y + z)
      {{0, 0, 0, 0, 0, 0, 1, 1}},         // fold: x*y
      {{0, 0, 0, 0, 0, 0, 1, 1}, {0, 0, 0, 1, 0, 0, 0, 0}},
      {{0, 3, 1, 7, 2, 9, 4, 1}},         // generic-ish
  };
  for (const auto& H : heightChoices)
    {
      Cells T = regTri(C, H);
      EXPECT_EQ(volume(C, T), 6);
      expectPseudomanifold(C, T, true);
    }
  EXPECT_EQ(regTri(C, {{1, 2, 3, 4, 5, 6, 7, 8}}), regTri(C, {}));
}

TEST(RegularTriangulation, RandomPointConfigurations)
{
  // random 3-dimensional configurations (r = 4), heights with many ties
  std::mt19937 gen(12345);
  std::uniform_int_distribution<int> coord(-2, 2), ht(0, 2), npts(5, 10);
  for (int trial = 0; trial < 40; trial++)
    {
      int n = npts(gen);
      std::set<Column> seen;
      std::vector<Column> cols;
      while (static_cast<int>(cols.size()) < n)
        {
          Column p = {1, coord(gen), coord(gen), coord(gen)};
          if (seen.insert(p).second) cols.push_back(p);
        }
      // skip rank-deficient configurations
      bool rankOK = false;
      for (int a = 0; a < n and not rankOK; a++)
        for (int b = a + 1; b < n and not rankOK; b++)
          for (int c = b + 1; c < n and not rankOK; c++)
            for (int d = c + 1; d < n and not rankOK; d++)
              rankOK = det({cols[a], cols[b], cols[c], cols[d]}) != 0;
      if (not rankOK) continue;
      std::vector<int64_t> h(n), w(n);
      for (int j = 0; j < n; j++)
        {
          h[j] = ht(gen);
          w[j] = ht(gen);
        }
      Cells T0 = regTri(cols, {});
      int64_t vol = volume(cols, T0);
      expectPseudomanifold(cols, T0, true);
      for (const auto& H : std::vector<std::vector<std::vector<int64_t>>>{
               {h}, {h, w}, {w, h}})
        {
          Cells T = regTri(cols, H);
          EXPECT_EQ(volume(cols, T), vol);
          expectPseudomanifold(cols, T, true);
        }
    }
}

TEST(RegularTriangulation, ReflexivePolygonFan)
{
  // Example 3 of the notes: a vector configuration
  std::vector<Column> V = {{1, 0}, {1, 1}, {0, 1}, {-1, -1}};
  Cells T = regTri(V, {{1, 1, 1, 1}});
  EXPECT_EQ(T, (Cells{{0, 1}, {0, 3}, {1, 2}, {2, 3}}));
  expectPseudomanifold(V, T, false);
  // invalid heights: no cells
  EXPECT_TRUE(regTri(V, {{-1, -1, -1, -1}}).empty());
  // h = 0 is on the boundary of the valid cone; the index level makes it
  // valid, so we get a complete fan
  T = regTri(V, {});
  expectPseudomanifold(V, T, false);
}

TEST(RegularTriangulation, OneCallFRSTEqualsPerFacet)
{
  // Q = [-1,1]^3 (reflexive).  Its rays: the lattice points of Q other than
  // the origin and the facet centers (8 vertices, 12 edge midpoints).
  std::vector<Column> rays;
  for (int x = -1; x <= 1; x++)
    for (int y = -1; y <= 1; y++)
      for (int z = -1; z <= 1; z++)
        {
          int nz = (x != 0) + (y != 0) + (z != 0);
          if (nz >= 2) rays.push_back({x, y, z});
        }
  const int m = static_cast<int>(rays.size());
  ASSERT_EQ(m, 20);
  std::mt19937 gen(777);
  std::uniform_int_distribution<int> ht(0, 3);
  for (int trial = 0; trial < 10; trial++)
    {
      std::vector<int64_t> h(m);
      for (auto& x : h) x = ht(gen);
      // one call: levels (1; h)
      Cells oneCall = regTri(rays, {std::vector<int64_t>(m, 1), h});
      expectPseudomanifold(rays, oneCall, false);
      // per facet: the rays with coordinate i equal to e (= +-1); the facet's
      // rays are homogeneous coordinates (<u_F, rho> = 1)
      Cells perFacet;
      for (int i = 0; i < 3; i++)
        for (int e : {-1, 1})
          {
            std::vector<int> idx;
            for (int j = 0; j < m; j++)
              if (rays[j][i] == e) idx.push_back(j);
            std::vector<Column> P;
            std::vector<int64_t> hF;
            for (int j : idx)
              {
                P.push_back(rays[j]);
                hF.push_back(h[j]);
              }
            for (const auto& S : regTri(P, {hF}))
              {
                std::vector<int> G;
                for (int s : S) G.push_back(idx[s]);
                perFacet.push_back(G);
              }
          }
      std::sort(perFacet.begin(), perFacet.end());
      EXPECT_EQ(oneCall, perFacet);
    }
}

TEST(RegularTriangulation, IncrementalAgreesWithSubset)
{
  // Random small point and vector configurations in dimensions 1 to 4, with
  // 0 to 2 height levels with many ties (and, for vector configurations,
  // often a constant first level, so that the heights are valid; otherwise
  // they are often not, and both algorithms must give no cells).  regTri
  // compares the two algorithms, in both arithmetics.
  std::mt19937 gen(2026);
  auto pick = [&gen](int lo, int hi) {
    return std::uniform_int_distribution<int>(lo, hi)(gen);
  };
  int numTrials = 0, numEmpty = 0, numNonFine = 0;
  for (int trial = 0; trial < 3000; trial++)
    {
      const bool point = pick(0, 1) == 0;
      const int d = std::vector<int>{1, 2, 2, 3, 3, 4}[pick(0, 5)];
      const int B = pick(1, 2);
      // all lattice points of [-B, B]^d (without 0 for a vector configuration)
      std::vector<Column> pts{Column(d, -B)};
      while (true)
        {
          Column p = pts.back();
          int i = 0;
          while (i < d and p[i] == B) p[i++] = -B;
          if (i == d) break;
          p[i]++;
          pts.push_back(p);
        }
      if (not point)
        pts.erase(std::remove(pts.begin(), pts.end(), Column(d, 0)), pts.end());
      std::shuffle(pts.begin(), pts.end(), gen);
      const int n = pick(d + 1, std::min<int>(static_cast<int>(pts.size()), 10));
      std::vector<Column> cols;
      for (int j = 0; j < n; j++)
        {
          Column c = pts[j];
          if (point) c.insert(c.begin(), 1);
          cols.push_back(c);
        }
      const int r = static_cast<int>(cols[0].size());
      // skip configurations of rank < r
      bool spans = true;
      try
        {
          regTriWith(RegularTriangulationArithmetic::Fmpz, cols, {});
      } catch (const exc::engine_error&)
        {
          spans = false;
        }
      if (not spans) continue;
      std::vector<std::vector<int64_t>> H;
      if (not point and pick(0, 1) == 0) H.push_back(std::vector<int64_t>(n, 1));
      const int k = std::vector<int>{0, 1, 1, 2}[pick(0, 3)];
      for (int l = 0; l < k; l++)
        {
          std::vector<int64_t> lev;
          for (int j = 0; j < n; j++)
            lev.push_back(std::vector<int64_t>{0, 0, 1, 2, -1, 3}[pick(0, 5)]);
          H.push_back(lev);
        }
      const Cells T = regTri(cols, H);
      numTrials++;
      if (T.empty())
        numEmpty++;
      else
        {
          std::set<int> used;
          for (const auto& S : T) used.insert(S.begin(), S.end());
          if (static_cast<int>(used.size()) < n) numNonFine++;
        }
      if (::testing::Test::HasFailure())
        {
          ADD_FAILURE() << "first disagreement at trial " << trial << ", r = " << r
                        << ", n = " << n;
          return;
        }
    }
  // the cases are varied: some have no cells, some are not fine
  EXPECT_GT(numTrials, 2000);
  EXPECT_GT(numEmpty, 50);
  EXPECT_GT(numNonFine, 50);
}

TEST(RegularTriangulation, Errors)
{
  // repeated column
  EXPECT_THROW(regTri({{1, 0, 0}, {1, 1, 0}, {1, 0, 0}, {1, 0, 1}}, {}),
               exc::engine_error);
  // rank < r
  EXPECT_THROW(regTri({{1, 0, 0}, {1, 1, 0}, {1, 2, 0}}, {}),
               exc::engine_error);
  // the same for the incremental algorithm (regTri stops at the first throw)
  EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Automatic,
                          {{1, 0, 0}, {1, 1, 0}, {1, 0, 0}, {1, 0, 1}}, {}, true),
               exc::engine_error);
  EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Automatic,
                          {{1, 0, 0}, {1, 1, 0}, {1, 2, 0}}, {}, true),
               exc::engine_error);
  // sizes
  EXPECT_THROW(regularTriangulation(2, 2, {1, 0, 0}, 0, {}),
               exc::engine_error);
  EXPECT_THROW(regularTriangulation(2, 2, {1, 0, 0, 1}, 1, {0}),
               exc::engine_error);
  EXPECT_THROW(regularTriangulationIncremental(2, 2, {1, 0, 0}, 0, {}),
               exc::engine_error);
  EXPECT_THROW(regularTriangulationIncremental(2, 2, {1, 0, 0, 1}, 1, {0}),
               exc::engine_error);
  // too large for the __int128 bound: an error only if __int128 is forced
  const int64_t big = int64_t(1) << 40;
  std::vector<Column> bigCols = {{1, 0, 0, 0}, {1, big, 0, 0}, {1, 0, big, 0},
                                 {1, 0, 0, big}, {1, big, big, big}};
  for (bool incremental : {false, true})
    if (regularTriangulationHasInt128())
      EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Int128, bigCols, {}, incremental),
                   exc::overflow_exception);
    else
      EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Int128, bigCols, {}, incremental),
                   exc::engine_error);
  EXPECT_NO_THROW(regTri(bigCols, {}));
  // heights alone may be large and stay within the bound
  if (regularTriangulationHasInt128())
    EXPECT_NO_THROW(
        regTriWith(RegularTriangulationArithmetic::Int128, square, {{0, 0, 0, big}}));
}

TEST(RegularTriangulation, LargeEntriesUseFmpz)
{
  // Scaling all of V and H by the same t > 0 does not change the output
  // (each f_{S,q} is multiplied by t, and the index level is unchanged).
  // With t = 2^40 the minors are far beyond 128 bits, so Automatic uses
  // fmpz; the answer must equal the one for t = 1.
  constexpr int64_t t = int64_t(1) << 40;
  std::mt19937 gen(4242);
  std::uniform_int_distribution<int> coord(-2, 2), ht(0, 2);
  auto scale = [](std::vector<Column> cols) {
    for (auto& c : cols)
      for (auto& x : c) x *= t;
    return cols;
  };
  auto scaleH = [](std::vector<std::vector<int64_t>> H) {
    for (auto& lev : H)
      for (auto& x : lev) x *= t;
    return H;
  };
  // the cube, with heights giving ties
  const auto C = cube();
  if (regularTriangulationHasInt128())
    EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Int128, scale(C), {}),
                 exc::overflow_exception);
  for (const auto& H : std::vector<std::vector<std::vector<int64_t>>>{
           {}, {{0, 0, 0, 0, 0, 0, 1, 1}}, {{0, 3, 1, 7, 2, 9, 4, 1}}})
    EXPECT_EQ(regTri(scale(C), scaleH(H)), regTri(C, H));
  // random configurations
  for (int trial = 0; trial < 10; trial++)
    {
      std::set<Column> seen;
      std::vector<Column> cols;
      while (cols.size() < 8)
        {
          Column p = {1, coord(gen), coord(gen), coord(gen)};
          if (seen.insert(p).second) cols.push_back(p);
        }
      std::vector<int64_t> h(cols.size());
      for (auto& x : h) x = ht(gen);
      Cells T;
      try
        {
          T = regTri(cols, {h});
      } catch (const exc::engine_error&)
        {
          continue;  // rank < 4
        }
      EXPECT_EQ(regTri(scale(cols), scaleH({h})), T);
    }
}

// ===========================================================================
// The engine-matrix level: regularTriangulation(const Matrix*, const Matrix*)
// and the conversions in polyhedra/zz-matrix-conversions.hpp.
// ===========================================================================

namespace {

// A matrix over ZZ (or over R) with small entries, given by its rows, which
// must all have the same length (at least one row; see zeroRowMatrix).
// (Entries are int, since from_long takes a long, which may be 32 bits;
// large entries are made with mpz, as in powerOfTwoMatrix.)
const Matrix* makeMatrix(const std::vector<std::vector<int>>& rows,
                         const Ring* R = globalZZ)
{
  if (rows.empty())
    throw std::invalid_argument("makeMatrix: no rows; use zeroRowMatrix");
  const size_t ncols = rows[0].size();
  for (const auto& row : rows)
    if (row.size() != ncols)
      throw std::invalid_argument("makeMatrix: rows of different lengths");
  MatrixConstructor mat(R->make_FreeModule(static_cast<int>(rows.size())),
                        static_cast<int>(ncols));
  for (size_t i = 0; i < rows.size(); i++)
    for (size_t j = 0; j < ncols; j++)
      mat.set_entry(static_cast<int>(i), static_cast<int>(j), R->from_long(rows[i][j]));
  return mat.to_matrix();
}

// The 0 x n matrix over ZZ (e.g. no height levels).
const Matrix* zeroRowMatrix(int n)
{
  MatrixConstructor mat(globalZZ->make_FreeModule(0), n);
  return mat.to_matrix();
}

// The columns of a matrix over ZZ with small entries.
Cells matrixColumns(const Matrix* M)
{
  Cells cols(M->n_cols());
  for (int j = 0; j < M->n_cols(); j++)
    for (int i = 0; i < M->n_rows(); i++)
      cols[j].push_back(static_cast<int>(mpz_get_si(M->elem(i, j).get_mpz())));
  return cols;
}

// The 1 x 1 matrix over ZZ with entry s * 2^e + a.
const Matrix* powerOfTwoMatrix(int s, unsigned long e, long a)
{
  mpz_t z;
  mpz_init_set_si(z, s);
  mpz_mul_2exp(z, z, e);
  if (a >= 0)
    mpz_add_ui(z, z, static_cast<unsigned long>(a));
  else
    mpz_sub_ui(z, z, static_cast<unsigned long>(-a));
  MatrixConstructor mat(globalZZ->make_FreeModule(1), 1);
  mat.set_entry(0, 0, globalZZ->from_int(z));
  mpz_clear(z);
  return mat.to_matrix();
}

}  // namespace

TEST(RegularTriangulationMatrix, Examples)
{
  for (auto alg : {RegularTriangulationAlgorithm::Incremental, RegularTriangulationAlgorithm::Subset})
    {
      // the square (Examples 1 and 2 of the notes); rows of V are coordinates
      const Matrix* V = makeMatrix({{1, 1, 1, 1}, {0, 1, 0, 1}, {0, 0, 1, 1}});
      const Matrix* T = regularTriangulation(V, zeroRowMatrix(4), alg);
      EXPECT_EQ(T->n_rows(), 3);
      EXPECT_EQ(T->get_ring(), globalZZ);
      EXPECT_EQ(matrixColumns(T), (Cells{{0, 1, 2}, {1, 2, 3}}));
      T = regularTriangulation(V, makeMatrix({{0, 1, 0, 0}}), alg);
      EXPECT_EQ(matrixColumns(T), (Cells{{0, 1, 3}, {0, 2, 3}}));
      // the reflexive polygon fan (Example 3), and invalid heights: no cells
      const Matrix* W = makeMatrix({{1, 1, 0, -1}, {0, 1, 1, -1}});
      T = regularTriangulation(W, makeMatrix({{1, 1, 1, 1}}), alg);
      EXPECT_EQ(matrixColumns(T), (Cells{{0, 1}, {0, 3}, {1, 2}, {2, 3}}));
      T = regularTriangulation(W, makeMatrix({{-1, -1, -1, -1}}), alg);
      EXPECT_EQ(T->n_rows(), 2);
      EXPECT_EQ(T->n_cols(), 0);
    }
}

TEST(RegularTriangulationMatrix, Errors)
{
  const Matrix* V = makeMatrix({{1, 1, 1, 1}, {0, 1, 0, 1}, {0, 0, 1, 1}});
  // H with the wrong number of columns
  EXPECT_THROW(regularTriangulation(V, makeMatrix({{0, 0, 0}})),
               exc::engine_error);
  // not over ZZ
  const Ring* Fp = Z_mod::create(101);
  EXPECT_THROW(regularTriangulation(
                   makeMatrix({{1, 1, 1, 1}, {0, 1, 0, 1}, {0, 0, 1, 1}}, Fp),
                   zeroRowMatrix(4)),
               exc::engine_error);
  EXPECT_THROW(regularTriangulation(V, makeMatrix({{0, 0, 0, 0}}, Fp)),
               exc::engine_error);
  // repeated column, rank < r (from the core function)
  EXPECT_THROW(regularTriangulation(
                   makeMatrix({{1, 1, 1}, {0, 1, 0}, {0, 0, 0}}),
                   zeroRowMatrix(3)),
               exc::engine_error);
  // an entry too large for int64_t (2^70, in H)
  mpz_t z;
  mpz_init_set_ui(z, 1);
  mpz_mul_2exp(z, z, 70);
  MatrixConstructor big(globalZZ->make_FreeModule(1), 4);
  big.set_entry(0, 2, globalZZ->from_int(z));
  mpz_clear(z);
  EXPECT_THROW(regularTriangulation(V, big.to_matrix()), exc::engine_error);
}

TEST(RegularTriangulationMatrix, ToInt64RowMajor)
{
  using M2::polyhedra::toInt64RowMajor;
  EXPECT_EQ(toInt64RowMajor(makeMatrix({{1, -2, 3}, {4, 5, -6}}), "M"),
            (std::vector<int64_t>{1, -2, 3, 4, 5, -6}));
  EXPECT_TRUE(toInt64RowMajor(zeroRowMatrix(3), "M").empty());
  // the limits: |entry| < 2^63
  EXPECT_EQ(toInt64RowMajor(powerOfTwoMatrix(1, 63, -1), "M"),
            (std::vector<int64_t>{INT64_MAX}));
  EXPECT_EQ(toInt64RowMajor(powerOfTwoMatrix(-1, 63, 1), "M"),
            (std::vector<int64_t>{-INT64_MAX}));
  EXPECT_THROW(toInt64RowMajor(powerOfTwoMatrix(1, 63, 0), "M"), exc::engine_error);
  EXPECT_THROW(toInt64RowMajor(powerOfTwoMatrix(-1, 63, 0), "M"), exc::engine_error);
  EXPECT_THROW(toInt64RowMajor(powerOfTwoMatrix(1, 100, 0), "M"), exc::engine_error);
  // not over ZZ
  EXPECT_THROW(toInt64RowMajor(makeMatrix({{1}}, Z_mod::create(7)), "M"),
               exc::engine_error);
}

TEST(RegularTriangulationMatrix, ColumnsToMatrix)
{
  using M2::polyhedra::columnsToMatrix;
  const Matrix* M = columnsToMatrix(2, {{0, 1}, {2, 3}, {5, 4}});
  EXPECT_EQ(M->n_rows(), 2);
  EXPECT_EQ(M->n_cols(), 3);
  EXPECT_EQ(matrixColumns(M), (Cells{{0, 1}, {2, 3}, {5, 4}}));
  M = columnsToMatrix(3, {});
  EXPECT_EQ(M->n_rows(), 3);
  EXPECT_EQ(M->n_cols(), 0);
  EXPECT_THROW(columnsToMatrix(2, {{0, 1, 2}}), exc::engine_error);
}

namespace M2::testing {
extern bool interruptRequested;  // in M2-cpp-replacement.cpp
}

TEST(RegularTriangulation, Interrupted)
{
  // the interrupt flag is checked at the first subset, so a small input is
  // enough; the flag is reset even if an expectation fails
  struct ResetFlag
  {
    ~ResetFlag() { M2::testing::interruptRequested = false; }
  } reset;
  M2::testing::interruptRequested = true;
  EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Automatic, square, {}),
               exc::engine_error);
  EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Fmpz, square, {}),
               exc::engine_error);
  EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Automatic, square, {}, true),
               exc::engine_error);
  EXPECT_THROW(regTriWith(RegularTriangulationArithmetic::Fmpz, square, {}, true),
               exc::engine_error);
  const Matrix* V = makeMatrix({{1, 1, 1, 1}, {0, 1, 0, 1}, {0, 0, 1, 1}});
  EXPECT_THROW(regularTriangulation(V, zeroRowMatrix(4)), exc::engine_error);
  M2::testing::interruptRequested = false;
  EXPECT_EQ(regTri(square, {}), (Cells{{0, 1, 2}, {1, 2, 3}}));
}

// ===========================================================================
// The interface function rawRegularTriangulation (interface/polyhedra.h):
// errors become a null result and an engine error message.
// ===========================================================================

namespace {

// The engine error message, if there is one (reading it clears it).
std::string consumeEngineErrorMessage()
{
  if (not error()) return "";
  return std::string(error_message());
}

}  // namespace

TEST(RegularTriangulationRaw, Example)
{
  consumeEngineErrorMessage();
  const Matrix* V = makeMatrix({{1, 1, 1, 1}, {0, 1, 0, 1}, {0, 0, 1, 1}});
  for (int algorithm : {0, 1})
    {
      const Matrix* T = rawRegularTriangulation(V, makeMatrix({{0, 1, 0, 0}}), algorithm);
      ASSERT_NE(T, nullptr);
      EXPECT_EQ(matrixColumns(T), (Cells{{0, 1, 3}, {0, 2, 3}}));
      EXPECT_EQ(consumeEngineErrorMessage(), "");
    }
}

TEST(RegularTriangulationRaw, ErrorsGiveNull)
{
  consumeEngineErrorMessage();
  const Matrix* V = makeMatrix({{1, 1, 1, 1}, {0, 1, 0, 1}, {0, 0, 1, 1}});
  // H with the wrong number of columns
  EXPECT_EQ(rawRegularTriangulation(V, makeMatrix({{0, 0, 0}}), 0), nullptr);
  std::string msg = consumeEngineErrorMessage();
  EXPECT_NE(msg.find("same number of columns"), std::string::npos) << msg;
  // a repeated column
  EXPECT_EQ(rawRegularTriangulation(makeMatrix({{1, 1, 1}, {0, 1, 0}, {0, 0, 0}}),
                                    zeroRowMatrix(3), 0),
            nullptr);
  msg = consumeEngineErrorMessage();
  EXPECT_NE(msg.find("are equal"), std::string::npos) << msg;
  // an unknown algorithm
  EXPECT_EQ(rawRegularTriangulation(V, makeMatrix({{0, 1, 0, 0}}), 2), nullptr);
  msg = consumeEngineErrorMessage();
  EXPECT_NE(msg.find("expected algorithm"), std::string::npos) << msg;
  // interrupted
  struct ResetFlag
  {
    ~ResetFlag() { M2::testing::interruptRequested = false; }
  } reset;
  M2::testing::interruptRequested = true;
  EXPECT_EQ(rawRegularTriangulation(V, zeroRowMatrix(4), 0), nullptr);
  msg = consumeEngineErrorMessage();
  EXPECT_NE(msg.find("interrupted"), std::string::npos) << msg;
}
