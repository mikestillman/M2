// Tests for M2::cytools::regularTriangulation (cytools/regular-triangulation.hpp):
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

#include <algorithm>
#include <cstdint>
#include <map>
#include <random>
#include <set>
#include <stdexcept>
#include <utility>
#include <vector>

#include <gtest/gtest.h>

#include "cytools/regular-triangulation.hpp"

using M2::cytools::regularTriangulation;

namespace {

using Cells = std::vector<std::vector<int>>;
using Column = std::vector<int64_t>;

// Calls regularTriangulation with V given as a list of columns and H as a
// list of height levels.
Cells regTri(const std::vector<Column>& cols,
             const std::vector<std::vector<int64_t>>& levels)
{
  const int n = static_cast<int>(cols.size());
  const int r = static_cast<int>(cols[0].size());
  std::vector<int64_t> V(static_cast<size_t>(r) * n);
  for (int j = 0; j < n; j++)
    for (int i = 0; i < r; i++) V[i * n + j] = cols[j][i];
  std::vector<int64_t> H;
  for (const auto& lev : levels) H.insert(H.end(), lev.begin(), lev.end());
  return regularTriangulation(r, n, V, static_cast<int>(levels.size()), H);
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

TEST(RegularTriangulation, Errors)
{
  // repeated column
  EXPECT_THROW(regTri({{1, 0, 0}, {1, 1, 0}, {1, 0, 0}, {1, 0, 1}}, {}),
               std::invalid_argument);
  // rank < r
  EXPECT_THROW(regTri({{1, 0, 0}, {1, 1, 0}, {1, 2, 0}}, {}),
               std::invalid_argument);
  // sizes
  EXPECT_THROW(regularTriangulation(2, 2, {1, 0, 0}, 0, {}),
               std::invalid_argument);
  EXPECT_THROW(regularTriangulation(2, 2, {1, 0, 0, 1}, 1, {0}),
               std::invalid_argument);
  // too large for 128 bits
  const int64_t big = int64_t(1) << 40;
  EXPECT_THROW(regTri({{1, 0, 0, 0}, {1, big, 0, 0}, {1, 0, big, 0},
                       {1, 0, 0, big}, {1, big, big, big}},
                      {}),
               std::overflow_error);
  // ... but heights alone may be large
  EXPECT_NO_THROW(regTri(square, {{0, 0, 0, big}}));
}
