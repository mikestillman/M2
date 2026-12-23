// Copyright 2026.  The Macaulay2 authors.
//
// The incremental (beneath-beyond) algorithm for the regular triangulation
// from heights: regular-triangulation.tex, the section "An incremental
// algorithm".  Same input, output and tie-break as the subset algorithm
// (regular-triangulation.cpp); see regular-triangulation.hpp.
//
// References:
//   - The beneath-beyond theorem (which facets of a polytope change when a
//     point is added): B. Grünbaum, Convex Polytopes (Wiley, 1967; 2nd ed.
//     Springer, 2003), Section 5.2.
//   - Beneath-beyond as a convex hull algorithm in dimension d:
//     R. Seidel, A convex hull algorithm optimal for point sets in even
//     dimensions, M.Sc. thesis, Univ. of British Columbia, 1981 (Tech.
//     Report 81-14); textbook account: H. Edelsbrunner, Algorithms in
//     Combinatorial Geometry (Springer, 1987), Section 8.4.  M. Kallay, The
//     complexity of incremental convex hull algorithms in R^d, Inform.
//     Process. Lett. 19 (1984) 197, is often cited with it.
//   - Regular triangulations as the lower faces of the lifted
//     configuration: Gelfand, Kapranov and Zelevinsky; see J. De Loera,
//     J. Rambau and F. Santos, Triangulations (Springer, 2010).
//   - The ghost cells (the "infinite vertex"), and incremental regular and
//     Delaunay triangulations in general dimension, as in CGAL:
//     J.-D. Boissonnat, O. Devillers and S. Hornus, Incremental construction
//     of the Delaunay triangulation and the Delaunay graph in medium
//     dimension, Proc. SoCG 2009, 208-216.
//
// The points are inserted one at a time into a triangulation of the lifted
// cone pos(vhat_j, e_{r+1}), whose lower facets are the cells.  Besides the
// cells (the "real" cells S, |S| = r, D_S != 0) we keep a "ghost" cell
// F u {inf} for each boundary facet F of the current triangulation (a face
// of exactly one real cell).  Real and ghost cells together form a closed
// pseudomanifold: each face (cell minus one vertex) is in exactly two of
// them.  Inserting q:
//   R       = the cells in conflict with q:
//               a real cell S   if f_{S,q} < 0 (q is below the lifted cell);
//               a ghost F u inf if q is strictly outside the facet
//                               hyperplane span(F), or on it with
//                               f_{S,q} < 0, S the real cell containing F;
//   horizon = the faces with exactly one of their two cells in R;
//   then the cells in R are removed, and for each horizon face G the cell
//   G u {q} is added (a ghost if inf is in G).
// R empty: q is in no cell.  R nonempty with empty horizon: the heights are
// not valid, and the result is empty.

#include <algorithm>  // for std::sort, std::upper_bound, std::find, std::binary_search
#include <cstddef>    // for size_t
#include <cstdint>    // for int64_t
#include <map>        // for std::map
#include <utility>    // for std::pair, std::move
#include <vector>     // for std::vector

#include "exceptions.hpp"                              // for exc::engine_error
#include "interrupted.hpp"                             // for system_interrupted
#include "polyhedra/regular-triangulation-detail.hpp"  // for bareissDet, runRegularTriangulation
#include "polyhedra/regular-triangulation.hpp"         // for regularTriangulationIncremental

namespace M2::polyhedra {

namespace {

template <typename Arith>
class IncrementalComputation
{
  using Value = typename Arith::Value;
  using Buffer = typename Arith::Buffer;

 public:
  IncrementalComputation(int r,
                         int n,
                         const std::vector<int64_t>& V,
                         int k,
                         const std::vector<int64_t>& H)
      : mR(r),
        mN(n),
        mK(k),
        mInf(n),
        mV(static_cast<size_t>(r) * n),
        mH(static_cast<size_t>(k) * n),
        mScratch(static_cast<size_t>(r) * r),
        mTemps(NUM_TEMPS)
  {
    for (size_t i = 0; i < V.size(); i++) Arith::set_si(mV[i], V[i]);
    for (size_t i = 0; i < H.size(); i++) Arith::set_si(mH[i], H[i]);
    Arith::set_si(mTemps[ONE], int64_t{1});
  }

  std::vector<std::vector<int>> compute()
  {
    const std::vector<int> S0 = greedyBasis();
    start(S0);
    std::vector<bool> inS0(mN, false);
    for (int s : S0) inS0[s] = true;
    for (int q = 0; q < mN; q++)
      {
        if (system_interrupted())
          throw exc::engine_error("regularTriangulation: interrupted");
        if (inS0[q]) continue;
        if (not insert(q)) return {};  // the heights are not valid
      }
    std::vector<std::vector<int>> cells;
    for (const Cell& c : mCells)
      if (c.alive and not c.ghost) cells.push_back(c.verts);
    std::sort(cells.begin(), cells.end());
    return cells;
  }

 private:
  // indices into mTemps
  enum { ONE, VAL, TMP, NUM_TEMPS };

  struct Cell
  {
    // r sorted indices; a ghost F u {inf} has mInf (= n) in the last place
    std::vector<int> verts;
    // nbr[i] = the other cell containing the face verts - {verts[i]}
    std::vector<int> nbr;
    bool ghost = false;
    bool alive = true;
    int conflictMark = -1;  // the point q, while the cell is in R for q
    // A real cell: sign D_S, and data = (D_S, y_S(H_0), ..., y_S(H_{k-1})),
    // each y of length r+1, computed when first needed (yComputed).
    // A ghost F u {inf}: data = z_F, of length r: <z_F, x> = 0 is the
    // hyperplane span(F), and <z_F, v> > 0 for v in the cells.
    int sgnD = 0;
    std::vector<bool> yComputed;
    Buffer data;
  };

  const Value& v(int i, int j) const { return mV[static_cast<size_t>(i) * mN + j]; }
  const Value& h(int l, int j) const { return mH[static_cast<size_t>(l) * mN + j]; }

  // det of the m x m matrix in mScratch (row-major); mScratch is overwritten
  void det(Value& d, int m)
  {
    if (m == 0)
      Arith::set_si(d, int64_t{1});
    else
      detail::bareissDet<Arith>(d, mScratch.data(), m, mTemps[TMP], mTemps[ONE]);
  }

  ////////////////////////////////////////////////////////////////////////
  // The start: the first basis S_0 (greedily, in index order), the cell S_0,
  // and its r ghosts.
  ////////////////////////////////////////////////////////////////////////

  // Whether v_j, j in cols (at most r of them), are linearly independent:
  // fraction-free row echelon form of the matrix with these rows.
  bool independent(const std::vector<int>& cols)
  {
    const int m = static_cast<int>(cols.size());
    Value* a = mScratch.data();
    for (int i = 0; i < m; i++)
      for (int c = 0; c < mR; c++) Arith::set(a[i * mR + c], v(c, cols[i]));
    const Value* prev = &mTemps[ONE];
    int rank = 0;
    for (int c = 0; c < mR and rank < m; c++)
      {
        int p = rank;
        while (p < m and Arith::sgn(a[p * mR + c]) == 0) p++;
        if (p == m) continue;
        for (int j = c; j < mR; j++) Arith::swap(a[p * mR + j], a[rank * mR + j]);
        const Value& piv = a[rank * mR + c];
        for (int i = rank + 1; i < m; i++)
          for (int j = c + 1; j < mR; j++)
            {
              Arith::fmms(mTemps[TMP], a[i * mR + j], piv, a[i * mR + c], a[rank * mR + j]);
              Arith::divexact(a[i * mR + j], mTemps[TMP], *prev);
            }
        prev = &piv;
        rank++;
      }
    return rank == m;
  }

  std::vector<int> greedyBasis()
  {
    std::vector<int> S;
    for (int j = 0; j < mN and static_cast<int>(S.size()) < mR; j++)
      {
        S.push_back(j);
        if (not independent(S)) S.pop_back();
      }
    if (static_cast<int>(S.size()) < mR)
      throw exc::engine_error(
          "the configuration has rank less than its number of rows (" +
          std::to_string(mR) + ")");
    return S;
  }

  void start(const std::vector<int>& S0)
  {
    std::vector<int> ids{newCell(S0)};
    for (int i = 0; i < mR; i++)
      {
        std::vector<int> g;
        for (int s : S0)
          if (s != S0[i]) g.push_back(s);
        g.push_back(mInf);
        ids.push_back(newCell(g));
      }
    linkFaces(ids, -1);
    for (int id : ids) initialize(id);
  }

  ////////////////////////////////////////////////////////////////////////
  // Cells
  ////////////////////////////////////////////////////////////////////////

  // A new cell with the given (sorted) vertices; neighbors unset (-1), data
  // not computed (see initialize).
  int newCell(std::vector<int> verts)
  {
    Cell c;
    c.ghost = verts.back() == mInf;
    c.verts = std::move(verts);
    c.nbr.assign(mR, -1);
    mCells.push_back(std::move(c));
    return static_cast<int>(mCells.size()) - 1;
  }

  // Sets the neighbors of the cells ids across their faces verts - {x}, for
  // the vertices x != skip: each such face is in exactly two of these cells.
  // (After inserting q, skip = q: the faces G of the new cells G u {q} are
  // already linked to the cells outside R.)
  void linkFaces(const std::vector<int>& ids, int skip)
  {
    std::map<std::vector<int>, std::pair<int, int>> open;  // face -> (cell, slot)
    for (int id : ids)
      for (int i = 0; i < mR; i++)
        {
          if (mCells[id].verts[i] == skip) continue;
          std::vector<int> face;
          for (int j = 0; j < mR; j++)
            if (j != i) face.push_back(mCells[id].verts[j]);
          auto it = open.find(face);
          if (it == open.end())
            open.emplace(std::move(face), std::make_pair(id, i));
          else
            {
              auto [other, slot] = it->second;
              mCells[id].nbr[i] = other;
              mCells[other].nbr[slot] = id;
              open.erase(it);
            }
        }
    if (not open.empty())
      throw exc::engine_error(
          "regularTriangulation: internal error (incremental: faces do not match)");
  }

  // Computes the data of cell id, once its neighbors are set.
  void initialize(int id)
  {
    if (not mCells[id].ghost)
      {
        Buffer data(1 + static_cast<size_t>(mK) * (mR + 1));
        const std::vector<int>& S = mCells[id].verts;
        for (int i = 0; i < mR; i++)
          for (int c = 0; c < mR; c++) Arith::set(mScratch[i * mR + c], v(i, S[c]));
        det(data[0], mR);
        Cell& cell = mCells[id];
        cell.sgnD = Arith::sgn(data[0]);
        if (cell.sgnD == 0)
          throw exc::engine_error(
              "regularTriangulation: internal error (incremental: a degenerate cell)");
        cell.yComputed.assign(mK, false);
        cell.data = std::move(data);
        return;
      }
    // a ghost F u {inf}: <z, x> = det(v_F, x), cofactors of the last column,
    // then the sign is fixed by a vertex s of the real cell containing F
    Buffer z(mR);
    const std::vector<int>& F = mCells[id].verts;  // F[0..r-2], then inf
    for (int del = 0; del < mR; del++)
      {
        int row = 0;
        for (int i = 0; i < mR; i++)
          {
            if (i == del) continue;
            for (int c = 0; c < mR - 1; c++) Arith::set(mScratch[row * (mR - 1) + c], v(i, F[c]));
            row++;
          }
        det(z[del], mR - 1);
        if ((del + mR - 1) % 2 != 0) Arith::neg(z[del], z[del]);
      }
    const Cell& real = mCells[mCells[id].nbr[mR - 1]];
    int s = -1;
    for (int x : real.verts)
      if (not std::binary_search(F.begin(), F.end() - 1, x)) s = x;
    const int side = dot(z, s);
    if (side == 0)
      throw exc::engine_error(
          "regularTriangulation: internal error (incremental: a degenerate ghost)");
    if (side < 0)
      for (int i = 0; i < mR; i++) Arith::neg(z[i], z[i]);
    mCells[id].data = std::move(z);
  }

  // sign <z, v_q>
  int dot(const Buffer& z, int q)
  {
    Value& val = mTemps[VAL];
    Arith::mul(val, z[0], v(0, q));
    for (int i = 1; i < mR; i++) Arith::addmul(val, z[i], v(i, q));
    return Arith::sgn(val);
  }

  // y_S(H_l) for the real cell id: cofactors of the last column of the
  // (r+1) x (r+1) matrix with columns (v_s, H_{l,s}), s in S, then (x, x_r),
  // so that this determinant is sum_i y_i x_i.  As in the subset algorithm.
  const Value* y(int id, int l)
  {
    Cell& cell = mCells[id];
    Value* Y = &cell.data[1 + static_cast<size_t>(l) * (mR + 1)];
    if (cell.yComputed[l]) return Y;
    const std::vector<int>& S = cell.verts;
    for (int del = 0; del < mR; del++)  // delete row del (a V row)
      {
        int row = 0;
        for (int i = 0; i <= mR; i++)
          {
            if (i == del) continue;
            for (int c = 0; c < mR; c++)
              Arith::set(mScratch[row * mR + c], i < mR ? v(i, S[c]) : h(l, S[c]));
            row++;
          }
        det(Y[del], mR);
        if ((del + mR) % 2 != 0) Arith::neg(Y[del], Y[del]);
      }
    Arith::set(Y[mR], cell.data[0]);
    cell.yComputed[l] = true;
    return Y;
  }

  // sign f_{S,q}(eps) for the real cell id = S and q not in S: the height
  // levels, then the index level (as in the subset algorithm's isAbove).
  int fsign(int id, int q)
  {
    Value& val = mTemps[VAL];
    const int sD = mCells[id].sgnD;
    for (int l = 0; l < mK; l++)
      {
        const Value* Y = y(id, l);
        Arith::mul(val, Y[mR], h(l, q));
        for (int i = 0; i < mR; i++) Arith::addmul(val, Y[i], v(i, q));
        const int s = Arith::sgn(val);
        if (s != 0) return sD * s;
      }
    // the index level: coefficient 1 for q, -lambda_s(q) = -C_s(q)/D_S for s
    const std::vector<int>& S = mCells[id].verts;
    for (int c = 0; c < mR and S[c] < q; c++)
      {
        for (int i = 0; i < mR; i++)
          for (int cc = 0; cc < mR; cc++)
            Arith::set(mScratch[i * mR + cc], v(i, cc == c ? q : S[cc]));
        det(val, mR);
        const int s = Arith::sgn(val);
        if (s != 0) return -sD * s;
      }
    return 1;
  }

  bool inConflict(int id, int q)
  {
    if (not mCells[id].ghost) return fsign(id, q) < 0;
    const int side = dot(mCells[id].data, q);
    if (side != 0) return side < 0;
    // v_q is in span(F): f_{S,q} only depends on F
    return fsign(mCells[id].nbr[mR - 1], q) < 0;
  }

  ////////////////////////////////////////////////////////////////////////
  // Insertion
  ////////////////////////////////////////////////////////////////////////

  // Inserts q.  Returns false if the heights are found not to be valid.
  bool insert(int q)
  {
    std::vector<int> R;
    const int numCells = static_cast<int>(mCells.size());
    for (int id = 0; id < numCells; id++)
      if (mCells[id].alive and inConflict(id, q))
        {
          mCells[id].conflictMark = q;
          R.push_back(id);
        }
    if (R.empty()) return true;  // q is in no cell
    std::vector<int> created;
    for (int id : R)
      for (int i = 0; i < mR; i++)
        {
          const int outside = mCells[id].nbr[i];
          if (mCells[outside].conflictMark == q) continue;
          // a horizon face G = verts - {verts[i]}: the new cell G u {q}
          std::vector<int> verts;
          for (int j = 0; j < mR; j++)
            if (j != i) verts.push_back(mCells[id].verts[j]);
          verts.insert(std::upper_bound(verts.begin(), verts.end(), q), q);
          const int nc = newCell(std::move(verts));
          const auto& nv = mCells[nc].verts;
          const int qslot = static_cast<int>(std::find(nv.begin(), nv.end(), q) - nv.begin());
          mCells[nc].nbr[qslot] = outside;
          for (int& b : mCells[outside].nbr)
            if (b == id) b = nc;
          created.push_back(nc);
        }
    for (int id : R) mCells[id].alive = false;
    if (created.empty()) return false;
    linkFaces(created, q);
    // the real cells first: a new ghost's real cell is a new cell
    for (int id : created)
      if (not mCells[id].ghost) initialize(id);
    for (int id : created)
      if (mCells[id].ghost) initialize(id);
    return true;
  }

  const int mR, mN, mK;
  const int mInf;  // the vertex "inf" of the ghost cells
  Buffer mV;       // r x n, row-major
  Buffer mH;       // k x n, row-major
  std::vector<Cell> mCells;  // all cells ever made; the current ones are alive
  Buffer mScratch;           // r x r
  Buffer mTemps;
};

}  // namespace

std::vector<std::vector<int>> regularTriangulationIncremental(
    int r,
    int n,
    const std::vector<int64_t>& V,
    int k,
    const std::vector<int64_t>& H,
    RegularTriangulationArithmetic arith)
{
  return detail::runRegularTriangulation<IncrementalComputation>(r, n, V, k, H, arith);
}

}  // namespace M2::polyhedra
