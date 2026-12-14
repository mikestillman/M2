// Copyright 2026.  The Macaulay2 authors.

#ifndef _polyhedra_regular_triangulation_hpp_
#define _polyhedra_regular_triangulation_hpp_

#include <cstdint>
#include <vector>

class Matrix;

namespace M2::polyhedra {

// Regular triangulation of a point or vector configuration from heights,
// exactly, with a symbolic tie-break.  The algorithm, notation and proofs
// are in regular-triangulation.tex (Mike's notes; not in this repository).
//
// Input:
//   r, n : the configuration is n vectors v_0, ..., v_{n-1} in ZZ^r.
//   V    : the r x n matrix with columns v_j, stored row-major
//          (V[i*n + j] is coordinate i of v_j).  Preconditions:
//            (P1) the columns are distinct,
//            (P3) rank V = r.
//          If moreover (P2) some u has <u, v_j> = 1 for all j, V is a point
//          configuration in homogeneous coordinates.
//   k    : the number of height levels (k >= 0).
//   H    : the k x n matrix of height levels, row-major (H[l*n + j] is the
//          height of v_j in level l).
//
// The perturbed heights are
//   ht(eps) = sum_{l<k} eps^l H_l  +  sum_{j<n} eps^(k+j) e_j,
// compared for small eps > 0, so levels are compared lexicographically, and
// remaining ties are broken by the point index: a smaller index is lifted
// higher.  With 0-based indices this is the same perturbation as in the
// notes.
//
// Output: all r-subsets S (sorted index lists, in lexicographic order) with
//   D_S = det(v_S) != 0  and, for every q not in S, f_{S,q}(eps) > 0 for
// all small eps > 0, where
//   f_{S,q} = ht_q - sum_{s in S} lambda_s(q) ht_s,
//   v_q = sum_{s in S} lambda_s(q) v_s.
// These are the maximal cells of:
//   - a point configuration (P2): a regular triangulation of conv(V),
//     refining the subdivision given by H_0, then by H_0 + eps H_1, ...;
//   - a vector configuration: a regular simplicial fan with support pos(V),
//     if the heights are valid (sum_j mu_j ht_j >= 0 for every
//     mu >= 0 with sum_j mu_j v_j = 0); if they are not valid, the output
//     is empty.
// The triangulation need not be fine: points lifted above the lower hull are
// in no cell.
//
// All arithmetic is exact.  `arith` selects it:
//   Automatic : __int128 if the compiler provides it and an a priori bound
//               (see the .cpp file) shows that no intermediate value can
//               overflow; FLINT fmpz otherwise.  This is the normal choice.
//   Int128    : __int128; throws exc::overflow_exception if the bound fails,
//               and exc::engine_error if __int128 is not available.
//   Fmpz      : FLINT fmpz always.
// Int128 and Fmpz exist so that tests can run both code paths.
//
// Throws exc::engine_error (exceptions.hpp) if the sizes are inconsistent,
// r < 1, n < r, or (P1) or (P3) fails.
enum class RegularTriangulationArithmetic { Automatic, Int128, Fmpz };

std::vector<std::vector<int>> regularTriangulation(
    int r,
    int n,
    const std::vector<int64_t>& V,
    int k,
    const std::vector<int64_t>& H,
    RegularTriangulationArithmetic arith = RegularTriangulationArithmetic::Automatic);

// The same triangulation (same input, output, arithmetic and exceptions),
// computed by the incremental (beneath-beyond) algorithm of
// regular-triangulation.tex instead of the subset algorithm: the points are
// inserted in index order into a triangulation of the lifted cone.  The
// subset algorithm examines all C(n, r) subsets; this one takes time roughly
// proportional to n times the number of cells.
std::vector<std::vector<int>> regularTriangulationIncremental(
    int r,
    int n,
    const std::vector<int64_t>& V,
    int k,
    const std::vector<int64_t>& H,
    RegularTriangulationArithmetic arith = RegularTriangulationArithmetic::Automatic);

// Whether __int128 is available in this build.
bool regularTriangulationHasInt128();

// The algorithm used by the engine-matrix version below.  Both give the
// same answer; the incremental one is much faster except for tiny inputs,
// and the subset one is kept as an independent check.  The values are those
// of the algorithm argument of rawRegularTriangulation.
enum class RegularTriangulationAlgorithm { Incremental = 0, Subset = 1 };

// The same, for engine matrices (Automatic arithmetic):
//   V : r x n over ZZ, columns v_0, ..., v_{n-1};
//   H : k x n over ZZ, the height levels (k = 0 is allowed).
// Returns the r x c matrix over ZZ whose columns are the c cells (sorted
// 0-based indices, in lexicographic order); c = 0 if there are no cells.
// Throws exc::engine_error if V or H is not over ZZ, the numbers of columns
// differ, an entry is at least 2^63 in absolute value, or as above.
const Matrix* regularTriangulation(
    const Matrix* V,
    const Matrix* H,
    RegularTriangulationAlgorithm algorithm = RegularTriangulationAlgorithm::Incremental);

}  // namespace M2::polyhedra

#endif
