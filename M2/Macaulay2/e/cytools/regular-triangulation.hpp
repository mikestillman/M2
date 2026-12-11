// Copyright 2026.  The Macaulay2 authors.

#ifndef _cytools_regular_triangulation_hpp_
#define _cytools_regular_triangulation_hpp_

#include <cstdint>
#include <vector>

namespace M2::cytools {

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
// All arithmetic is exact (__int128).  Throws
//   std::invalid_argument  if the sizes are inconsistent, r < 1, n < r,
//                          or (P1) or (P3) fails;
//   std::overflow_error    if the entries are too large for the 128-bit
//                          bound (see the .cpp file).
std::vector<std::vector<int>> regularTriangulation(int r,
                                                   int n,
                                                   const std::vector<int64_t>& V,
                                                   int k,
                                                   const std::vector<int64_t>& H);

}  // namespace M2::cytools

#endif
