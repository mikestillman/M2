// Copyright 2026.  The Macaulay2 authors.

#ifndef _polyhedra_zz_matrix_conversions_hpp_
#define _polyhedra_zz_matrix_conversions_hpp_

#include <cstdint>
#include <string>
#include <vector>

class Matrix;

namespace M2::polyhedra {

// Conversions between engine matrices over ZZ and plain integer data, for
// the code in e/polyhedra.

// The entries of M, row by row: entry (i,j) is at index i * ncols + j.
// Throws exc::engine_error if M is not over ZZ, or if an entry does not
// satisfy |entry| < 2^63.  `what` names M in the error messages (e.g.
// "regularTriangulation: V").
std::vector<int64_t> toInt64RowMajor(const Matrix* M, const std::string& what);

// The r x cols.size() matrix over ZZ whose j-th column is cols[j].  Each
// cols[j] must have length r.
const Matrix* columnsToMatrix(int r, const std::vector<std::vector<int>>& cols);

}  // namespace M2::polyhedra

#endif
