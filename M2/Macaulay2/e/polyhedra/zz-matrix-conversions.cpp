// Copyright 2026.  The Macaulay2 authors.

#include "polyhedra/zz-matrix-conversions.hpp"

#include <M2/math-include.h>  // for mpz_srcptr, and mpz functions

#include "exceptions.hpp"          // for exc::engine_error, exc::internal_error
#include "matrices/matrix-con.hpp" // for MatrixConstructor
#include "matrices/matrix.hpp"     // for Matrix (get_ring, n_rows, n_cols, elem)
#include "rings/ZZ.hpp"            // for RingZZ (make_FreeModule, from_long, from_int)
#include "rings/ring.hpp"          // for globalZZ
#include "rings/ringelem.hpp"      // for ring_elem::get_mpz

namespace M2::polyhedra {

namespace {

// Sets result = z and returns true if |z| < 2^63; returns false otherwise.
// Does not assume that long has 64 bits.
bool mpzToInt64(mpz_srcptr z, int64_t& result)
{
  if constexpr (sizeof(long) >= sizeof(int64_t))
    {
      if (not mpz_fits_slong_p(z)) return false;
      const long a = mpz_get_si(z);
      if (a == INT64_MIN) return false;
      result = a;
      return true;
    }
  else
    {
      if (mpz_sizeinbase(z, 2) > 63) return false;
      uint64_t u = 0;
      size_t count = 0;
      mpz_export(&u, &count, -1, sizeof(u), 0, 0, z);  // |z|
      result = mpz_sgn(z) < 0 ? -static_cast<int64_t>(u) : static_cast<int64_t>(u);
      return true;
    }
}

// The integer a, as an element of ZZ.  Does not assume that long has 64
// bits.
ring_elem int64ToZZ(int64_t a)
{
  if constexpr (sizeof(long) >= sizeof(int64_t))
    return globalZZ->from_long(static_cast<long>(a));
  else
    {
      const uint64_t u = a < 0 ? 0 - static_cast<uint64_t>(a) : static_cast<uint64_t>(a);
      mpz_t z;
      mpz_init(z);
      mpz_import(z, 1, -1, sizeof(u), 0, 0, &u);
      if (a < 0) mpz_neg(z, z);
      ring_elem result = globalZZ->from_int(z);
      mpz_clear(z);
      return result;
    }
}

}  // namespace

std::vector<int64_t> toInt64RowMajor(const Matrix* M, const std::string& what)
{
  if (M->get_ring() != globalZZ)
    throw exc::engine_error(what + " should be a matrix over ZZ");
  const int nrows = M->n_rows();
  const int ncols = M->n_cols();
  std::vector<int64_t> result(static_cast<size_t>(nrows) * ncols);
  // TODO: M->elem(i, j) searches column j's sparse list for row i, so this is
  // O(nrows * nonzeros) per column.  Walking each column's list once
  // (for (vec t = M->elem(j); t; t = t->next) ...) would be O(nonzeros), and
  // the zero entries need no work.
  for (int i = 0; i < nrows; i++)
    for (int j = 0; j < ncols; j++)
      if (not mpzToInt64(M->elem(i, j).get_mpz(),
                         result[static_cast<size_t>(i) * ncols + j]))
        throw exc::engine_error(
            "entry "
            + (nrows == 1 ? std::to_string(j)
                          : "(" + std::to_string(i) + "," + std::to_string(j) + ")")
            + " of " + what + " is too large (at least 2^63 in absolute value)");
  return result;
}

const Matrix* columnsToMatrix(int r, const std::vector<std::vector<int>>& cols)
{
  const int ncols = static_cast<int>(cols.size());
  MatrixConstructor mat(globalZZ->make_FreeModule(r), ncols);
  for (int j = 0; j < ncols; j++)
    {
      if (static_cast<int>(cols[j].size()) != r)
        throw exc::internal_error("columnsToMatrix: a column has the wrong length");
      for (int i = 0; i < r; i++)
        mat.set_entry(i, j, globalZZ->from_long(cols[j][i]));
    }
  return mat.to_matrix();
}

const Matrix* int64RowMajorToMatrix(int nrows, int ncols, const std::vector<int64_t>& A)
{
  if (A.size() != static_cast<size_t>(nrows) * ncols)
    throw exc::internal_error("int64RowMajorToMatrix: wrong number of entries");
  MatrixConstructor mat(globalZZ->make_FreeModule(nrows), ncols);
  for (int i = 0; i < nrows; i++)
    for (int j = 0; j < ncols; j++)
      {
        const int64_t a = A[static_cast<size_t>(i) * ncols + j];
        if (a != 0) mat.set_entry(i, j, int64ToZZ(a));
      }
  return mat.to_matrix();
}

}  // namespace M2::polyhedra
