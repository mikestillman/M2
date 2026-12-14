#ifndef M2_INTERFACE_POLYHEDRA_H_
#define M2_INTERFACE_POLYHEDRA_H_

#include "engine-includes.hpp"
#include "m2-types.h"

#if defined(__cplusplus)
class Matrix;
#else
typedef struct Matrix Matrix;
#endif

/**
 * \defgroup polyhedra Polyhedra
 * \brief Interface routines for polyhedral computations.
 *
 * These are thin wrappers: the code is in e/polyhedra.  Each one catches
 * exc::engine_error, reports it with ERROR, and returns null.
 */

#if defined(__cplusplus)
extern "C" {
#endif

/** \brief Regular triangulation of a point or vector configuration from
 * height levels, computed exactly.
 *
 * \param V An r x n matrix over ZZ whose columns v_0, ..., v_{n-1} are
 *          distinct and span QQ^r.  If they lie on an affine hyperplane not
 *          through 0 (e.g. a point configuration with a row of 1's), V is a
 *          point configuration in homogeneous coordinates; otherwise it is a
 *          vector configuration.
 * \param H A k x n matrix over ZZ (k >= 0) whose rows are height levels,
 *          compared lexicographically; remaining ties are broken by the
 *          point index (a smaller index is lifted higher).
 * \param algorithm 0: the incremental (beneath-beyond) algorithm, the
 *          default at top level; 1: the subset algorithm, which tests all
 *          r-subsets (slow, except for tiny inputs; kept as a check).  Both
 *          give the same answer.
 * \return The r x c matrix over ZZ whose columns are the c maximal cells
 *         (sorted 0-based column indices of V, in lexicographic order):
 *         a regular triangulation of conv(V), or, for a vector configuration
 *         and valid heights, a regular simplicial fan with support pos(V).
 *         For invalid heights there are no cells (c = 0).  The triangulation
 *         need not be fine.  Returns null, with an error message, if the
 *         input is not as above, an entry is at least 2^63 in absolute
 *         value, algorithm is not 0 or 1, or the computation is
 *         interrupted.
 *
 * See polyhedra/regular-triangulation.hpp for the precise definition.
 *
 * \par Example (M2 top level)
 * \code{.unparsed}
 *   debug Core
 *   -- the unit square, homogenized; heights raise the second point
 *   V = matrix {{1,1,1,1},{0,1,0,1},{0,0,1,1}}
 *   map(ZZ, rawRegularTriangulation(raw V, raw matrix {{0,1,0,0}}))
 *   -- the same, by the subset algorithm:
 *   -- rawRegularTriangulation(raw V, raw matrix {{0,1,0,0}}, 1)
 *     -- | 0 0 |
 *     -- | 1 2 |
 *     -- | 3 3 |       cells {0,1,3} and {0,2,3}
 * \endcode
 *
 * \ingroup polyhedra
 */
const Matrix /* or null */ *rawRegularTriangulation(const Matrix *V,
                                                    const Matrix *H,
                                                    int algorithm);

#if defined(__cplusplus)
}
#endif

#endif /* M2_INTERFACE_POLYHEDRA_H_ */
