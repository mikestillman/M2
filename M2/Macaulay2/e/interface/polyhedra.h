#ifndef M2_INTERFACE_POLYHEDRA_H_
#define M2_INTERFACE_POLYHEDRA_H_

#include "engine-includes.hpp"
#include "m2-types.h"

#if defined(__cplusplus)
class Computation;
class Matrix;
#else
typedef struct Computation Computation;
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

/** \brief Live cone LPs: is the open cone {x in RR^n : z_i . x > 0 for all
 * rows z_i} nonempty?  The rows can be added and deleted, and each solve
 * starts from the previous one (warm start).  See polyhedra/cone-lp.hpp for
 * the LP, and live-cone-lp-design.md.
 *
 * A cone LP is a Computation (RawComputation at top level), used as
 *   C = rawConeLP n;  ids = rawConeLPAddRows(C, raw Z);  ...
 *   rawStartComputation C;  rawConeLPResult C   -- in d/interface.dd
 * Adding or deleting rows sets the status (rawStatus1) to COMP_NOT_STARTED;
 * rawStartComputation solves the LP, and sets it to COMP_DONE, or to
 * COMP_ERROR if the LP solver failed (the result status is then Unknown).
 * The result can only be read in those two states.
 *
 * Every function below gives an error (ERROR, and the stated error return)
 * if C is not a cone LP.  Row ids are small nonnegative integers, new for
 * every row added.
 *
 * \ingroup polyhedra
 */

/** \brief A cone LP with n >= 0 variables and no rows (null if n < 0). */
Computation /* or null */ *rawConeLP(int n);

/** \brief Adds the rows of Z (a k x n matrix over ZZ, entries < 2^63 in
 * absolute value); returns the k new row ids, or null. */
M2_arrayintOrNull rawConeLPAddRows(Computation *C, const Matrix *Z);

/** \brief Deletes the rows with these ids.  Returns false, and deletes
 * nothing, if an id is not a current row or occurs twice. */
M2_bool rawConeLPDeleteRows(Computation *C, M2_arrayint ids);

/** \brief Is z_i . w > 0 for every current row (exactly)?  w is a 1 x n
 * matrix over ZZ.  1 yes, 0 no, -1 error. */
int rawConeLPIsInterior(Computation *C, const Matrix *w);

/** \brief The ids of the current rows, by position (null on error). */
M2_arrayintOrNull rawConeLPRowIds(Computation *C);

/** \brief The current rows, by position: an m x n matrix over ZZ. */
const Matrix /* or null */ *rawConeLPRows(Computation *C);

/** \brief {solves, coldRestarts, failures} (null on error). */
M2_arrayintOrNull rawConeLPStats(Computation *C);

/** \brief The result of the last solve.  rawConeLPResultStatus: 0 Interior,
 * 1 Empty, 2 Unknown; -1 (with an error) if C is not a cone LP or the rows
 * changed since the last solve.  The other functions may only be called
 * after rawConeLPResultStatus returned 0, 1 or 2: rawConeLPResultLength
 * gives the lengths of w (which = 0), x (1) and y (2); then the entries.
 * See LiveConeLP::Result for their meaning. */
int rawConeLPResultStatus(Computation *C);
double rawConeLPResultT(Computation *C);
int rawConeLPResultLength(Computation *C, int which);
int64_t rawConeLPResultW(Computation *C, int i);
double rawConeLPResultX(Computation *C, int i);
double rawConeLPResultY(Computation *C, int i);

/** \brief One shot: a cone LP with the rows of Z (an m x n matrix over ZZ),
 * solved once (null on error).  Read the answer with rawConeLPResult*. */
Computation /* or null */ *rawConeLatticeInteriorPoint(const Matrix *Z);

#if defined(__cplusplus)
}
#endif

#endif /* M2_INTERFACE_POLYHEDRA_H_ */
