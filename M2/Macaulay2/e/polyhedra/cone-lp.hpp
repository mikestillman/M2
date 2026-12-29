// Copyright 2026.  The Macaulay2 authors.

#ifndef _polyhedra_cone_lp_hpp_
#define _polyhedra_cone_lp_hpp_

// A "live" linear program for the open cone {x in RR^n : z_i . x > 0 for all
// rows z_i}, kept between calls: rows are added and deleted, and each solve
// starts from the previous basis (warm start).  It is meant for sequences of
// closely related systems: the regularity test along a flip walk, where a
// flip changes a few of thousands of rows, and depth first searches, which
// push and pop blocks of rows.  The design is in live-cone-lp-design.md.
//
// The LP: variables x_1..x_n in [-1, 1] and t >= 0; rows z_i . x - t >= 0;
// maximize t.  The open cone is nonempty iff t* > 0.  The box makes the LP
// bounded and does not change the answer (the cone is invariant under
// positive scaling).
//
// The floating point LP is only a guide.  An Interior answer is exact: the
// witness w is an integer vector, and z_i . w > 0 is checked for every row
// in exact arithmetic.  An Empty answer is the LP's (floating point) claim
// t* = 0, with the row duals y (y >= 0, sum_i y_i z_i ~ 0); turning y into
// an exact Gordan certificate is left to the caller (for now).

#include <cstdint>        // for int64_t
#include <memory>         // for std::unique_ptr
#include <unordered_map>  // for std::unordered_map
#include <vector>         // for std::vector

namespace M2::polyhedra {

// The LP solver used by LiveConeLP (GLPK now; HiGHS later, to compare).  It
// holds the LP above; rows are identified by their position 0..m-1, in the
// order they were added (deleting rows shifts the later ones down).
class ConeLPSolver
{
 public:
  struct Solution
  {
    bool ok = false;           // false: the solver failed (numerically)
    bool coldRestart = false;  // the previous basis could not be reused
    double t = 0.0;            // the optimal value t*
    std::vector<double> x;     // the optimal x (size n)
    std::vector<double> y;     // the row duals, >= 0, by position (size m)
  };

  virtual ~ConeLPSolver() = default;
  // Appends k rows; Z is k x n, row-major.
  virtual void addRows(int k, const int64_t* Z) = 0;
  // positions: sorted, distinct, each in [0, m).
  virtual void deleteRows(const std::vector<int>& positions) = 0;
  // Requires m >= 1.
  virtual Solution solve() = 0;
};

enum class ConeLPSolverType { GLPK };

std::unique_ptr<ConeLPSolver> makeConeLPSolver(ConeLPSolverType type, int n);

class LiveConeLP
{
 public:
  enum class Status {
    Interior,  // the open cone is nonempty; `w` is an exact integer witness
    Empty,     // the LP says the open cone is empty (t* = 0); see `y`
    Unknown    // the LP failed, or its interior point could not be made exact
  };

  struct Result
  {
    Status status = Status::Unknown;
    // The LP's optimum t* and x.  The LP is not solved when there are no rows
    // (then status is Interior), when n = 0 (then status is Empty), or when
    // the solver fails (then status is Unknown); in those cases t = 0 and x
    // has no entries.  Otherwise x has n entries; this includes the Unknown
    // case where the LP was solved but x could not be rounded to a witness.
    double t = 0.0;
    std::vector<double> x;
    // Set only if status == Status::Interior: the exact witness, with
    // z_i . w > 0 for every row and gcd(w) = 1 (w = 0 if there are no rows).
    std::vector<int64_t> w;
    // Set only if status == Status::Empty: the LP's row duals, one per row,
    // in the order of rowIds().  y >= 0, y != 0, and sum_i y_i z_i ~ 0 (up to
    // floating point error): an approximate Gordan certificate.
    std::vector<double> y;
  };

  struct Stats
  {
    long solves = 0;        // calls to the LP solver
    long coldRestarts = 0;  // solves that could not reuse the previous basis
    long failures = 0;      // solver failures
  };

  // n >= 0 variables, no rows.  Throws exc::engine_error if n < 0.
  explicit LiveConeLP(int n, ConeLPSolverType type = ConeLPSolverType::GLPK);
  ~LiveConeLP();
  LiveConeLP(const LiveConeLP&) = delete;
  LiveConeLP& operator=(const LiveConeLP&) = delete;

  // Adds k rows (Z: k x n, row-major); returns their ids (new, increasing).
  // Throws exc::engine_error if Z.size() != k*n or k < 0.
  std::vector<int64_t> addRows(int k, const std::vector<int64_t>& Z);

  // Deletes the rows with these ids.  Throws exc::engine_error (and deletes
  // nothing) if an id is not a current row, or occurs twice.
  void deleteRows(const std::vector<int64_t>& ids);

  // Solves the LP (warm started), then rounds a multiple of x/t* to an
  // integer vector and checks it exactly.  With no rows: Interior, w = 0,
  // without calling the solver.
  Result solve();

  // Exact: is z_i . w > 0 for every current row?  (true if there are no
  // rows.)  Throws exc::engine_error if w.size() != n.
  bool isInterior(const std::vector<int64_t>& w) const;

  int numVariables() const { return mN; }
  int numRows() const { return static_cast<int>(mIds.size()); }
  // The ids of the rows, by position.
  const std::vector<int64_t>& rowIds() const { return mIds; }
  // Row `position`, n entries.
  const int64_t* row(int position) const { return mRows.data() + static_cast<size_t>(position) * mN; }
  const Stats& stats() const { return mStats; }

 private:
  std::vector<int64_t> roundWitness(const std::vector<double>& x, double t) const;

  int mN;
  std::unique_ptr<ConeLPSolver> mSolver;
  std::vector<int64_t> mRows;  // m x n, row-major, by position
  std::vector<int64_t> mIds;   // by position
  std::unordered_map<int64_t, int> mPosition;  // id -> position
  int64_t mNextId = 0;
  Stats mStats;
};

}  // namespace M2::polyhedra

#endif  // _polyhedra_cone_lp_hpp_
