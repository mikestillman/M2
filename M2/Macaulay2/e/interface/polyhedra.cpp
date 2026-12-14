// Copyright 2026.  The Macaulay2 authors.

#include "interface/polyhedra.h"

#include <climits>  // for INT_MAX
#include <cstdint>  // for int64_t
#include <string>   // for std::string
#include <vector>   // for std::vector

#include "buffer.hpp"                           // for buffer
#include "computations/comp.hpp"                // for Computation
#include "error.h"                              // for ERROR
#include "exceptions.hpp"                       // for exc::engine_error
#include "matrices/matrix.hpp"                  // for Matrix (n_rows, n_cols)
#include "polyhedra/cone-lp.hpp"                // for M2::polyhedra::LiveConeLP
#include "polyhedra/regular-triangulation.hpp"  // for M2::polyhedra::regularTriangulation,
                                                //     RegularTriangulationAlgorithm
#include "polyhedra/zz-matrix-conversions.hpp"  // for toInt64RowMajor, int64RowMajorToMatrix

const Matrix /* or null */ *rawRegularTriangulation(const Matrix *V,
                                                    const Matrix *H,
                                                    int algorithm)
{
  using M2::polyhedra::RegularTriangulationAlgorithm;
  try
    {
      if (algorithm != 0 and algorithm != 1)
        throw exc::engine_error(
            "rawRegularTriangulation: expected algorithm 0 (incremental) or 1 "
            "(subset)");
      return M2::polyhedra::regularTriangulation(
          V, H, static_cast<RegularTriangulationAlgorithm>(algorithm));
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return nullptr;
  }
}

////////////////////////////////////////////////////////////////////////
// Live cone LPs
////////////////////////////////////////////////////////////////////////

namespace {

using M2::polyhedra::LiveConeLP;

// A LiveConeLP as an engine Computation (a RawComputation at top level).
// start_computation solves the LP; changing the rows makes the computation
// "not started" again, so that a stale result cannot be read.
class ConeLPComputation : public Computation
{
 public:
  explicit ConeLPComputation(int n) : mLP(n) {}

  std::vector<int64_t> addRows(const Matrix* Z)
  {
    if (Z->n_cols() != mLP.numVariables())
      throw exc::engine_error("rawConeLPAddRows: expected a matrix with " +
                              std::to_string(mLP.numVariables()) + " columns");
    std::vector<int64_t> ids =
        mLP.addRows(Z->n_rows(), M2::polyhedra::toInt64RowMajor(Z, "rawConeLPAddRows"));
    set_status(COMP_NOT_STARTED);
    return ids;
  }

  void deleteRows(const std::vector<int64_t>& ids)
  {
    mLP.deleteRows(ids);
    set_status(COMP_NOT_STARTED);
  }

  void start_computation() override
  {
    if (status() == COMP_DONE or status() == COMP_ERROR) return;  // nothing changed
    const long failures = mLP.stats().failures;
    mResult = mLP.solve();
    set_status(mLP.stats().failures > failures ? COMP_ERROR : COMP_DONE);
  }

  // The last result; throws if the rows changed since the last solve.
  const LiveConeLP::Result& result() const
  {
    if (status() != COMP_DONE and status() != COMP_ERROR)
      throw exc::engine_error(
          "rawConeLPResult: the rows changed since the last solve; call "
          "rawStartComputation first");
    return mResult;
  }

  LiveConeLP& lp() { return mLP; }

  int complete_thru_degree() const override { return 0; }
  void text_out(buffer& o) const override
  {
    o << "ConeLPComputation(" << mLP.numVariables() << " variables, "
      << mLP.numRows() << " rows)";
  }

 protected:
  bool stop_conditions_ok() override { return true; }

 private:
  LiveConeLP mLP;
  LiveConeLP::Result mResult;
};

ConeLPComputation* coneLP(Computation* C, const char* fcn)
{
  auto* L = dynamic_cast<ConeLPComputation*>(C);
  if (L == nullptr) throw exc::engine_error(std::string(fcn) + ": expected a cone LP computation");
  return L;
}

M2_arrayint toArrayInt(const std::vector<int64_t>& v, const char* fcn)
{
  M2_arrayint result = M2_makearrayint(static_cast<int>(v.size()));
  for (size_t i = 0; i < v.size(); i++)
    {
      if (v[i] < 0 or v[i] > INT_MAX)
        throw exc::engine_error(std::string(fcn) + ": too many rows (an id does not fit in an int)");
      result->array[i] = static_cast<int>(v[i]);
    }
  return result;
}

}  // namespace

Computation /* or null */ *rawConeLP(int n)
{
  try
    {
      return new ConeLPComputation(n);
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return nullptr;
  }
}

M2_arrayintOrNull rawConeLPAddRows(Computation *C, const Matrix *Z)
{
  try
    {
      return toArrayInt(coneLP(C, "rawConeLPAddRows")->addRows(Z), "rawConeLPAddRows");
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return nullptr;
  }
}

M2_bool rawConeLPDeleteRows(Computation *C, M2_arrayint ids)
{
  try
    {
      std::vector<int64_t> v(ids->array, ids->array + ids->len);
      coneLP(C, "rawConeLPDeleteRows")->deleteRows(v);
      return true;
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return false;
  }
}

int rawConeLPIsInterior(Computation *C, const Matrix *w)
{
  try
    {
      ConeLPComputation *L = coneLP(C, "rawConeLPIsInterior");
      if (w->n_rows() != 1 or w->n_cols() != L->lp().numVariables())
        throw exc::engine_error("rawConeLPIsInterior: expected a 1 x " +
                                std::to_string(L->lp().numVariables()) + " matrix");
      return L->lp().isInterior(M2::polyhedra::toInt64RowMajor(w, "rawConeLPIsInterior")) ? 1 : 0;
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return -1;
  }
}

M2_arrayintOrNull rawConeLPRowIds(Computation *C)
{
  try
    {
      return toArrayInt(coneLP(C, "rawConeLPRowIds")->lp().rowIds(), "rawConeLPRowIds");
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return nullptr;
  }
}

const Matrix /* or null */ *rawConeLPRows(Computation *C)
{
  try
    {
      LiveConeLP &L = coneLP(C, "rawConeLPRows")->lp();
      const int m = L.numRows(), n = L.numVariables();
      std::vector<int64_t> A(L.row(0), L.row(0) + static_cast<size_t>(m) * n);
      return M2::polyhedra::int64RowMajorToMatrix(m, n, A);
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return nullptr;
  }
}

M2_arrayintOrNull rawConeLPStats(Computation *C)
{
  try
    {
      const LiveConeLP::Stats &s = coneLP(C, "rawConeLPStats")->lp().stats();
      return toArrayInt({s.solves, s.coldRestarts, s.failures}, "rawConeLPStats");
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return nullptr;
  }
}

int rawConeLPResultStatus(Computation *C)
{
  try
    {
      switch (coneLP(C, "rawConeLPResult")->result().status)
        {
          case LiveConeLP::Status::Interior:
            return 0;
          case LiveConeLP::Status::Empty:
            return 1;
          case LiveConeLP::Status::Unknown:
            return 2;
        }
      return 2;
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return -1;
  }
}

// These are only called (from d/interface.dd) after rawConeLPResultStatus
// returned 0, 1 or 2, so C is a cone LP with a current result.
static const LiveConeLP::Result &currentResult(Computation *C)
{
  return static_cast<ConeLPComputation *>(C)->result();
}

double rawConeLPResultT(Computation *C) { return currentResult(C).t; }

int rawConeLPResultLength(Computation *C, int which)
{
  const LiveConeLP::Result &r = currentResult(C);
  switch (which)
    {
      case 0:
        return static_cast<int>(r.w.size());
      case 1:
        return static_cast<int>(r.x.size());
      default:
        return static_cast<int>(r.y.size());
    }
}

int64_t rawConeLPResultW(Computation *C, int i) { return currentResult(C).w[i]; }
double rawConeLPResultX(Computation *C, int i) { return currentResult(C).x[i]; }
double rawConeLPResultY(Computation *C, int i) { return currentResult(C).y[i]; }

Computation /* or null */ *rawConeLatticeInteriorPoint(const Matrix *Z)
{
  try
    {
      auto *L = new ConeLPComputation(Z->n_cols());
      L->addRows(Z);
      L->start_computation();
      return L;
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return nullptr;
  }
}
