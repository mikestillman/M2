// Copyright 2026.  The Macaulay2 authors.

#include "interface/polyhedra.h"

#include "error.h"                              // for ERROR
#include "exceptions.hpp"                       // for exc::engine_error
#include "polyhedra/regular-triangulation.hpp"  // for M2::polyhedra::regularTriangulation,
                                                //     RegularTriangulationAlgorithm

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
