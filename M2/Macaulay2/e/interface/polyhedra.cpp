// Copyright 2026.  The Macaulay2 authors.

#include "interface/polyhedra.h"

#include "error.h"                              // for ERROR
#include "exceptions.hpp"                       // for exc::engine_error
#include "polyhedra/regular-triangulation.hpp"  // for M2::polyhedra::regularTriangulation

const Matrix /* or null */ *rawRegularTriangulation(const Matrix *V,
                                                    const Matrix *H)
{
  try
    {
      return M2::polyhedra::regularTriangulation(V, H);
  } catch (const exc::engine_error &e)
    {
      ERROR(e.what());
      return nullptr;
  }
}
