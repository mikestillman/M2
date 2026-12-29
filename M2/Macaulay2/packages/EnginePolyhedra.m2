newPackage(
        "EnginePolyhedra",
        Version => "0.1",
        Date => "21 December 2026",
        Authors => {{
                Name => "Mike Stillman",
                Email => "mikestillman1@gmail.com",
                HomePage => "https://mikestillman.github.io"
                }},
        Headline => "polyhedral computations in the engine of Macaulay2",
        Keywords => {"Convex Geometry"},
        DebuggingMode => false
        )

export {
    -- regular triangulations
    "engineRegularTriangulation",
    -- cone LPs
    "ConeLPComputation",
    "engineConeLP",
    "engineAddRows",
    "engineDeleteRows",
    "engineRowIds",
    "engineConeInteriorLatticePoint",
    "engineIsInterior",
    "engineConeLPStats"
    }

importFrom_Core {
    "raw",
    "rawStartComputation",
    "rawRegularTriangulation",
    "rawConeLP",
    "rawConeLPAddRows",
    "rawConeLPDeleteRows",
    "rawConeLPIsInterior",
    "rawConeLPRowIds",
    "rawConeLPRows",
    "rawConeLPStats",
    "rawConeLPResult",
    "rawConeLatticeInteriorPoint"
    }

------------------------------------------------------------------------
-- Conventions: configurations and inequalities are matrices over ZZ (the
-- caller clears denominators: scaling a whole configuration, or one
-- inequality, by a positive integer does not change the answer).  Heights
-- may be rational: each height level is scaled to integers here.  The engine
-- functions need entries less than 2^63 in absolute value.
------------------------------------------------------------------------

-- checkZZ(A, what): A must be over ZZ; what describes A, for the error message.
-- Error messages here say what is wrong in the user's terms, and do not name
-- functions (the user may have called a function of another package).
checkZZ = (A, what) -> if ring A =!= ZZ then error("expected " | what | " to be over ZZ")

------------------------------------------------------------------------
-- Regular triangulations
------------------------------------------------------------------------

-- heightLevels(h, n): the heights as a matrix with one row per level.
-- this method checks that its input h is well-formed, and then makes a height matrix over ZZ.
--   all entries are expected to be integer or rational
heightLevels = method()
heightLevels(List, ZZ) := Matrix => (h, n) -> (
    if #h != n then error("expected ", n, " heights, one for each column of the configuration");
    if not all(h, x -> instance(x, ZZ) or instance(x, QQ)) then
        error "expected the heights to be integers or rational numbers";
    heightLevels(if all(h, x -> instance(x, ZZ)) then matrix {h} else matrix(QQ, {h}), n))
heightLevels(Matrix, ZZ) := Matrix => (H, n) -> (
    if numColumns H != n then
        error("expected the matrix of heights to have ", n, " columns, one for each column of the configuration");
    if ring H === ZZ then H
    else if ring H === QQ then (
        -- each level times the positive integer clearing its denominators
        if numRows H == 0 then return map(ZZ^0, ZZ^n, 0);
        matrix(ZZ, apply(entries H, r -> (
                    d := lcm apply(r, a -> denominator a);
                    apply(r, a -> lift(d*a, ZZ))))))
    else error "expected the heights to be over ZZ or QQ")

strategyNumber = strategy -> (
    if strategy === "incremental" then 0
    else if strategy === "subset" then 1
    else error "expected Strategy => \"incremental\" or \"subset\"")

engineRegularTriangulation = method(Options => {Strategy => "incremental"})
engineRegularTriangulation(Matrix, Matrix) := List => opts -> (V, H) -> (
    checkZZ(V, "the configuration");
    H = heightLevels(H, numColumns V);
    strategy := strategyNumber opts.Strategy;
    cells := entries transpose map(ZZ, rawRegularTriangulation(raw V, raw H, strategy));
    if #cells == 0 then null else cells)
engineRegularTriangulation(Matrix, List) := List => opts -> (V, h) ->
    engineRegularTriangulation(V, heightLevels(h, numColumns V), opts)
engineRegularTriangulation Matrix := List => opts -> V ->
    engineRegularTriangulation(V, map(ZZ^0, ZZ^(numColumns V), 0), opts)

------------------------------------------------------------------------
-- Cone LPs
--
-- The engine (e/polyhedra/cone-lp.hpp) decides whether the interior of the
-- cone {x : z . x >= 0 for every row z}, i.e. {x : z . x > 0 for every row z},
-- is nonempty (a zero row makes it empty), by an LP in floating point.
-- An interior answer is made exact in the engine (an integer witness,
-- checked exactly); for an empty answer, cilpExactCertificate makes an exact
-- (Gordan) certificate from the LP's duals.
------------------------------------------------------------------------

-- cilpExactCertificate(A, y): A an m x n matrix over ZZ, y a list of m real
-- numbers, y >= 0, y^T A ~ 0 (the LP's duals).  Returns z in ZZ^m, z >= 0,
-- z != 0, z^T A == 0 exactly, with gcd(z) = 1; or null.
cilpExactCertificate = (A, y) -> (
    m := numRows A;
    isCert := z -> z =!= null and all(z, a -> a >= 0) and any(z, a -> a > 0)
                  and matrix{z} * A == 0;
    ymax := max y;
    if ymax <= 0 then return null;
    S := positions(y, a -> a > 1e-9 * ymax);
    expand := zS -> (
        h := hashTable apply(#S, i -> S#i => zS#i);
        apply(m, i -> if h#?i then h#i else 0));
    -- (a) the kernel of A_S^T is usually 1-dimensional (y is an LP vertex).
    -- nullSpace over QQ (FLINT): syz over ZZ (a Groebner basis) can take
    -- minutes for a few hundred rows (e.g. 360 x 406).
    K := nullSpace mutableMatrix(transpose A^S ** QQ);
    if numColumns K == 1 then (
        kq := flatten entries matrix K;
        dk := lcm apply(kq, denominator);
        k := apply(kq, a -> lift(dk * a, ZZ));
        if all(k, a -> a <= 0) then k = - k;
        z := expand k;
        if isCert z then (g := abs gcd z; return apply(z, a -> a // g))
        );
    -- (b) otherwise, rationalize y_S directly.
    ymin := min apply(S, i -> y#i);
    for d from 1 to 1000 do (
        zS := apply(S, i -> round(d * y#i / ymin));
        z := expand zS;
        if isCert z then (g := abs gcd z; return apply(z, a -> a // g))
        );
    null)

-- ConeLPComputation: keys RawComputation (the engine's cone LP) and
-- NumberOfVariables.
protect RawComputation
protect NumberOfVariables
ConeLPComputation = new Type of MutableHashTable
ConeLPComputation.synonym = "cone LP computation"
raw ConeLPComputation := C -> C.RawComputation
net ConeLPComputation := C -> net raw C
toString ConeLPComputation := C -> toString raw C

engineConeLP = method()
engineConeLP ZZ := ConeLPComputation => n -> (
    if n < 0 then error "expected a nonnegative number of variables";
    new ConeLPComputation from {
        symbol RawComputation => rawConeLP n,
        symbol NumberOfVariables => n})
engineConeLP Matrix := ConeLPComputation => Z -> (
    checkZZ(Z, "the inequalities");
    C := engineConeLP numColumns Z;
    engineAddRows(C, Z);
    C)

engineAddRows = method()
engineAddRows(ConeLPComputation, Matrix) := List => (C, Z) -> (
    if numColumns Z != C.NumberOfVariables then
        error("expected the inequalities to have ", C.NumberOfVariables, " columns, one for each variable");
    checkZZ(Z, "the inequalities");
    rawConeLPAddRows(raw C, raw Z))

engineDeleteRows = method()
engineDeleteRows(ConeLPComputation, List) := (C, ids) -> (
    if not all(ids, i -> instance(i, ZZ)) then error "expected a list of row ids";
    rawConeLPDeleteRows(raw C, ids);)

engineRowIds = method()
engineRowIds ConeLPComputation := List => C -> rawConeLPRowIds raw C

matrix ConeLPComputation := Matrix => opts -> C -> map(ZZ, rawConeLPRows raw C)

-- coneAnswer(Z, keys, r): the answer of engineConeInteriorLatticePoint, from
-- the engine's answer r = (status, t, w, x, y) for the rows of the matrix Z
-- over ZZ; keys is the list of the keys of the rows (row ids, or 0..m-1), used
-- for the certificate and for the LP's multipliers.
coneAnswer = method()
coneAnswer(Matrix, List, Sequence) := List => (Z, keys, r) -> (
    if r#0 == 0 then return {true, r#2};
    keyed := y -> hashTable for i from 0 to #y-1 list
        if y#i > 0 then keys#i => y#i else continue;
    if r#0 == 1 then (
        z := cilpExactCertificate(Z, r#4);
        if z =!= null then return {false, keyed z});
    {null, hashTable {
            "reason" => (
                if r#0 == 1 then "no exact certificate could be made from the linear program's answer"
                else if #r#3 > 0 then "no exact interior point could be made from the linear program's answer"
                else "the linear program solver failed"),
            "t" => r#1,
            "x" => r#3,
            "y" => keyed r#4}})

engineConeInteriorLatticePoint = method()
engineConeInteriorLatticePoint ConeLPComputation := List => C -> (
    rawStartComputation raw C;
    r := rawConeLPResult raw C;
    if r#0 == 0 then {true, r#2}
    else coneAnswer(matrix C, engineRowIds C, r))

engineIsInterior = method()
engineIsInterior(ConeLPComputation, List) := Boolean => (C, w) -> (
    n := C.NumberOfVariables;
    if #w != n or not all(w, a -> instance(a, ZZ)) then
        error("expected a list of ", n, " integers, one for each variable");
    rawConeLPIsInterior(raw C, raw map(ZZ^1, ZZ^n, {w})))

engineConeLPStats = method()
engineConeLPStats ConeLPComputation := HashTable => C -> (
    s := rawConeLPStats raw C;
    hashTable {"solves" => s#0, "cold restarts" => s#1, "failures" => s#2})

engineConeInteriorLatticePoint Matrix := List => Z -> (
    checkZZ(Z, "the inequalities");
    coneAnswer(Z, toList(0 .. numRows Z - 1), rawConeLatticeInteriorPoint raw Z))

------------------------------------------------------------------------
-- Documentation
------------------------------------------------------------------------

beginDocumentation()

doc ///
  Key
    EnginePolyhedra
  Headline
    polyhedral computations in the engine of Macaulay2
  Description
    Text
      This package gives access to polyhedral routines written in C++ in the
      engine of Macaulay2.  It has no dependencies; other packages (such as
      @TO "Triangulations::Triangulations"@) build on it.
    Text
      @UL {
          {TO engineRegularTriangulation, ": the regular triangulation of a point or
              vector configuration given by heights, computed exactly"},
          {TO ConeLPComputation, ": linear programs deciding whether the interior of a
              cone is nonempty, for a sequence of cones that differ in a few inequalities"},
          {TO (engineConeInteriorLatticePoint, Matrix), ": the same question for one cone"}
          }@
    Text
      Conventions: a configuration of points or vectors is given by the columns of a
      matrix; a cone is given by the rows $z$ of a matrix, as
      $\{x : z \cdot x \ge 0\}$, and the cone functions are about its interior
      $\{x : z \cdot x > 0\}$ (a zero row is treated as the strict inequality $0 \cdot x > 0$, so the
      interior counts as empty; this matters only for zero rows).  These matrices must be over @TO ZZ@, with entries
      less than $2^{63}$ in absolute value.  For rational data, clear denominators
      first: multiplying a whole configuration, or a single inequality, by a
      positive integer does not change the answer, for example
      {\tt lift(d * A, ZZ)}, where $d$ is a common denominator of the entries
      of $A$.  Heights may be rational.  All answers are exact.
///

doc ///
  Key
    engineRegularTriangulation
    (engineRegularTriangulation, Matrix, List)
    (engineRegularTriangulation, Matrix, Matrix)
    (engineRegularTriangulation, Matrix)
    [engineRegularTriangulation, Strategy]
  Headline
    the regular triangulation given by heights (with tiebreakers)
  Usage
    engineRegularTriangulation(V, h)
    engineRegularTriangulation(V, H)
    engineRegularTriangulation V
  Inputs
    V:Matrix
      over @TO ZZ@, of rank equal to its number of rows, whose columns
      are distinct; they are the points (in homogeneous coordinates) or vectors
      of a configuration
    h:List
      of integers or rational numbers, one height for each column of $V$
    H:Matrix
      over @TO ZZ@ or @TO QQ@, with one column for each column of $V$, whose rows
      are height levels, compared in order
    Strategy=>String
      {\tt "incremental"}, a beneath-beyond algorithm, or
      {\tt "subset"}, which tests every subset of the columns of size the number
      of rows of $V$ (slow; this is here as an independent check)
  Outputs
    :List
      the maximal cells, each a sorted list of 0-based column indices of $V$, in
      lexicographic order; or @TO null@ if the heights are not valid (see below)
  Description
    Text
      The heights are compared lexicographically: by the first level, then, for
      ties, by the second level, and so on; remaining ties are broken by the
      column index, a column with a smaller index being lifted higher.  So the
      answer is always a triangulation, refining the regular subdivision given by
      the first height level.  With no heights, the answer is the placing
      triangulation for the columns in reverse order: the last column is placed
      first, and column 0 last (a column placed later is lifted higher).
    Text
      For example, take the points $1, 0, 2$ on a line (columns 0, 1, 2).
      Placing the last column first: $2$, then $0$, gives the segment $[0, 2]$,
      and then $1$ is inside it, so column 0 is in no cell.  Placing in the
      order of the columns would instead give @TT "{{0,1},{0,2}}"@.  For the
      points $2, 0, 1$, placing $1$, then $0$, then $2$ gives the segments
      $[0,1]$ and $[1,2]$, that is, the cells @TT "{1,2}"@ and @TT "{0,2}"@.
    Example
      engineRegularTriangulation matrix {{1,1,1}, {1,0,2}}
      engineRegularTriangulation matrix {{1,1,1}, {2,0,1}}
    Text
      If the columns of $V$ lie on an affine hyperplane, as when they are points
      in homogeneous coordinates, the cells form a regular triangulation of their
      convex hull.  The unit square:
    Example
      V = matrix {{1,1,1,1}, {0,1,0,1}, {0,0,1,1}}
      engineRegularTriangulation(V, {0,1,0,0})
      engineRegularTriangulation V
    Text
      A second level only matters where the first one ties:
    Example
      engineRegularTriangulation(V, matrix {{0,0,0,0}, {0,1,0,0}})
    Text
      A point lifted high enough is in no cell: here the center of the square
      (with the coordinates doubled).
    Example
      V = matrix {{1,1,1,1,1}, {0,2,0,2,1}, {0,0,2,2,1}};
      engineRegularTriangulation(V, {0,0,0,0,5})
      engineRegularTriangulation(V, {0,0,0,0,-5})
    Text
      Otherwise the cells are the maximal cones of a simplicial fan with support
      the cone spanned by the columns.  The heights must be valid:
      $\sum \mu_j h_j \ge 0$ (for the perturbed heights) whenever $\mu \ge 0$
      and $\sum \mu_j v_j = 0$.  If they are not, the answer is @TO null@.
      This can happen only if the cone contains a line, or some column is zero
      (the heights of a zero column must be nonnegative, for the perturbed
      heights).  Here the columns span all of $\RR^2$:
    Example
      V = matrix {{1,0,-1,0}, {0,1,0,-1}}
      engineRegularTriangulation(V, {1,1,1,1})
      engineRegularTriangulation(V, {-1,1,-1,1})
    Text
      A zero column, in the cone of the first quadrant:
    Example
      V = matrix {{1,0,0}, {0,1,0}}
      engineRegularTriangulation(V, {0,0,1})
      engineRegularTriangulation(V, {0,0,-1})
    Text
      The computation uses 128-bit integers when an a priori (Hadamard) bound shows
      that no intermediate value can overflow them, and FLINT's arbitrary precision
      integers otherwise.  Either way, the answer is exact.
  Caveat
    For a configuration of lower rank, or with two equal columns, an error is
    raised.
  SeeAlso
    EnginePolyhedra
///

doc ///
  Key
    ConeLPComputation
  Headline
    a linear program for the interior of a rational cone, whose inequalities can change
  Description
    Text
      A cone LP decides whether the interior of the cone
      $C = \{x \in \RR^n : z \cdot x \ge 0 \text{ for every row } z\}$ is nonempty,
      for a list of integer rows $z$, and gives either an integer point of the
      interior, or a certificate that it is empty.  When no row is zero, the
      interior of $C$ is $\{x : z \cdot x > 0 \text{ for every row } z\}$
      (a zero row is treated as the strict inequality $0 \cdot x > 0$, so the
      interior counts as empty; this matters only for zero rows).  A cone LP has
      a fixed number $n \ge 0$ of
      {\em variables}, the coordinates of $x = (x_1, \ldots, x_n)$: every row $z$ is
      an integer vector of length $n$ (a row of a matrix with $n$ columns), and the
      cone lies in $\RR^n$.  The number of variables is set when the cone LP is
      made, by @TO engineConeLP@, and does not change.  Rows can be added and deleted, and each solve
      starts from the solution of the previous one.  So a sequence of cones that
      differ in a few rows, as along a walk through flips of triangulations, or in
      a depth first search adding and removing blocks of rows, is solved much
      faster than one cone at a time.
    Text
      The functions:
    Text
      @UL {
          {TO engineConeLP, ": a new cone LP, with no rows or with the rows of a matrix"},
          {TO engineAddRows, ": adds rows; returns their ids"},
          {TO engineDeleteRows, ": deletes rows, by id"},
          {TO engineRowIds, " and ", TO (matrix, ConeLPComputation), ": the current rows"},
          {TO (engineConeInteriorLatticePoint, ConeLPComputation), ": solves: an integer
              point of the interior of the cone, or a certificate that it is empty"},
          {TO engineIsInterior, ": whether a given integer vector is in the interior of the
              cone (no LP)"},
          {TO engineConeLPStats, ": the number of solves, cold restarts and failures"}
          }@
    Text
      Each row has an id, a nonnegative integer, which does not change while the
      row is there, and is not used again after the row is deleted.
    Example
      C = engineConeLP 2
      ids = engineAddRows(C, matrix {{1,0}, {0,1}, {1,1}})
      engineConeInteriorLatticePoint C
    Text
      Deleting the row $(0,1)$ and adding $(-1,0)$ makes the cone empty: the
      rows $(1,0)$ and $(-1,0)$ add up to 0.  The certificate is a hash table
      from row ids to positive integers.
    Example
      engineDeleteRows(C, {ids#1})
      engineAddRows(C, matrix {{-1,0}})
      engineConeInteriorLatticePoint C
      engineRowIds C
      matrix C
    Text
      Deleting $(-1,0)$ again, the next solve starts from the previous one.
    Example
      engineDeleteRows(C, {3})
      engineConeInteriorLatticePoint C
      engineConeLPStats C
    Text
      The linear program maximizes $t$ subject to $t \ge 0$, $z \cdot x - t \ge 0$
      for every row, and $-1 \le x_i \le 1$, in floating point, with GLPK.  When $t > 0$, a
      multiple of $x/t$ is rounded to an integer vector, which is checked exactly.
      When $t = 0$, a certificate is computed exactly from the rows on which the
      dual solution is positive.  Only if one of these steps fails (this should be
      rare) is the answer not exact; then @TO engineConeInteriorLatticePoint@ says so,
      and says what happened.
  SeeAlso
    engineConeInteriorLatticePoint
    EnginePolyhedra
///

doc ///
  Key
    engineConeLP
    (engineConeLP, ZZ)
    (engineConeLP, Matrix)
  Headline
    a new cone LP computation
  Usage
    C = engineConeLP n
    C = engineConeLP Z
  Inputs
    n:ZZ
      the number of variables, nonnegative
    Z:Matrix
      over @TO ZZ@, whose rows $z$ are the inequalities $z \cdot x > 0$
  Outputs
    C:ConeLPComputation
      in $n$ variables with no rows, or in {\tt numColumns Z} variables with the
      rows of $Z$ (with ids $0, 1, \ldots$)
  Description
    Example
      C = engineConeLP 3
      C = engineConeLP matrix {{1,0,0}, {0,1,0}, {3,-2,6}}
      matrix C
  SeeAlso
    ConeLPComputation
    engineAddRows
    engineDeleteRows
    engineConeInteriorLatticePoint
///

doc ///
  Key
    engineAddRows
    (engineAddRows, ConeLPComputation, Matrix)
  Headline
    add inequalities to a cone LP
  Usage
    ids = engineAddRows(C, Z)
  Inputs
    C:ConeLPComputation
    Z:Matrix
      over @TO ZZ@, with one column for each variable of $C$, whose rows
      $z$ are the new inequalities $z \cdot x > 0$
  Outputs
    ids:List
      the ids of the new rows, in order
  Description
    Example
      C = engineConeLP 2;
      engineAddRows(C, matrix {{1,0}, {0,1}})
      engineAddRows(C, matrix {{3,-2}})
      matrix C
  SeeAlso
    ConeLPComputation
    engineDeleteRows
    engineRowIds
///

doc ///
  Key
    engineDeleteRows
    (engineDeleteRows, ConeLPComputation, List)
  Headline
    delete inequalities from a cone LP
  Usage
    engineDeleteRows(C, ids)
  Inputs
    C:ConeLPComputation
    ids:List
      of distinct ids of current rows of $C$
  Consequences
    Item
      the rows with these ids are deleted.  If an id is not that of a current
      row, or occurs twice, an error is raised, and no row is deleted.
  Description
    Example
      C = engineConeLP matrix {{1,0}, {0,1}, {1,1}};
      engineDeleteRows(C, {0, 2})
      engineRowIds C
      matrix C
  SeeAlso
    ConeLPComputation
    engineAddRows
///

doc ///
  Key
    engineRowIds
    (engineRowIds, ConeLPComputation)
    (matrix, ConeLPComputation)
  Headline
    the current inequalities of a cone LP
  Usage
    engineRowIds C
    matrix C
  Inputs
    C:ConeLPComputation
  Outputs
    :List
      {\tt engineRowIds C}: the ids of the current rows, in the order of the rows
      of {\tt matrix C}
    :Matrix
      {\tt matrix C}: over @TO ZZ@, whose rows are the current rows of $C$
  Description
    Example
      C = engineConeLP 2;
      engineAddRows(C, matrix {{1,0}, {0,1}, {1,1}});
      engineDeleteRows(C, {1});
      engineAddRows(C, matrix {{2,-1}});
      engineRowIds C
      matrix C
  SeeAlso
    ConeLPComputation
///

doc ///
  Key
    engineIsInterior
    (engineIsInterior, ConeLPComputation, List)
  Headline
    whether an integer vector is in the interior of the cone of a cone LP
  Usage
    engineIsInterior(C, w)
  Inputs
    C:ConeLPComputation
    w:List
      of integers, one for each variable of $C$
  Outputs
    :Boolean
      whether $z \cdot w > 0$ for every current row $z$ of $C$ (true if there are
      no rows)
  Description
    Text
      This is an exact test, and solves no linear program.  It can be used, for
      example, to see whether a point found before some rows changed is still in
      the interior.
    Example
      C = engineConeLP matrix {{1,0}, {1,1}};
      engineIsInterior(C, {1,0})
      engineIsInterior(C, {0,1})
  SeeAlso
    ConeLPComputation
    engineConeInteriorLatticePoint
///

doc ///
  Key
    engineConeLPStats
    (engineConeLPStats, ConeLPComputation)
  Headline
    statistics of a cone LP
  Usage
    engineConeLPStats C
  Inputs
    C:ConeLPComputation
  Outputs
    :HashTable
      with keys {\tt "solves"} (the number of calls to the LP solver; a cone
      with no rows or no variables is answered without one),
      {\tt "cold restarts"} (the number of those that could not start from the
      previous solution) and {\tt "failures"} (the number of solves in which the
      LP solver failed; each gives the answer @TT "{null, H}"@ of
      @TO engineConeInteriorLatticePoint@ with {\tt H#"reason"} the string
      {\tt "the linear program solver failed"}.  The other {\tt null} answers
      are not counted)
  Description
    Example
      C = engineConeLP matrix {{1,0}, {0,1}};
      engineConeInteriorLatticePoint C;
      engineAddRows(C, matrix {{1,-1}});
      engineConeInteriorLatticePoint C;
      engineConeLPStats C
  SeeAlso
    ConeLPComputation
///

doc ///
  Key
    engineConeInteriorLatticePoint
    (engineConeInteriorLatticePoint, Matrix)
    (engineConeInteriorLatticePoint, ConeLPComputation)
  Headline
    an integer point of the interior of a cone, or a certificate that it is empty
  Usage
    engineConeInteriorLatticePoint Z
    engineConeInteriorLatticePoint C
  Inputs
    Z:Matrix
      over @TO ZZ@, whose rows $z$ give the cone $\{x : z \cdot x \ge 0\}$
    C:ConeLPComputation
      the cone is given by the current rows of $C$
  Outputs
    :List
      @TT "{true, w}"@, @TT "{false, y}"@ or @TT "{null, H}"@, see below
  Description
    Text
      This solves a linear program, in floating point, and makes its answer
      exact.  The rows are referred to by their keys: for a matrix $Z$, the key
      of a row is its number $0, 1, \ldots$; for a cone LP $C$, it is its row id
      (see @TO engineRowIds@), which does not change when other rows are deleted.
      The answer is one of:
    Text
      @UL {
          {TT "{true, w}", ": the interior is nonempty; ", TT "w", " is a list of
              integers with ", TEX "$z \\cdot w > 0$", " for every row ",
              TEX "$z$", " (checked exactly), with gcd 1 (", TT "w = 0",
              " if there are no rows)"},
          {TT "{false, y}", ": the interior is empty; ", TT "y", " is a
              certificate, by Gordan's theorem: a hash table from the keys of
              some of the rows to positive integers, with ",
              TEX "$\\sum y_i z_i = 0$", " exactly (the sum over the keys of ",
              TT "y", ")"},
          {TT "{null, H}", ": the answer could not be made exact (this should be
              rare).  Use another method then.  ", TT "H", " is a hash table
              describing what happened, see below"}
          }@
    Example
      Z = matrix {{1,0}, {-1,1}, {0,-1}, {0,1}}
      engineConeInteriorLatticePoint Z
      engineConeInteriorLatticePoint Z^{0,1,3}
    Text
      To check a certificate:
    Example
      (b, y) = toSequence engineConeInteriorLatticePoint Z;
      sum(keys y, i -> y#i * Z^{i}) == 0
    Text
      For instance, a heft vector for a list of degrees is a vector having
      positive dot product with each degree:
    Example
      degs = {{1,0}, {0,1}, {1,1}, {-1,2}};
      engineConeInteriorLatticePoint matrix degs
    Text
      For a cone LP $C$, the linear program is solved for the current rows of
      $C$, starting from the previous solve, and the computation is kept for the
      next one.  Apart from that, {\tt engineConeInteriorLatticePoint Z} gives the
      same answer as {\tt engineConeInteriorLatticePoint engineConeLP Z}.
    Example
      C = engineConeLP matrix {{1,0}, {0,1}};
      engineConeInteriorLatticePoint C
      ids = engineAddRows(C, matrix {{-1,-1}})
      engineConeInteriorLatticePoint C
      engineDeleteRows(C, {0});
      engineAddRows(C, matrix {{2,1}});
      engineConeInteriorLatticePoint C
    Text
      The linear program, for the rows $z$ in $n$ variables, is: maximize
      $t$ subject to $t \ge 0$, $z \cdot x - t \ge 0$ for every row $z$, and
      $-1 \le x_j \le 1$ for $j = 1, \ldots, n$.  The interior is nonempty
      exactly when the maximum is positive.  In the answer @TT "{null, H}"@,
      {\tt H} has the keys:
    Text
      @UL {
          {TT "\"reason\"", ": a string, one of ",
              TT "\"the linear program solver failed\"", ", ",
              TT "\"no exact interior point could be made from the linear program's
              answer\"", " (the maximum is positive, but rounding a multiple of ",
              TEX "$x/t$", " gave no integer point of the interior), or ",
              TT "\"no exact certificate could be made from the linear program's
              answer\"", " (the maximum is 0)"},
          {TT "\"t\"", ": the maximum found, a real number (0 if the solver failed)"},
          {TT "\"x\"", ": the point found, a list of ", TEX "$n$", " real numbers
              (empty if the solver failed)"},
          {TT "\"y\"", ": only when the maximum is 0: the dual solution, a hash table
              from the keys of the rows to positive real numbers, with ",
              TEX "$\\sum y_i z_i$", " approximately 0 (the rows where it is 0 are
              left out); otherwise an empty hash table"}
          }@
  SeeAlso
    ConeLPComputation
    engineIsInterior
///

------------------------------------------------------------------------
-- Tests
------------------------------------------------------------------------

TEST /// -- engineRegularTriangulation: small examples, options, errors
  V = matrix {{1,1,1,1}, {0,1,0,1}, {0,0,1,1}};
  assert(engineRegularTriangulation V == {{0,1,2},{1,2,3}});
  assert(engineRegularTriangulation(V, {0,1,0,0}) == {{0,1,3},{0,2,3}});
  assert(engineRegularTriangulation(V, matrix {{0,0,0,0},{0,1,0,0}}) == {{0,1,3},{0,2,3}});
  assert(engineRegularTriangulation(V, {0,1/2,0,0}) == {{0,1,3},{0,2,3}});
  assert(engineRegularTriangulation(V, {0,0,0,0}) == engineRegularTriangulation V);
  assert(engineRegularTriangulation(V, {0,1,0,0}, Strategy => "subset") == {{0,1,3},{0,2,3}});
  -- with no heights: the placing triangulation for the columns in reverse order.
  -- Points 1, 0, 2: place 2, then 0, then 1, which is in no cell (placing in
  -- column order would give {{0,1},{0,2}}).  Points 2, 0, 1: place 1, then 0,
  -- then 2, giving the segments [0,1] and [1,2].
  V3 = matrix {{1,1,1}, {1,0,2}};
  assert(engineRegularTriangulation V3 == {{1,2}});
  assert(engineRegularTriangulation(V3, Strategy => "subset") == {{1,2}});
  -- a zero column: the first nonzero level of its heights must be positive
  V4 = matrix {{1,0,0}, {0,1,0}};
  assert(engineRegularTriangulation(V4, {0,0,1}) == {{0,1}});
  assert(engineRegularTriangulation(V4, {0,0,0}) == {{0,1}});
  assert(engineRegularTriangulation(V4, {0,0,-1}) === null);
  assert(engineRegularTriangulation(V4, {0,0,-1}, Strategy => "subset") === null);
  assert(engineRegularTriangulation(V4, matrix {{0,0,0},{0,0,-1}}) === null);
  assert(engineRegularTriangulation(V4, matrix {{0,0,1},{0,0,-1}}) == {{0,1}});
  V3rev = matrix {{1,1,1}, {2,0,1}};
  assert(engineRegularTriangulation V3rev == {{0,2},{1,2}});
  assert(engineRegularTriangulation(V3rev, Strategy => "subset") == {{0,2},{1,2}});
  -- a configuration over QQ is an error (rational heights are fine)
  assert(try (engineRegularTriangulation((1/3) * (V ** QQ), {0,1,0,0}); false) else true);
  -- not fine
  V2 = matrix {{1,1,1,1,1}, {0,2,0,2,1}, {0,0,2,2,1}};
  assert(engineRegularTriangulation(V2, {0,0,0,0,5}) == {{0,1,2},{1,2,3}});
  assert(#engineRegularTriangulation(V2, {0,0,0,0,-5}) == 4);
  -- a vector configuration whose cone is RR^2: valid and invalid heights
  W = matrix {{1,0,-1,0}, {0,1,0,-1}};
  assert(engineRegularTriangulation(W, {1,1,1,1}) == {{0,1},{0,3},{1,2},{2,3}});
  assert(engineRegularTriangulation(W, {-1,1,-1,1}) === null);
  -- errors
  assert(try (engineRegularTriangulation(V, {0,1,0}); false) else true);
  assert(try (engineRegularTriangulation(V, Strategy => "foo"); false) else true);
  assert(try (engineRegularTriangulation(matrix {{1,1},{0,0}}); false) else true);  -- rank 1
  assert(try (engineRegularTriangulation(matrix {{1,1,1},{0,1,1}}); false) else true);  -- equal columns
  assert(try (engineRegularTriangulation(V ** RR); false) else true);
///

TEST /// -- engineRegularTriangulation: the two algorithms agree, and the cells
         -- of each triangulation of a point configuration have the same total volume
  setRandomSeed 7;
  count = 0;
  for trial from 1 to 20 do (
      d := random(2, 3);
      n := random(d + 2, d + 7);
      V := matrix {toList(n : 1)} || random(ZZ^d, ZZ^n, Height => 10);
      if rank V < d + 1 or #unique entries transpose V < n then continue;
      vol := null;
      for k from 0 to 3 do (
          H := if k == 0 then map(ZZ^0, ZZ^n, 0) else random(ZZ^1, ZZ^n, Height => 5);
          T := engineRegularTriangulation(V, H);
          assert(T == engineRegularTriangulation(V, H, Strategy => "subset"));
          assert all(T, c -> #c == d + 1 and det V_c != 0);
          v := sum(T, c -> abs det V_c);
          if vol === null then vol = v else assert(v == vol));
      count = count + 1);
  assert(count >= 12);
///

TEST /// -- cone LPs: examples, errors, and random sequences of additions and deletions
  -- checks an answer of engineConeInteriorLatticePoint C, exactly, against the rows of C
  checkAnswer = (C, a) -> (
      A := matrix C;
      assert(a#0 =!= null);
      if a#0 then (
          assert(#a#1 == numColumns A);
          assert engineIsInterior(C, a#1);
          if numRows A > 0 then
              assert all(flatten entries(A * transpose matrix {a#1}), x -> x > 0))
      else (
          y := a#1;
          assert(#y > 0 and all(values y, c -> c > 0));
          ids := engineRowIds C;
          assert(sum(#ids, i -> (y#(ids#i) ?? 0) * A^{i}) == 0)));
  -- examples
  C = engineConeLP 2;
  assert(toString C == "ConeLPComputation(2 variables, 0 rows)");
  assert(engineConeInteriorLatticePoint C == {true, {0,0}});
  assert(engineAddRows(C, matrix {{1,0},{0,1},{1,1}}) == {0,1,2});
  assert(engineConeInteriorLatticePoint C == {true, {1,1}});
  assert(engineIsInterior(C, {1,1}) and not engineIsInterior(C, {1,0}));
  engineDeleteRows(C, {1});
  assert(engineAddRows(C, matrix {{-1,0}}) == {3});
  assert(engineConeInteriorLatticePoint C === {false, hashTable {0 => 1, 3 => 1}});
  assert(engineRowIds C == {0,2,3});
  assert(matrix C == matrix {{1,0},{1,1},{-1,0}});
  stats = engineConeLPStats C;
  assert(sort keys stats == {"cold restarts", "failures", "solves"});
  assert(stats#"failures" == 0);
  -- inequalities over QQ are an error
  assert(try (engineConeLP matrix {{1/2, -1/3}, {-1/5, 1/7}}; false) else true);
  assert(try (engineAddRows(engineConeLP 2, matrix {{1/2, -1/3}}); false) else true);
  assert(try (engineConeInteriorLatticePoint matrix {{1/2, -1/3}}; false) else true);
  -- n = 0
  C = engineConeLP 0;
  assert(engineConeInteriorLatticePoint C == {true, {}});
  engineAddRows(C, map(ZZ^2, ZZ^0, 0));
  assert(engineConeInteriorLatticePoint C === {false, hashTable {0 => 1}});
  -- errors
  C = engineConeLP 2;
  assert(try (engineConeLP(-1); false) else true);
  assert(try (engineAddRows(C, matrix {{1,2,3}}); false) else true);
  assert(try (engineAddRows(C, matrix {{1.5, 2}}); false) else true);
  ids = engineAddRows(C, matrix {{1,0},{0,1}});
  assert(try (engineDeleteRows(C, {17}); false) else true);
  assert(try (engineDeleteRows(C, {ids#0, ids#0}); false) else true);
  assert(engineRowIds C == ids);
  assert(try (engineIsInterior(C, {1,2,3}); false) else true);
  -- engineConeInteriorLatticePoint of a matrix: edge cases
  assert(engineConeInteriorLatticePoint map(ZZ^0, ZZ^3, 0) == {true, {0,0,0}});
  assert(engineConeInteriorLatticePoint map(ZZ^2, ZZ^0, 0) === {false, hashTable {0 => 1}});
  assert(engineConeInteriorLatticePoint matrix {{-1,0},{1,0},{0,-1}} === {false, hashTable {0 => 1, 1 => 1}});
  -- a zero row counts as 0 . x > 0: the interior counts as empty
  assert(engineConeInteriorLatticePoint matrix {{1,0},{0,0}} === {false, hashTable {1 => 1}});
  C = engineConeLP matrix {{1,0},{0,0}};
  assert(engineConeInteriorLatticePoint C === {false, hashTable {1 => 1}});
  assert(not engineIsInterior(C, {1,0}));
  -- random sequences: each answer is checked exactly, and agrees with
  -- engineConeInteriorLatticePoint of the matrix of the same rows, and with the older,
  -- independent LP code rawConeInteriorPoint (which uses A x < 0)
  debug Core;
  setRandomSeed 3;
  randomRow = (n, h) -> (
      z := apply(n, j -> random(-4, 4));
      if sum(n, j -> z#j * h#j) < 0 and random 1.0 < 0.7 then - z else z);
  counts = new MutableHashTable from {true => 0, false => 0};
  for s from 1 to 8 do (
      n := random(2, 6);
      h := apply(n, j -> random(-3, 3));
      C := engineConeLP n;
      for iter from 1 to 25 do (
          ids := engineRowIds C;
          if #ids < n or random 3 > 0 then
              engineAddRows(C, matrix apply(random(1, 3), i -> randomRow(n, h)))
          else
              engineDeleteRows(C, take(shuffle ids, random(1, min(3, #ids))));
          a := engineConeInteriorLatticePoint C;
          checkAnswer(C, a);
          b := engineConeInteriorLatticePoint matrix C;
          assert(a#0 === b#0);
          if not b#0 then (
              assert(all(values b#1, c -> c > 0) and all(keys b#1, i -> 0 <= i and i < numRows matrix C));
              assert(sum(keys b#1, i -> b#1#i * (matrix C)^{i}) == 0));
          old := flatten entries map(RR_53, rawConeInteriorPoint raw(- matrix C));
          assert(a#0 === (old#0 == 1));
          counts#(a#0) = counts#(a#0) + 1));
  assert(counts#true > 20 and counts#false > 20);
///

TEST /// -- the answer {null, H}, from made up engine answers (status, t, w, x, y)
  debug EnginePolyhedra
  Z = matrix {{1,0}, {-1,0}, {0,1}};
  -- the solver failed
  a = coneAnswer(Z, {5,6,7}, (2, 0., {}, {}, {}));
  assert(a#0 === null and a#1#"reason" == "the linear program solver failed");
  assert(a#1#"t" == 0 and a#1#"x" == {} and a#1#"y" === hashTable {});
  -- t > 0, but x gave no exact interior point
  a = coneAnswer(Z, {5,6,7}, (2, .5, {}, {.5, .5}, {}));
  assert(a#0 === null and match("interior point", a#1#"reason") and a#1#"x" == {.5, .5});
  -- t = 0, duals from which no exact certificate can be made (y Z is far from 0)
  a = coneAnswer(Z, {5,6,7}, (1, 0., {}, {0., 0.}, {1., 0., 1.}));
  assert(a#0 === null and match("certificate", a#1#"reason"));
  assert(a#1#"y" === hashTable {5 => 1., 7 => 1.});
  -- t = 0, good duals: the certificate is keyed by the given keys
  assert(coneAnswer(Z, {5,6,7}, (1, 0., {}, {0., 0.}, {.5, .5, 0.})) === {false, hashTable {5 => 1, 6 => 1}});
///

-*
  restart
  needsPackage "EnginePolyhedra"
*-
TEST /// -- MES
  -- engineRegularTriangulation
  -- How
  A = matrix{{483753485729853728957238972, 26713542167351263521765376156237615, 263521352135968948569876},
      {234123521435624, 670978597850978, 56097659078560978570}}
  (ans, err) = trap engineRegularTriangulation A
  assert(ans === null and instance(err, Error))

  A = matrix{{2^63-1, 2^63, 2^63+1}, {1, 3, 5}}
  (ans, err) = trap engineRegularTriangulation A
  assert(ans === null and instance(err, Error))
  
  A = matrix{{1/3, 2/5, 2/3}, {1/5, 1/3, 1/5}}
  (ans, err) = trap engineRegularTriangulation A
  assert(ans === null and instance(err, Error))
  
  A = matrix{{1,1,1,1,1},{1,2,3,4,5},{1,4,9,16,25}}
  engineRegularTriangulation A
  (ans, err) = trap engineRegularTriangulation A
  assert(err === null)

  A = transpose matrix {
      {-1, 0, 0, 0},
      {-1, 0, 0, 1},
      {-1, 0, 1, 0},
      {-1, 2, -1, -1},
      {1, -1, 0, 0},
      {1, -1, 0, 1},
      {1, -1, 1, 0},
      {1, 1, -1, -1}}
  assert(
      engineRegularTriangulation A === {
        {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5},
        {2, 3, 4, 6}, {2, 3, 5, 6}, {2, 4, 5, 6}, {3, 4, 5, 7},
        {3, 4, 6, 7}, {3, 5, 6, 7}, {4, 5, 6, 7}}
      )
  assert(
      engineRegularTriangulation A ===
      engineRegularTriangulation(A, Strategy => "subset")
      )

  engineRegularTriangulation(A, Strategy => "subset")
  assert(
      engineRegularTriangulation(A, {0, 12, 5, 1, 2, 7, 8, 4}) === 
      engineRegularTriangulation(A, {0, 12, 5, 1, 2, 7, 8, 4}, Strategy => "subset")
      )
  A1 = (A | matrix{4:{0}}) || matrix{{9:1}}
  assert(
      engineRegularTriangulation(A1, matrix{{8:0, -100}}) ==
      engineRegularTriangulation(A1, matrix{{8:0, -100}}, Strategy => "subset")
      )
///
end--

restart
uninstallPackage "EnginePolyhedra"
restart
installPackage "EnginePolyhedra"
check "EnginePolyhedra"

installPackage("EnginePolyhedra", FileName => "EnginePolyhedra.m2")

