-- TODO:
--  obtain a fine regular triangulation of an acyclic vector configuration
--  wallCircuits, secondaryCone, decondaryFan need debugging
--  neighbors, generateTriangulations, what else?  Need to work given a non-fine triangulation...
--  either make secondaryCone/Fan non-exported, or add to documentation on front page
--  two examples from front page: a polytope, and a fan.
--  check over all doc, which was created with the help of claude.
--  interiorLatticePoint: should be not exported for now.
--  code provided for isRegularTriangulation, regularTriangulationWeights avoiding topcom.
--    this code has not been tested much...
--  fix tests
--  other issues?

newPackage(
        "Triangulations",
        Version => "0.7",
        Date => "4 December 2026",
        Authors => {{
                Name => "Mike Stillman", 
                Email => "mikestillman1@gmail.com",
                HomePage=>"https://mikestillman.github.io"
                }},
        Headline => "triangulations of polyhedra and point sets",
        Keywords => {"Combinatorics"},
        PackageImports => {"FourierMotzkin"},
        PackageExports => {
            "Topcom", 
            "Polyhedra" -- for regularTriangulation (we add methods), and in examples and tests
            },
        AuxiliaryFiles => true, -- Triangulations/: notes, e.g. proofs of algorithms
        DebuggingMode => false
        )

BENCHMARK = str -> null -- set to `TEST str` if you wish to run these longer tests

export {
    -- code to be moved to Topcom
    "Chirotope",
    "chirotope",
    "naiveChirotope",
    
    -- types defined here
    "Triangulation",
    "ConeLPComputation",

    "triangulation",
    "vectors",
    "isStar",
    "refinesFaceFan",
    "isFine",
    "galeDual",

    "isRegularTriangulation",
    "regularTriangulationWeights",
    "delaunayWeights",
    "delaunaySubdivision",
    
    "bistellarFlip",
    "flipCandidates",
    "flips",
    "flipNeighbors",
    "secondaryCone",
    "wallCircuits",

    "volumeVector",
    "gkzVector",

    "triangulations",
    "oneTriangulation",
    "simplicialFans",
    "oneSimplicialFan",
    "starFans",
    "oneStarFan",
    "randomTriangulation",
    "randomSimplicialFan",
    "randomStarFan",
    "starFanToTriangulation",
    "starTriangulationToFan",
    "regularSimplicialFan",
    "regularStarFan",
    "regularStarTriangulation",
    "flipGraph",
    "secondaryFan",
    "makeFine",
    
    "allTriangulations",
    "generateTriangulations",
    "regularFineTriangulation", -- of a point set
    "regularFineStarTriangulation", -- of a point set, with origin added
    "regularFineFanTriangulation",-- of a vector configuration (non-acyclic, or acyclic).
    "someTriangulation",
    "fineStarTriangulation", -- don't really need this?
    "neighbors",

    "ConeIndex",
    "Cones",
    "GaleDual",
    "Edges",
    "Steps",

    -- cone LPs
    "coneLP",
    "addRows",
    "deleteRows",
    "rowIds"
    }

protect Cones
importFrom_"Core" {"raw", "rawConeInteriorPoint", "rawStartComputation"}
importFrom_"Topcom" {"callTopcom", "topcomPoints"}

-----------------------------------------------------------
-- Chirotope code.  This could potentially go elsewhere? --
-----------------------------------------------------------
Chirotope = new Type of HashTable

chirotope = method(Options => {Homogenize => true})
chirotope String := Chirotope => opts -> s -> (
    new Chirotope from {
        cache => new CacheTable,
        symbol String => s
        }
    )
chirotope Matrix := Chirotope => opts -> A -> (
    chirotope chirotopeString(A, Homogenize => opts.Homogenize)
    )

toString Chirotope := String => OM -> OM.String

naiveChirotope = method(Options => {Homogenize => true})
naiveChirotope Matrix := Chirotope => opts -> A -> (
    chirotope naiveChirotopeString(A, Homogenize => opts.Homogenize)
    )

Chirotope == Chirotope := Boolean => (C, D) -> toString C === toString D
---- end of Chirotope code --------------------------------

------------------------------------------------------------------------
-- Cone LPs: is the open cone {x in RR^n : z . x > 0 for every row z} nonempty?
-- The engine (e/polyhedra/cone-lp.hpp) solves an LP in floating point and
-- makes an interior answer exact (an integer witness, checked exactly); an
-- empty answer comes with the LP's duals y, from which cilpExactCertificate
-- makes an exact (Gordan) certificate.
--   coneLP, addRows, deleteRows, rowIds, interiorPoint: a ConeLPComputation,
--     whose rows can change; each solve starts from the previous one.
--   coneInteriorLatticePoint A: one cone, A x < 0 (not exported).
-- coneInteriorLatticePoint is a copy of the one in StringTorics/MyPolyhedra
-- (with the old engine LP); keep the two in step until StringTorics uses
-- this one.
------------------------------------------------------------------------

-- The engine functions for cone LPs are only in newer versions of
-- Macaulay2; without them, these functions give an error (and their tests
-- are skipped).
coreFunction := s -> if Core#"private dictionary"#?s then value Core#"private dictionary"#s else null
rawConeLP := coreFunction "rawConeLP"
rawConeLPAddRows := coreFunction "rawConeLPAddRows"
rawConeLPDeleteRows := coreFunction "rawConeLPDeleteRows"
rawConeLPRowIds := coreFunction "rawConeLPRowIds"
rawConeLPRows := coreFunction "rawConeLPRows"
rawConeLPResult := coreFunction "rawConeLPResult"
rawConeLatticeInteriorPoint := coreFunction "rawConeLatticeInteriorPoint"
needConeLP := fn -> if rawConeLP === null then
    error(fn | ": this version of Macaulay2 does not have the engine cone LP (rawConeLP), needed here")

-- integerRows(A, fn): A over ZZ, or each row of A (over QQ) multiplied by a
-- positive integer that clears its denominators; this does not change the
-- cone {x : A x > 0}, or {x : A x < 0}.
integerRows := (A, fn) -> (
    R := ring A;
    if R === ZZ then A
    else if R === QQ then matrix(ZZ, apply(entries A, r -> (
                d := lcm apply(r, a -> denominator a);
                apply(r, a -> lift(d*a, ZZ)))))
    else error(fn | ": expected a matrix over ZZ or QQ"))

-- cilpExactCertificate(A, y): A an m x n matrix over ZZ, y a list of m real
-- numbers, y >= 0, y^T A ~ 0 (the LP's duals).  Returns z in ZZ^m, z >= 0,
-- z != 0, z^T A == 0 exactly, with gcd(z) = 1; or null.
cilpExactCertificate := (A, y) -> (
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
        if all(k, a -> a < 0) then k = - k;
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

coneLP = method()
coneLP ZZ := ConeLPComputation => n -> (
    needConeLP "coneLP";
    if n < 0 then error "coneLP: expected a nonnegative number of variables";
    new ConeLPComputation from {
        symbol RawComputation => rawConeLP n,
        symbol NumberOfVariables => n})
coneLP Matrix := ConeLPComputation => Z -> (
    C := coneLP numColumns Z;
    addRows(C, Z);
    C)

addRows = method()
addRows(ConeLPComputation, Matrix) := List => (C, Z) -> (
    if numColumns Z != C.NumberOfVariables then
        error("addRows: expected a matrix with ", C.NumberOfVariables, " columns");
    rawConeLPAddRows(raw C, raw integerRows(Z, "addRows")))

deleteRows = method()
deleteRows(ConeLPComputation, List) := (C, ids) -> (
    if not all(ids, i -> instance(i, ZZ)) then error "deleteRows: expected a list of row ids";
    rawConeLPDeleteRows(raw C, ids);)

rowIds = method()
rowIds ConeLPComputation := List => C -> rawConeLPRowIds raw C

matrix ConeLPComputation := Matrix => opts -> C -> map(ZZ, rawConeLPRows raw C)

-- interiorPoint is a method function of Polyhedra (on Polyhedron).
interiorPoint ConeLPComputation := List => C -> (
    rawStartComputation raw C;
    r := rawConeLPResult raw C;
    if r#0 == 0 then {true, r#2}
    else if r#0 == 1 then (
        ids := rowIds C;
        z := cilpExactCertificate(matrix C, r#4);
        if z === null then {null, r}
        else {false, hashTable for i from 0 to #z-1 list if z#i > 0 then ids#i => z#i else continue})
    else {null, r})

-- coneInteriorLatticePoint A
--   A: m x n matrix over ZZ (or QQ); each ROW is an inequality A_i x <= 0
--     of the cone C = {x in RR^n | A x <= 0}.
--   Decides whether C is strictly feasible, i.e. whether there is x with
--   A x < 0 in every row (equivalently: C is full dimensional and A has no
--   zero row).  "Interior" here always means this: it depends on A, not just
--   on the set C.  E.g. for n = 0 and m > 0 the answer is false, although
--   C = RR^0 is open in RR^0.
--   Uses the engine (rawConeLatticeInteriorPoint, an LP via glpk, the
--   interior answer made exact there), and cilpExactCertificate.
--   Returns one of
--     {true,  v}  v in ZZ^n (a list), A v < 0 in every row.  If m > 0, then
--                 gcd(v) = 1; if m = 0, then v = 0 (and v = {} if n = 0).
--     {false, y}  y in ZZ^m (a list), y >= 0, y != 0, y^T A = 0 (Gordan
--                 certificate: no x has A x < 0).
--     {null,  r}  the LP's floating answer could not be made exact;
--                 r is (status, t, w, x, y) from rawConeLatticeInteriorPoint.
--   Only {true,_} and {false,_} are certified; {null,_} is a numerical failure.
-- For heft vectors: if degs are the degrees (a list of lists), then
--   coneInteriorLatticePoint matrix degs = {true, v} means -v is a heft vector.
coneInteriorLatticePoint = method()
coneInteriorLatticePoint Matrix := List => A -> (
    needConeLP "coneInteriorLatticePoint";
    A = integerRows(A, "coneInteriorLatticePoint");
    r := rawConeLatticeInteriorPoint raw(-A);
    if r#0 == 0 then {true, r#2}
    else if r#0 == 1 then (
        y := cilpExactCertificate(A, r#4);
        if y === null then {null, r} else {false, y})
    else {null, r})

-- coneInteriorLatticePoints(A, rowLists): coneInteriorLatticePoint(A^S) for
-- each list S of row numbers in rowLists (a List of the answers).  The
-- certificates {false, y} are shared: if y >= 0, y A^C = 0 with support C,
-- then A^S x < 0 has no solution whenever C is a subset of S, and no linear
-- program is needed (for the triangulations of one configuration, most
-- non-regular ones are settled this way).  The y returned for S is indexed
-- like S, as for coneInteriorLatticePoint(A^S).
coneInteriorLatticePoints = method()
coneInteriorLatticePoints(Matrix, List) := List => (A, rowLists) -> (
    certs := new MutableHashTable;  -- i => list of (C, yC), with i = max C
    for S in rowLists list (
        inS := set S;
        known := for i in S do (
            if certs#?i then (
                c := for cy in certs#i do if isSubset(cy#0, inS) then break cy;
                if c =!= null then break c));
        if known =!= null then (
            yC := hashTable apply(#(known#0), k -> known#0#k => known#1#k);
            {false, apply(S, i -> yC#i ?? 0)})
        else (
            r := coneInteriorLatticePoint A^S;
            if r#0 === false then (
                pos := positions(r#1, y -> y > 0);
                C := S_pos;
                m := max C;
                certs#m = append(certs#m ?? {}, (C, (r#1)_pos)));
            r))
    )
-- end of coneInteriorLatticePoint code --------------------------------

-- Where to put this? This is really the homogenize...
augment = method()
augment Matrix := (A) -> (
    -- A is a matrix over ZZ
    -- add in a last row of 1's.
    n := numColumns A;
    ones := matrix {{n : 1}};
    A || ones
    )

-- TODO: design decision:
--   The "rays" or "vertices": stored as matrix or list?
--   Store list as vector configuration (i.e. homogenized?)
--   Accessors: max, rays?
Triangulation = new Type of HashTable

net Triangulation := T -> "triangulation " | net max T
toString Triangulation := T -> toString max T
toExternalString Triangulation := T -> "triangulation(transpose matrix" | toExternalString vectors T | "," | toExternalString max T | ", Homogenize => false)"
--expression Triangulation := X -> (describe Triangulation)#0
--describe Triangulation := X -> describe max X

-- Allow both rays and points, i.e. homogenized A or not.
-- Homogenize => null (default) auto-detects from max-simplex sizes:
--   simplex size == numRows A     ⇒ vector configuration (no homogenization)
--   simplex size == numRows A + 1 ⇒ point configuration (homogenize)
-- Pass Homogenize => true / false to force; an explicit value inconsistent
-- with the simplex sizes is an error.
triangulation = method(Options => {Homogenize => null})
triangulation(Matrix, List) := Triangulation => opts -> (A, tri) -> (
    if ring A =!= ZZ and ring A =!= QQ then
        error "expected matrix over ZZ or QQ";
    if #tri == 0 then
        error "empty triangulation: expected at least one max simplex";
    if not all(tri, f -> all(f, p -> instance(p, ZZ))) then
        error "expected a list of list of integers";
    if not all(tri, f -> all(f, p -> 0 <= p and p < numColumns A)) then
        error("expected indices in the range 0..", numColumns A - 1);
    d := numRows A;
    sizes := unique(tri / length);
    if #sizes != 1 then
        error "expected all max simplices to have the same length";
    sz := sizes#0;
    inferred := if sz == d + 1 then true
                else if sz == d then false
                else error("max simplex size ", sz, " inconsistent with ", d, "-row matrix");
    homog := opts.Homogenize;
    if homog === null then homog = inferred
    else if homog =!= inferred then
        error("Homogenize => ", toString homog, " contradicts max simplex size ", sz, " for a ", d, "-row matrix");
    M := if homog then augment A else A;
    newTriangulation(M, transpose entries M, tri)
   )

-- newTriangulation(M, vecs, tri): a Triangulation of the vector configuration M
-- (vecs = transpose entries M), sharing M and vecs with other triangulations of
-- the same configuration (e.g. all those found by one search).  For internal
-- use: only the simplex sizes are checked (topcom output has been invalid:
-- its fine triangulation, points2finetriang, on a cube with the center of a
-- face).  The simplices are sorted, and so is the list of them.
newTriangulation = method()
newTriangulation(Matrix, List, List) := Triangulation => (M, vecs, tri) ->
    newTriangulationSorted(M, vecs, sort(tri/sort))

-- newTriangulationSorted(M, vecs, tri): the same, for a list tri of sorted
-- simplices that is already sorted (not checked).  Used by flipTriangulation:
-- a flip changes only a few simplices, and inserting them into the sorted list
-- (insertSorted) is cheaper than sorting it again (for 20000 simplices, 1.7 ms
-- against 6.5 ms for sort(..., Stable => true) and 55 ms for sort).
-- The simplices are shared (shareCells).
newTriangulationSorted = method()
newTriangulationSorted(Matrix, List, List) := Triangulation => (M, vecs, tri) ->
    makeTriangulation(M, vecs, shareCells(M, tri))

-- columnLists A: transpose entries A (the columns, as lists), made once (cached
-- in A), for the triangulations of A.
columnLists = A -> A.cache#"columnLists" ??= transpose entries A

-- shareCells(M, cells): the list cells, with each cell replaced by the equal
-- one already seen on M, if any (kept in M.cache#"cells"), so that the
-- triangulations of one configuration share their cells.  Many triangulations
-- of one configuration usually have few distinct cells (StringTorics, h11 = 20:
-- 41496 star fans, 3.3 million cones, 1477 distinct), and the garbage collector
-- rescans every live object: keeping the 41496 fans took 68 s with a cell per
-- cone, 20 s with shared cells.  (Lists are immutable, so sharing is safe.)
-- At most sharedCellsLimit cells are kept per configuration (beyond that, new
-- cells are not shared), so that a long walk does not keep every cell it saw.
sharedCellsLimit = 100000
shareCells = (M, cells) -> (
    C := M.cache#"cells" ??= new MutableHashTable;
    if #C < sharedCellsLimit then apply(cells, c -> C#c ??= c)
    else apply(cells, c -> C#c ?? c))

-- makeTriangulation(M, vecs, tri): newTriangulationSorted, without sharing the
-- simplices (flipTriangulation shares only the new ones: the others are
-- already those of the triangulation flipped).
makeTriangulation = (M, vecs, tri) -> (
    if not all(tri, t -> #t == numRows M) then
        error "internal error: simplices of the wrong size";
    T := new Triangulation from {
        cache => new CacheTable,
        symbol vectors => vecs,
        symbol max => tri
        };
    T.cache.matrix = M;
    T
    )
triangulation(List, List) := Triangulation => opts -> (vecs, tri) -> (
    if #vecs == 0 then error "expected non-empty list of points or vectors";
    if not all(vecs, v -> instance(v, List)) then
        error "expected first argument to be a list of lists";
    triangulation(transpose matrix vecs, tri, opts)
   )

vectors = method()
vectors Triangulation := List => T -> T.vectors
max Triangulation := List => T -> T.max
matrix Triangulation := opts -> T -> T.cache.matrix
Triangulation == Triangulation := Boolean => (S, T) -> S === T

-- isWellDefined: exact test, without topcom, that a list of max simplices
-- triangulates its configuration.  M has m rows (a point set is first
-- homogenized), and each simplex is an m-subset of the columns.  The list is
-- a triangulation iff
--   (B) each simplex is a basis (det != 0);
--   (W) for each wall w (an (m-1)-subset of a simplex) and each side of the
--       hyperplane spanned by w: if some column of M lies strictly on that
--       side, then exactly one simplex containing w lies on that side;
--   (A) the sum of the columns of the first simplex lies in exactly one cone.
-- Same test for point sets, pointed vector configurations and complete fans.
-- Proof: Triangulations/isWellDefined-proof.md.
-- triangulationProblem(M, tri): null if tri triangulates the columns of M
-- (see the comment above), otherwise a String saying why not.
triangulationProblem = (M, tri) -> (
    m := numRows M;
    n := numColumns M;
    if #tri == 0 then return "the list of simplices is empty";
    for t in tri do (
        if #t != m then
            return "simplex "|toString t|" has "|#t|" elements, but should have "|m;
        if not all(t, i -> instance(i, ZZ) and 0 <= i and i < n) then
            return "simplex "|toString t|" has an index outside the range 0.."|n-1;
        );
    tri = apply(tri, sort);  -- walls are keyed by vertex set, so sort each simplex
    if #unique tri < #tri then (
        dup := first select(tri, t -> number(tri, t' -> t' == t) > 1);
        return "simplex "|toString dup|" occurs more than once");
    -- (B)
    for t in tri do if det(M_t) == 0 then
        return "the columns of simplex "|toString t|" are linearly dependent";
    -- (W): group the remaining vertices ("apexes") by wall, then check each wall.
    wallApex := new MutableHashTable;
    for t in tri do for a in t do (
        w := select(t, x -> x != a);
        wallApex#w = (if wallApex#?w then wallApex#w else {}) | {a};
        );
    for w in sort keys wallApex do (
        phi := syz transpose M_w;                  -- normal vector of the wall
        s := flatten entries (transpose phi * M);  -- phi . M_i, every column
        for sgn in {1, -1} do (
            onSide := select(n, i -> sgn * s#i > 0);   -- columns strictly on this side
            if #onSide > 0 then (
                apexes := select(wallApex#w, a -> sgn * s#a > 0);
                if #apexes == 0 then (
                    other := sort append(w, first wallApex#w);  -- a simplex on the other side
                    return "simplex "|toString other|" has no neighbor across its facet "
                        |toString w|", but column "|toString first onSide
                        |" lies on that side (a gap)");
                if #apexes > 1 then
                    return "simplices "|toString sort append(w, apexes#0)|" and "
                        |toString sort append(w, apexes#1)
                        |" lie on the same side of their common facet "
                        |toString w|" (they overlap)";
                )));
    -- (A): u0 is in the interior of the first cone.  This rejects lists that
    -- cover the configuration more than once, e.g. a union of two triangulations
    -- with no walls in common.
    u0 := promote(M_(tri#0) * transpose matrix {toList(m : 1)}, QQ);
    others := select(drop(tri, 1), t ->
        all(flatten entries solve(promote(M_t, QQ), u0), x -> x >= 0));
    if #others > 0 then
        return "an interior point of simplex "|toString tri#0|" also lies in simplex "
            |toString first others|" (the simplices cover some region more than once)";
    null
    )

-- wellDefinedTriangulation(M, tri): true if tri triangulates the columns of M.
-- If not, and debugLevel > 0, the reason is printed.
wellDefinedTriangulation = (M, tri) -> (
    p := triangulationProblem(M, tri);
    if p =!= null and debugLevel > 0 then printerr("isWellDefined: "|p);
    p === null
    )

isWellDefined Triangulation := Boolean => T -> wellDefinedTriangulation(matrix T, max T)










-- Regularity with Strategy => Engine.  T is regular iff some height vector w
-- has z . w > 0 for every row z of wallCircuits T, i.e. iff the open
-- secondary cone is nonempty.  coneInteriorLatticePoint decides this, with an
-- exact certificate either way.  If it cannot certify an answer (a numerical
-- failure), we warn and use topcom instead.
--
-- Coordinates.  We use no change of coordinates (no GaleDual): let B
-- be a simplex of T (its columns are a basis of the column space of M) and N
-- the other columns.  Adding a linear function to w changes nothing, so we may
-- take w_B = 0, and then z . w = z_N . w_N (each z is in ker M).  So T is
-- regular iff Z_N t > 0 has a solution t, and then w = (t on N, 0 on B)
-- induces T.  If not, the certificate y >= 0, y != 0, y Z_N = 0 also has
-- y Z = 0 (y Z is in ker M and vanishes on N, and the columns B are
-- independent).  (Working instead in the coordinates t = Q w of
-- secondaryCone gives the same answer, but is much slower for large
-- configurations.)

-- engineRegularity T: the result of coneInteriorLatticePoint, a List
-- {true, w}, {false, y} or {null, r}; warns on {null, r}.  If T is regular,
-- w is a height vector (one entry per column) inducing T.
engineRegularity = method()
engineRegularity Triangulation := List => T -> (
    r := certifiedConePoint(- wallMatrixN T);
    if r#0 =!= true then return r;
    -- r#1 is indexed by N = wallColumnsN T: put 0 on the first simplex B
    N := wallColumnsN T;
    w := new MutableList from (numcols matrix T : 0);
    scan(#N, k -> w#(N#k) = r#1#k);
    {true, toList w})

-- certifiedConePoint A: coneInteriorLatticePoint A, warning if it gave no
-- certified answer (the callers then use topcom).
certifiedConePoint = method()
certifiedConePoint Matrix := List => A -> (
    r := coneInteriorLatticePoint A;
    if r#0 === null then
        printerr "warning: regularity: the linear program gave no certified answer; using topcom instead";
    r)

-- wallColumnsN T: the columns not in the first simplex B of T (see above)
wallColumnsN = method()
wallColumnsN Triangulation := List => T -> toList(0 .. numcols matrix T - 1) - set first max T

-- wallMatrixN T: the rows of wallCircuits T, restricted to the columns
-- wallColumnsN T; over ZZ (rows scaled to integers if matrix T is over QQ).
wallMatrixN = method()
wallMatrixN Triangulation := Matrix => T -> (
    M := matrix T;
    R := ring M;
    wcs := wallCircuits T;
    N := wallColumnsN T;
    if #wcs == 0 then return map(ZZ^0, ZZ^(#N), 0);
    ZN := (map(R^(#wcs), R^(numcols M), wcs/last))_N;
    if R === ZZ then ZN else matrix apply(entries ZN, r -> (
            d := lcm apply(r, denominator);
            apply(r, a -> lift(d * a, ZZ))))
    )

-- normalizeHeights(M, w): the integer height vector (a List), with gcd 1, that
-- is orthogonal to the row space of M and differs from a positive multiple of
-- w by a linear function (so it induces the same subdivision).
normalizeHeights = method()
normalizeHeights(Matrix, List) := List => (M, w) -> (
    Mq := promote(M, QQ);
    Rq := transpose mingens image transpose Mq;  -- a basis of the row space
    wq := transpose matrix {apply(w, a -> a * 1_QQ)};
    pw := flatten entries (wq - transpose Rq * solve(Rq * transpose Rq, Rq * wq));
    if all(pw, a -> a == 0) then return toList(#w : 0);
    d := lcm apply(pw, denominator);
    v := apply(pw, x -> lift(d * x, ZZ));
    g := abs gcd v;  -- abs: gcd {-3} is -3 in Macaulay2
    apply(v, x -> x // g)
    )

isRegularTriangulation = method(Options => {Strategy => Engine})
isRegularTriangulation Triangulation := Boolean => opts -> T -> (
    if opts.Strategy === Topcom then topcomIsRegularTriangulation T
    else if opts.Strategy === Engine then (
        r := engineRegularity T;
        if r#0 === null then topcomIsRegularTriangulation T else r#0)
    else error "isRegularTriangulation: expected Strategy => Topcom or Engine"
    )
isRegularTriangulation(Matrix, List) := Boolean => opts -> (A, tri) ->
    isRegularTriangulation(triangulation(A, tri), opts)

-- regularTriangulationWeights: heights w (one per column) whose lower hull
-- gives T, or null if T is not regular.  Topcom returns rationals; Engine
-- returns integers (see normalizeHeights).
regularTriangulationWeights = method(Options => options isRegularTriangulation)
regularTriangulationWeights Triangulation := List => opts -> T -> (
    if opts.Strategy === Topcom then topcomRegularTriangulationWeights T
    else if opts.Strategy === Engine then (
        r := engineRegularity T;
        if r#0 === null then topcomRegularTriangulationWeights T
        else if not r#0 then null
        else normalizeHeights(matrix T, r#1))
    else error "regularTriangulationWeights: expected Strategy => Topcom or Engine"
    )
regularTriangulationWeights(Matrix, List) := List => opts -> (A, tri) ->
    regularTriangulationWeights(triangulation(A, tri), opts)

-- Triangulation-level dispatches on the topcom (Matrix, List) methods,
-- so users can compare engine-LP and topcom paths.
topcomIsRegularTriangulation Triangulation := opts -> T -> (
    topcomIsRegularTriangulation(matrix T, max T, Homogenize => false)
    )
topcomRegularTriangulationWeights Triangulation := opts -> T -> (
    topcomRegularTriangulationWeights(matrix T, max T, Homogenize => false)
    )

-- makeFine T0: add each unused column, in column order, by a stellar
-- subdivision (pullVector; done by pullColumns).  These are exactly the support-increasing
-- bistellar flips; they keep the triangulation regular.
makeFine = method()
makeFine Triangulation := Triangulation => T0 -> (
    M := matrix T0;
    if not mustHaveTriangulation(M, true) then
        error "makeFine: no fine triangulation exists (a column is zero, or two columns are positive multiples)";
    tri := max T0;
    unused := toList(0 .. numColumns M - 1) - set flatten tri;
    newTriangulation(M, vectors T0, pullColumns(M, tri, unused))
    )

-- isFine, isStar only look at the indices; they do not check that T is a
-- triangulation (see isWellDefined).
isFine = method()
isFine Triangulation := Boolean => T -> numColumns matrix T == #unique flatten max T
isFine(Matrix, List) := Boolean => (A, tri) -> isFine triangulation(A, tri)

-- star with respect to the last column (see the doc; contract to be revisited)
isStar = method()
isStar Triangulation := Boolean => T -> (
    origin := numColumns matrix T - 1;
    all(max T, t -> member(origin, t))
    )
isStar(Matrix, List) := Boolean => (A, tri) -> isStar triangulation(A, tri)

-- facetIndices M: for each facet of the convex hull of the columns of M, the
-- list of column indices lying on it; and whether the origin is in the
-- interior of the convex hull.  Cached in M.cache (the triangulations of a
-- configuration share M).
facetIndices = method()
facetIndices Matrix := Sequence => M -> M.cache#"facetIndices" ??= (
    aM := augment M;  -- the columns as points (x, 1)
    (ineqs, eqns) := fourierMotzkin aM;
    H := transpose(-ineqs);  -- each row h has h * aM >= 0, with 0 exactly on a facet
    originInside := numColumns eqns == 0 and all(flatten entries H_{numRows M}, x -> x > 0);
    facets := for h in entries H list positions(flatten entries(matrix{h} * aM), x -> x == 0);
    (facets, originInside)
    )

-- refinesFaceFan T: every cone of T lies in a facet of the convex hull of the
-- vectors, i.e. T is the fan of a star triangulation of the vectors and 0.
refinesFaceFan = method()
refinesFaceFan Triangulation := Boolean => T -> (
    M := matrix T;
    (facets, originInside) := facetIndices M;
    if not originInside then
        error "refinesFaceFan: expected the origin in the interior of the convex hull of the vectors";
    fs := M.cache#"facetSets" ??= facets/set;
    all(max T, t -> any(fs, f -> isSubset(t, f)))
    )

-- triangulations A: all triangulations of the point set (Homogenize => true) or
-- vector configuration (Homogenize => false) given by the columns of A, with the
-- requested properties.  The options say which triangulations; the method is
-- chosen so that the answer is complete:
--   RegularOnly => false: topcom enumerates all triangulations.
--   RegularOnly => true, point set: topcom's regular flip search.  It finds all:
--     the regular triangulations are connected by regular flips, and the
--     heights giving fine triangulations form a convex set, so the fine regular
--     ones are connected by fine regular flips.
--   RegularOnly => true, vector configuration: topcom enumerates all, then we
--     keep the regular ones (topcom's search is unreliable on non-acyclic input).
-- ConnectedToRegular => true / false overrides this (search / enumerate all).
-- Limit => n: instead, a flip walk from oneTriangulation A, through the
-- triangulations with the requested properties, stopping after n of them.
-- If n is not reached, the walk found all of them if RegularOnly (the regular
-- ones are connected by regular flips, the fine regular ones by fine regular
-- flips), and otherwise all those connected to the start by such flips.
-- mustHaveTriangulation(M, fine): the columns of M span, so they have a
-- triangulation; if fine is true, true iff they must have a fine one (then also
-- a fine regular one): no column is zero, and no two columns are positive
-- multiples of each other (pull each unused vector into a regular triangulation).
mustHaveTriangulation = (M, fine) -> (
    if not fine then return true;
    cols := entries transpose M;
    if any(cols, c -> all(c, x -> x == 0)) then return false;
    -- the primitive integer vector on the ray of each column
    prim := for c in cols list (
        d := lcm apply(c, x -> denominator(x * 1_QQ));
        v := apply(c, x -> lift(d * x * 1_QQ, ZZ));
        g := abs gcd v;  -- abs: gcd {-3} is -3 in Macaulay2
        apply(v, x -> x // g));
    #unique prim == #prim
    )

triangulations = method(Options => {
        Homogenize => true,
        Fine => true,
        RegularOnly => true,
        ConnectedToRegular => null,  -- null: chosen as above
        Limit => infinity
        })
triangulations Matrix := List => opts -> A -> (
    M := if opts.Homogenize then augment A else A;
    if rank M < numRows M then return {};  -- the columns do not span: no triangulations
    -- no fine triangulation (a zero column, or a repeated point / two columns on
    -- one ray); topcom's regular search would return non-fine ones here
    if opts.Fine and not mustHaveTriangulation(M, true) then return {};
    if opts.Limit =!= infinity then (
        T0 := oneTriangulation(A, Homogenize => opts.Homogenize, Fine => opts.Fine);
        if T0 === null or opts.Limit < 1 then return {};
        keep := if opts.RegularOnly then walkRegularity T0 else T -> true;
        return flipWalk(T0, opts.Fine, keep, opts.Limit));
    search := opts.ConnectedToRegular ?? (opts.RegularOnly and opts.Homogenize);
    topcomTestsRegularity := opts.RegularOnly and search;
    callTopcom := () -> topcomAllTriangulations(A,
        Homogenize => opts.Homogenize,
        Fine => opts.Fine,
        ConnectedToRegular => search,
        RegularOnly => topcomTestsRegularity);
    tris := callTopcom();
    -- If topcom returns nothing although a triangulation with these properties
    -- must exist, topcom failed (this happened once in a while).  Retry, always
    -- warning, so that we learn whether this still happens.  (Regularity does
    -- not matter here: if a (fine) triangulation exists, a (fine) regular one does.)
    if #tris == 0 and mustHaveTriangulation(M, opts.Fine) then (
        maxAttempts := 3;
        attempt := 1;
        while #tris == 0 and attempt < maxAttempts do (
            attempt = attempt + 1;
            printerr("warning: triangulations: topcom returned no triangulations; trying again (attempt "
                | attempt | " of " | maxAttempts | ")");
            tris = callTopcom();
            );
        if #tris == 0 then
            error("triangulations: topcom returned no triangulations in " | maxAttempts | " attempts");
        );
    vecs := transpose entries M;
    Ts := for t in tris list newTriangulation(M, vecs, t);
    if opts.RegularOnly and not topcomTestsRegularity then Ts_(positions(regularities Ts, identity))
    else Ts
    )

-- rayRepresentatives M: one column index for each ray spanned by a nonzero
-- column of M (the first such column); zero columns are omitted.
rayRepresentatives = M -> (
    seen := new MutableHashTable;
    for j from 0 to numColumns M - 1 list (
        c := flatten entries M_{j};
        if all(c, x -> x == 0) then continue;
        d := lcm apply(c, x -> denominator(x * 1_QQ));
        v := apply(c, x -> lift(d * x * 1_QQ, ZZ));
        g := abs gcd v;  -- abs: gcd {-3} is -3 in Macaulay2
        p := apply(v, x -> x // g);
        if seen#?p then continue;
        seen#p = true;
        j)
    )

-- pullVector(M, tri, v): the stellar subdivision of the triangulation tri of
-- the columns of M at the unused column v: each simplex s whose cone contains
-- v, with v = sum lambda_i M_i (i in s, lambda >= 0), is replaced by the
-- simplices (s - {i}) + {v} for each i with lambda_i > 0.  The result is a
-- triangulation using v, and it is regular if tri is (lift v slightly below).
pullVector = (M, tri, v) -> (
    MQ := promote(M, QQ);
    flatten for s in tri list (
        lam := flatten entries solve(MQ_s, MQ_{v});
        if any(lam, x -> x < 0) then {s}
        else for k from 0 to #s - 1 list (
            if lam#k == 0 then continue;
            sort append(delete(s#k, s), v))
        )
    )

-- pullColumns(M, tri, vs): pull the unused columns vs into the triangulation
-- tri, one after the other (the same as pullVector for each v in vs, in order),
-- returning the list of simplices (not sorted).  Fast for many columns: for
-- each column u still to be pulled, containing#u#s is the coefficient list
-- lambda of M_u in the basis M_s, for each current simplex s whose cone
-- contains u; and inside#s is the set of columns still to be pulled that lie
-- in the cone over s.  Pulling v replaces only the simplices containing v,
-- by new simplices covering exactly the same region; so a column u can lie in
-- a new simplex only if it lay in a replaced one, and only those columns are
-- tested again, against the new simplices only (one solve per new simplex).
pullColumns = (M, tri, vs) -> (
    MQ := promote(M, QQ);
    current := new MutableHashTable from apply(tri, s -> s => true);
    containing := new MutableHashTable from apply(vs, u -> u => new MutableHashTable);
    inside := new MutableHashTable;
    -- record(s, U): note each u in U that lies in the cone over s
    record := (s, U) -> (
        L := entries transpose solve(MQ_s, MQ_U);  -- L#k: coefficients of M_(U#k)
        for k from 0 to #U - 1 do if all(L#k, x -> x >= 0) then (
            containing#(U#k)#s = L#k;
            (inside#s ??= new MutableHashTable)#(U#k) = true));
    if #vs > 0 then scan(tri, s -> record(s, vs));
    for v in vs do (
        C := pairs containing#v;  -- the pairs (s, lambda)
        if #C == 0 then error("pullColumns: column " | toString v | " lies in no simplex");
        remove(containing, v);
        gone := C/first;
        new' := flatten for sl in C list (
            (s, lam) := sl;
            for k from 0 to #s - 1 list (
                if lam#k == 0 then continue;
                sort append(delete(s#k, s), v)));
        scan(gone, s -> remove(current, s));
        scan(new', t -> current#t = true);
        -- the columns still to be pulled that lay in a removed simplex
        affected := keys set flatten for s in gone list (
            if not inside#?s then continue;
            U := select(keys inside#s, u -> containing#?u);
            remove(inside, s);
            U);
        scan(affected, u -> scan(gone, s -> remove(containing#u, s)));
        if #affected > 0 then scan(new', t -> record(t, affected));
        );
    keys current
    )

-- oneTriangulation A: one regular triangulation of the point set
-- (Homogenize => true) or vector configuration (Homogenize => false) given by
-- the columns of A; fine if Fine => true; null if there is none.
--   1. A regular triangulation of one column per ray (R = rayRepresentatives),
--      computed by the engine (regularCells) from heights:
--      pointed (always, for a point set): u . v > 0 for all columns v, for some
--        u; the heights |v|^2 / (u . v) are |p|^2 on the points p = v / (u . v)
--        of the hyperplane u . x = 1, a strictly convex function there, so
--        every column of R is used;
--      totally cyclic (0 in the interior of the convex hull): the star fan
--        given by the heights |v|^2 (as regularStarFan(A, delaunayWeights A));
--        it uses every column on the boundary of the convex hull.  This case
--        is recognized by that fan being complete;
--      otherwise: the first regular one from triangulations (slow; TODO).
--   2. If Fine => true: pull each unused column (this keeps regularity).
-- The result is always regular.
oneTriangulation = method(Options => {
        Homogenize => true,
        Fine => true
        })
oneTriangulation Matrix := Triangulation => opts -> A -> (
    M := if opts.Homogenize then augment A else A;
    if rank M < numRows M then return null;  -- the columns do not span
    if opts.Fine and not mustHaveTriangulation(M, true) then return null;
    R := rayRepresentatives M;
    MR := M_R;
    -- tri0: a regular triangulation of the columns of MR, as indices into R
    tri0 := oneRegularTriangulationCells(MR, opts.Homogenize);
    T := triangulation(A, apply(tri0, s -> sort R_s), Homogenize => opts.Homogenize);
    if opts.Fine then makeFine T else T
    )

-- oneRegularTriangulationCells(M, isPointSet): the cells of a regular
-- triangulation of the vector configuration M (columns spanning, nonzero, on
-- distinct rays), as in step 1 of oneTriangulation.  isPointSet: the last row
-- of M is all 1's (then u = the last coordinate, without an LP).
oneRegularTriangulationCells = method()
oneRegularTriangulationCells(Matrix, Boolean) := List => (M, isPointSet) -> (
    n := numColumns M;
    u := if isPointSet then append(toList(numRows M - 1 : 0), 1) else (
        p := coneInteriorLatticePoint(-(transpose M));
        if p#0 === true then p#1 else null);
    if u =!= null then (
        -- pointed
        cols := entries transpose M;
        h := apply(cols, v -> (sum(v, x -> x^2)) / (sum(u, v, (a, b) -> a * b)));
        return regularCells(M, matrix {h}, 0));
    -- totally cyclic, if the star fan of the heights (1; |v|^2) is complete
    levels := matrix(ring M, {toList(n : 1), first entries delaunayWeights M});
    cells := regularCells(M, levels, 0);
    if cells =!= null and isCompleteFan cells then return cells;
    max first triangulations(M, Homogenize => false, Fine => false, RegularOnly => true)
    )

-- simplicialFans A, oneSimplicialFan A: the (fine, regular, by default)
-- triangulations of the vector configuration A, i.e. simplicial fans.
simplicialFans = method(Options => {
        Fine => true,
        RegularOnly => true,
        ConnectedToRegular => null,
        Limit => infinity
        })
simplicialFans Matrix := List => opts -> A ->
    triangulations(A, Homogenize => false, Fine => opts.Fine, RegularOnly => opts.RegularOnly,
        ConnectedToRegular => opts.ConnectedToRegular, Limit => opts.Limit)

oneSimplicialFan = method(Options => {Fine => true})
oneSimplicialFan Matrix := Triangulation => opts -> A ->
    oneTriangulation(A, Homogenize => false, Fine => opts.Fine)

-- starSetup A: for star triangulations of the columns of A and the origin.
-- Checks that the origin is in the interior of the convex hull and is not a
-- column; returns the facets (lists of column indices) of the convex hull.
starSetup = (A, fn) -> (
    if any(entries transpose A, c -> all(c, x -> x == 0)) then
        error(fn | ": expected the columns to be nonzero (the origin is added)");
    (facets, originInside) := facetIndices A;
    if not originInside then
        error(fn | ": expected the origin in the interior of the convex hull of the columns");
    facets
    )

-- starFans A: the (fine, regular, by default) star fans on A: the fans of
-- the star triangulations of the point set A + origin (the origin is
-- dropped), i.e. the simplicial fans on A refining the face fan.
-- A column in the interior of the convex hull is in no star fan.
-- RegularOnly, or a finite Limit: a flip walk among the star fans (those
-- refining the face fan) from oneStarFan A, at most Limit of them.
-- If RegularOnly, it finds all of them: in the secondary fan, the (fine)
-- regular star ones are the chambers near the all-ones height, a connected
-- (convex) region.  This is much faster than topcom when the star
-- triangulations are a small part of all of them (at h11 = 6: 1 s instead of
-- 20 s, for 206 of the 17129 fine regular triangulations).
-- Otherwise: all triangulations of the point set (topcom), keeping those in
-- which every simplex contains the origin.
starFans = method(Options => {Fine => true, RegularOnly => true, Limit => infinity})
starFans Matrix := List => opts -> A -> (
    facets := starSetup(A, "starFans");
    n := numColumns A;
    if opts.Fine and #unique flatten facets < n then return {};  -- an interior column
    if opts.RegularOnly or opts.Limit =!= infinity then (
        T0 := oneStarFan(A, Fine => opts.Fine);
        if T0 === null or opts.Limit < 1 then return {};
        fs := facets/set;
        isStarFan := T -> all(max T, t -> any(fs, f -> isSubset(t, f)));
        isReg := if opts.RegularOnly then walkRegularity T0 else T -> true;
        keep := T -> isStarFan T and isReg T;
        return flipWalk(T0, opts.Fine, keep, opts.Limit));
    A0 := A | matrix(ring A, toList(numRows A : {0}));  -- the origin is column n
    vecs := transpose entries A;
    for T in triangulations(A0, Fine => opts.Fine, RegularOnly => opts.RegularOnly) list (
        if not all(max T, s -> member(n, s)) then continue;
        newTriangulation(A, vecs, apply(max T, s -> delete(n, s))))
    )

-- boundaryFan(A, tri, facets): the cones over the boundary simplices of the
-- triangulation tri of the columns of A as points (simplices of size d+1),
-- where facets are the facets of the convex hull (lists of column indices).
boundaryFan = (A, tri, facets) -> (
    fs := facets/set;
    sort unique flatten for s in tri list for f in fs list (
        b := sort toList(f * set s);
        if #b == numRows A then b else continue)
    )

-- oneStarFan A: one regular star fan on A (fine by default): the star fan
-- given by the heights |v|^2 (delaunayWeights), see regularStarFan.  On each
-- facet of the convex hull these heights are a strictly convex function, so
-- every column on the boundary of the convex hull is used.  A column inside
-- the convex hull is in no star fan: then, with Fine => true, the answer is
-- null.
oneStarFan = method(Options => {Fine => true})
oneStarFan Matrix := Triangulation => opts -> A -> (
    F := starFanFromHeights(A, delaunayWeights A, "oneStarFan");
    if opts.Fine and not isFine F then null else F
    )

-- delaunayWeights A: the 1 x n matrix of the squared lengths |v|^2 of the
-- columns v of A (from the entries: 60 times faster than a matrix product per
-- column, for 400 columns).
delaunayWeights = method()
delaunayWeights Matrix := Matrix => A ->
    matrix(ring A, {apply(entries transpose A, c -> sum(c, x -> x^2))})

-- delaunaySubdivision A: the Delaunay subdivision of the points A: the regular
-- subdivision given by the heights |v|^2 (see regularSubdivisionCells).
delaunaySubdivision = method()
delaunaySubdivision Matrix := List => A ->
    regularSubdivisionCells(augment A, delaunayWeights A)

-- regularSubdivisionCells(M, w): the maximal cells (sorted lists of column
-- indices, in sorted order) of the regular subdivision of the vector
-- configuration M (columns) given by the heights w (a 1 x n matrix); null if
-- the columns do not span, or the heights are not valid.  A cell is the set
-- of all columns j whose lifted vector (M_j, w_j) lies on a lower face (not
-- only its vertices).  Computed from the regular triangulation for w, which
-- refines the subdivision: the cell containing the simplex S is the set of j
-- with w_j = c M_j, where c is the linear function with c M_S = w_S.
regularSubdivisionCells = method()
regularSubdivisionCells(Matrix, Matrix) := List => (M, w) -> (
    simplices := regularCells(M, w, 0);
    if simplices === null then return null;
    MQ := promote(M, QQ);
    wQ := promote(w, QQ);
    sort unique for S in simplices list (
        c := wQ_S * inverse MQ_S;
        positions(flatten entries(wQ - c * MQ), x -> x == 0)))

------------------------------------------------------------------------
-- Regular triangulations from heights, computed by the engine --------
------------------------------------------------------------------------
-- regularTriangulation (from the Polyhedra package; we add methods for
-- (Matrix, List), (Matrix, Matrix), Matrix), regularSimplicialFan,
-- regularStarFan, regularStarTriangulation.  The engine function
-- rawRegularTriangulation (e/interface/polyhedra.h) computes the cells exactly;
-- see its documentation, and regular-triangulation.tex, for the tie-break.

-- rawRegularTriangulation is only in newer versions of Macaulay2; without it,
-- these functions give an error (and their tests are skipped).
rawRegularTriangulation := if Core#"private dictionary"#?"rawRegularTriangulation"
    then value Core#"private dictionary"#"rawRegularTriangulation" else null

-- heightLevels(h, n, fn): the heights h as a matrix with one row per height
-- level: h is a list of n numbers (one level), or a matrix with n columns
-- (one level per row, compared in order).
heightLevels = method()
heightLevels(List, ZZ, String) := Matrix => (h, n, fn) -> (
    if #h != n then error(fn | ": expected ", n, " heights, one for each column");
    if not all(h, x -> instance(x, ZZ) or instance(x, QQ)) then
        error(fn | ": expected the heights to be integers or rational numbers");
    matrix {h})
heightLevels(Matrix, ZZ, String) := Matrix => (H, n, fn) -> (
    if numColumns H != n then
        error(fn | ": expected a matrix of heights with ", n, " columns, one for each column");
    if ring H =!= ZZ and ring H =!= QQ then
        error(fn | ": expected the heights over ZZ or QQ");
    H)

-- integralConfiguration(M, H): (M', H') over ZZ with the same regular
-- triangulation as the vector configuration M (columns) with height levels H
-- (rows): column j of M and of H is multiplied by the positive integer that
-- clears the denominators of column j of M, then each row of H by the positive
-- integer that clears its denominators.  (Multiplying a vector and its
-- heights, or a height level, by a positive number does not change the
-- triangulation.)
integralConfiguration = method()
integralConfiguration(Matrix, Matrix) := Sequence => (M, H) -> (
    if ring M === QQ then (
        d := apply(entries transpose M, c -> lcm apply(c, denominator));
        D := diagonalMatrix(QQ, d);
        M = lift(M * D, ZZ);
        H = (promote(H, QQ)) * D);
    if ring H === QQ then
        H = matrix apply(entries H, row -> (
                e := lcm apply(row, denominator);
                apply(row, x -> lift(e * x, ZZ))));
    (M, H))

-- regularCells(M, H, strategy): the maximal cells (sorted lists of column
-- indices, in sorted order) of the regular triangulation of the vector
-- configuration M (columns, over ZZ or QQ) given by the height levels H (rows,
-- over ZZ or QQ, compared in order; remaining ties: a smaller column index is
-- lifted higher).  strategy: 0 for the incremental algorithm, 1 for the subset
-- algorithm (slow; used in tests).  Returns null if the columns do not span,
-- or the heights are not valid (possible only if pos M contains a line).
-- Errors from the engine (e.g. two equal columns) are passed on.
regularCells = method()
regularCells(Matrix, Matrix, ZZ) := List => (M, H, strategy) -> (
    if rawRegularTriangulation === null then
        error "this version of Macaulay2 does not have rawRegularTriangulation, needed for regular triangulations from heights";
    if rank M < numRows M then return null;
    (M1, H1) := integralConfiguration(M, H);
    cells := entries transpose map(ZZ, rawRegularTriangulation(raw M1, raw H1, strategy));
    if #cells == 0 then null else cells)

-- configurationRing(A, fn): checks that A is over ZZ or QQ.
configurationRing = method()
configurationRing(Matrix, String) := Ring => (A, fn) -> (
    if ring A =!= ZZ and ring A =!= QQ then error(fn | ": expected a matrix over ZZ or QQ");
    ring A)

-- regularTriangulation(A, h): the regular triangulation of the point set A
-- (columns) given by the heights h; null if the points do not affinely span.
regularTriangulation(Matrix, Matrix) := Triangulation => (A, H) -> (
    fn := "regularTriangulation";
    configurationRing(A, fn);
    -- augment A and its columns are made once for all the calls on A, so that
    -- the triangulations share them (and their cells, see shareCells)
    (M, vecs) := A.cache#"augmented" ??= (M1 := augment A; (M1, columnLists M1));
    cells := regularCells(M, heightLevels(H, numColumns A, fn), 0);
    if cells === null then null else newTriangulationSorted(M, vecs, cells))
regularTriangulation(Matrix, List) := Triangulation => (A, h) ->
    regularTriangulation(A, heightLevels(h, numColumns A, "regularTriangulation"))
regularTriangulation Matrix := Triangulation => A ->
    regularTriangulation(A, map(ZZ^0, ZZ^(numColumns A), 0))

-- regularSimplicialFan(A, h): the regular triangulation of the vector
-- configuration A given by the heights h; null if the columns do not span, or
-- the heights are not valid.
regularSimplicialFan = method()
regularSimplicialFan(Matrix, Matrix) := Triangulation => (A, H) -> (
    fn := "regularSimplicialFan";
    configurationRing(A, fn);
    cells := regularCells(A, heightLevels(H, numColumns A, fn), 0);
    if cells === null then null else newTriangulationSorted(A, columnLists A, cells))
regularSimplicialFan(Matrix, List) := Triangulation => (A, h) ->
    regularSimplicialFan(A, heightLevels(h, numColumns A, "regularSimplicialFan"))
regularSimplicialFan Matrix := Triangulation => A ->
    regularSimplicialFan(A, map(ZZ^0, ZZ^(numColumns A), 0))

-- isCompleteFan cells: every face (a cell minus one index) is in exactly two
-- of the cells (lists of column indices).  For a regular fan, whose support is
-- a convex cone, this means the fan covers the whole space.
isCompleteFan = method()
isCompleteFan List := Boolean => cells -> (
    counts := new MutableHashTable;
    for c in cells do for i from 0 to #c - 1 do (
        f := drop(c, {i, i});
        counts#f = if counts#?f then counts#f + 1 else 1);
    all(values counts, k -> k == 2))

-- regularStarFan(A, h): the fan of the regular star triangulation of the
-- point set A + origin given by the heights h on A (the origin lifted far
-- below).  Computed as the regular fan of the vectors A with the height levels
-- (1, ..., 1) and then h: the first level gives the face fan of the convex hull
-- of A (the cones over its facets; columns inside the convex hull are lifted
-- above it, and are in no cell), and h refines it.  The origin must be in the
-- interior of the convex hull: checked by the fan being complete (cheaper than
-- computing the facets).
regularStarFan = method()
regularStarFan(Matrix, Matrix) := Triangulation => (A, H) ->
    starFanFromHeights(A, H, "regularStarFan")
regularStarFan(Matrix, List) := Triangulation => (A, h) ->
    regularStarFan(A, heightLevels(h, numColumns A, "regularStarFan"))
regularStarFan Matrix := Triangulation => A ->
    regularStarFan(A, map(ZZ^0, ZZ^(numColumns A), 0))

-- starFanFromHeights(A, H, fn): regularStarFan(A, H), with fn (the name of the
-- calling function) in the error messages.
starFanFromHeights = method()
-- The checks on A (no zero column; the origin in the interior, i.e. the fan
-- is complete) do not depend on the heights: once they pass, A.cache records
-- it, together with the list of columns shared by all the fans on A.  Callers
-- making many star fans on the same matrix (StringTorics: one per class) then
-- skip them.  (For 19 columns, 61 cones, the checks took 0.6 ms of 0.9 ms.)
starFanFromHeights(Matrix, Matrix, String) := Triangulation => (A, H, fn) -> (
    configurationRing(A, fn);
    checked := A.cache#?"starFanColumns";
    if not checked and any(entries transpose A, c -> all(c, x -> x == 0)) then
        error(fn | ": expected the columns to be nonzero (the origin is added)");
    n := numColumns A;
    Hl := heightLevels(H, n, fn);
    -- the levels (1, ..., 1), then those of H (built from lists: || is slow)
    levels := matrix(ring Hl, prepend(toList(n : 1), entries Hl));
    cells := regularCells(A, levels, 0);
    if cells === null or (not checked and not isCompleteFan cells) then
        error(fn | ": expected the origin in the interior of the convex hull of the columns");
    vecs := A.cache#"starFanColumns" ??= columnLists A;
    newTriangulationSorted(A, vecs, cells))

-- regularStarTriangulation(A, h): the regular star triangulation of the point
-- set A + origin (the origin is the last column) given by the heights h on A,
-- i.e. starFanToTriangulation regularStarFan(A, h) (without its checks, which
-- regularStarFan has done).
regularStarTriangulation = method()
regularStarTriangulation(Matrix, Matrix) := Triangulation => (A, H) ->
    starFanToTriangulationUnchecked regularStarFan(A, H)
regularStarTriangulation(Matrix, List) := Triangulation => (A, h) ->
    starFanToTriangulationUnchecked regularStarFan(A, h)
regularStarTriangulation Matrix := Triangulation => A ->
    starFanToTriangulationUnchecked regularStarFan A

-- starFanToTriangulationUnchecked F: starFanToTriangulation F, for a star fan
-- F on A (not checked): the simplices are the cones of F with the origin
-- (column n of augment(A | 0)) appended.
starFanToTriangulationUnchecked = method()
starFanToTriangulationUnchecked Triangulation := Triangulation => F -> F.cache#"starTriangulation" ??= (
    A := matrix F;
    (M0, vecs0) := starPointMatrix(A, vectors F);
    n := numColumns A;
    T := newTriangulationSorted(M0, vecs0, apply(max F, c -> append(c, n)));
    T.cache#"starFan" = F;
    T
    )

--------------------------------------
-- Flips and triangulations ----------
--------------------------------------
-- This code is not an interface to topcom.
--   This is my own code, which used to be 
--   part of `StringTorics`, but seems more 
--   appropriate in a `Triangulations` package.
-- It is much slower than topcom, but allows to collect a certain number of triangulations.
-- TODO: make an interface that yields the next triangulation when called? (matching python usage).
--------------------------------------
sortTriangulation = method()
-- T is a list of lists of integer indices
sortTriangulation List := (T) -> sort for t in T list sort t

-- wallsOf tri: the unions of two simplices of tri sharing a facet (sorted
-- lists of d+1 indices, sorted).  Linear in #tri: each facet (a simplex minus
-- one vertex) is recorded with its opposite vertex; a facet of two simplices
-- gives a wall.  The simplices of tri must be sorted (as in max T).
-- wallsAndApexes tri: the same walls c, each paired with an apex a, i.e. a
-- vertex with c - {a} a simplex of tri (a wall can occur with several apexes).
wallsAndApexes = tri -> (
    apex := new MutableHashTable;
    for s in tri do for i from 0 to #s - 1 do (
        f := drop(s, {i, i});
        apex#f = if apex#?f then append(apex#f, s#i) else {s#i});
    sort unique for f in keys apex list (
        a := apex#f;
        if #a == 2 then (sort(f | a), first a) else continue)
    )
wallsOf = tri -> unique((wallsAndApexes tri)/first)

-- circuitOf(M, c): the kernel vector of the columns c of M (c: d+1 indices
-- spanning a space of dimension d), as a list.  Cached in M.cache: the
-- triangulations of a configuration share M, so a search computes each
-- circuit once.
circuitOf = (M, c) -> (
    circuits := M.cache#"circuits" ??= new MutableHashTable;
    circuits#c ??= (
        Z := syz M_c;
        assert(numcols Z == 1);
        flatten entries Z)
    )

-- wallCandidate(M, c): the flip candidate {pos, neg} of the wall c (d+1
-- columns of M spanning a space of dimension d): the columns of c where its
-- circuit is positive, and where it is negative, ordered by rsort (so it does
-- not depend on the sign of the circuit).
wallCandidate = method()
wallCandidate(Matrix, List) := List => (M, c) -> (
    z := circuitOf(M, c);
    rsort {c_(positions(z, zi -> zi > 0)), c_(positions(z, zi -> zi < 0))}
    )

-- flipData T: a MutableHashTable, cached in T, from which the flip candidates
-- of T are read (see incremental-flips-design.md).  Keys:
--   "facets"      facet f (a simplex of max T minus one vertex) => the list of
--                 its apexes, the vertices a with f | {a} a simplex (1 or 2);
--                 a facet with 2 apexes gives the wall sort(f | apexes)
--   "candidates"  flip candidate (see wallCandidate) => the number of walls
--                 giving it, among the walls from "facets" and the insertion
--                 walls sigma | {v} (sigma a simplex, v an unused column)
--   "unused"      the list of the columns not used by T
-- If T was made by a flip of a triangulation that had its flip data (see
-- flipTriangulation), it is built from that data and the change, the first time
-- it is needed (flipDataFrom); otherwise from scratch (newFlipData).
flipData = method()
flipData Triangulation := MutableHashTable => T ->
    T.cache.flipData ??= flipDataFrom(T, T.cache#"flipChange" ?? null)

-- flipDataFrom(T, change): the flip data of T, from scratch (change: null), or
-- from change = (D, outgoing, incoming), stored by flipTriangulation (see
-- updatedFlipData).
flipDataFrom = method()
flipDataFrom(Triangulation, Nothing) := MutableHashTable => (T, nothing) ->
    newFlipData(matrix T, max T)
flipDataFrom(Triangulation, Sequence) := MutableHashTable => (T, change) -> (
    remove(T.cache, "flipChange");  -- so that T does not keep the parent's data alive
    updatedFlipData(matrix T, change)
    )

newFlipData = method()
newFlipData(Matrix, List) := MutableHashTable => (M, tri) -> (
    facets := new MutableHashTable;
    for s in tri do for i from 0 to #s - 1 do (
        f := drop(s, {i, i});
        facets#f = if facets#?f then append(facets#f, s#i) else {s#i});
    candidates := new MutableHashTable;
    addWall := c -> (
        k := wallCandidate(M, c);
        candidates#k = (candidates#k ?? 0) + 1);
    for f in keys facets do (
        a := facets#f;
        if #a == 2 then addWall sort(f | a));
    -- insertion walls: in non-acyclic configurations the flips that insert an
    -- unused column v can be the only non-fine neighbors of tri
    used := set flatten tri;
    unused := select(numcols M, v -> not used#?v);
    for sigma in tri do for v in unused do addWall sort append(sigma, v);
    new MutableHashTable from {"facets" => facets, "candidates" => candidates, "unused" => unused}
    )

-- updatedFlipData(M, (D, outgoing, incoming)): the flip data of the
-- triangulation obtained from a triangulation with flip data D (not changed) by
-- removing the simplices in the Set outgoing and adding those in the List
-- incoming (see flipParts).  The set of used columns must stay the same: this
-- holds for a flip along a circuit with both sides of size >= 2.
-- Why this is exact: "candidates" counts the facets with 2 apexes (and the
-- insertion walls).  A count goes down exactly when a facet goes from 2 apexes
-- to 1, and up exactly when it goes from 1 to 2.  The facets of simplices that
-- stay keep their apexes, except those shared with a removed or added simplex,
-- which are visited here.  Removals are done first, so that no facet ever has
-- more than 2 apexes.
updatedFlipData = method()
updatedFlipData(Matrix, Sequence) := MutableHashTable => (M, change) -> (
    (D, outgoing, incoming) := change;
    facets := copy D#"facets";
    candidates := copy D#"candidates";
    addWall := c -> (
        k := wallCandidate(M, c);
        candidates#k = (candidates#k ?? 0) + 1);
    dropWall := c -> (
        k := wallCandidate(M, c);
        if candidates#k == 1 then remove(candidates, k) else candidates#k = candidates#k - 1);
    for s in keys outgoing do for i from 0 to #s - 1 do (
        f := drop(s, {i, i});
        a := facets#f;
        if #a == 2 then dropWall sort(f | a);  -- this wall goes away
        a = delete(s#i, a);
        if #a == 0 then remove(facets, f) else facets#f = a);
    for s in incoming do for i from 0 to #s - 1 do (
        f := drop(s, {i, i});
        a := append(facets#f ?? {}, s#i);
        facets#f = a;
        if #a == 2 then addWall sort(f | a));  -- a new wall
    -- insertion walls (only if the triangulation is not fine)
    for v in D#"unused" do (
        scan(keys outgoing, s -> dropWall sort append(s, v));
        scan(incoming, s -> addWall sort append(s, v)));
    new MutableHashTable from {"facets" => facets, "candidates" => candidates, "unused" => D#"unused"}
    )

flipCandidates = method()

-- For each codim-2 wall of `tri` (a pair of maximal simplices whose union has
-- size d+1), return the signed kernel partition of those d+1 points as a list
-- {neg, pos} of column-index lists.  These are the affine circuits supported
-- on walls of the triangulation, and are the candidate inputs to bistellarFlip.
-- Some candidates do not correspond to a legal flip in `tri` (the wrong half
-- of the circuit is the one present); for those, bistellarFlip returns null.
flipCandidates Triangulation := List => T -> sort keys (flipData T)#"candidates"
flipCandidates(Matrix, List) := (A, tri) -> flipCandidates triangulation(A, tri)

-- insertionWalls(M, tri): the pairs (c, v), one for each column v not used by
-- tri, where c = sigma | {v} (sorted) for a simplex sigma of tri whose cone
-- contains v.  Each unused column v must be lifted strictly above the lower
-- hull, i.e. above sigma: one extra facet inequality per unused column (the
-- circuit of c, oriented positive on v); the walls between simplices only
-- constrain used columns.  Empty for a fine triangulation.  v is in the cone
-- over sigma iff the circuit z on c has z_i * z_v <= 0 for all i (then
-- v = sum_i (-z_i/z_v) M_i).
insertionWalls = method()
insertionWalls(Matrix, List) := List => (M, tri) -> (
    used := set flatten tri;
    for v from 0 to numcols M - 1 list (
        if used#?v then continue;
        c := for sigma in tri do (
            c' := sort append(sigma, v);
            z := circuitOf(M, c');
            p := position(c', i -> i == v);
            if all(#c', k -> z#k * z#p <= 0 or k == p) then break c');
        if c === null then
            error("wallCircuits: unused column " | toString v |
                " lies in no simplex of the triangulation (not a valid triangulation)");
        (c, v)
        )
    )

-- For each distinct codim-2 circuit of `tri`, return a triple {inTri, notInTri, z}:
--   inTri    : circuit-support indices i with z_i > 0.
--   notInTri : circuit-support indices i with z_i < 0.
--   z        : the circuit, as an integer vector of length n = numcols A
--              (zero outside the circuit support).  It gives
--              the secondary-cone facet inequality
--                sum_{i in inTri | notInTri} z_i * w_i  >=  0
--              for every w that induces `tri`.
--
-- For a "balanced" circuit (z has both signs), inTri is exactly the half
-- of the support whose corresponding simplices c\{v} appear in `tri`.  For a
-- "totally cyclic" circuit (z one-sided -- which can occur e.g. when 0
-- lies in the interior of cone(c), as in many complete simplicial fans),
-- z is all-positive after orientation, inTri = circuit support, and
-- notInTri = {}; only some of the simplices c\{v} for v in the support are
-- present in `tri`, but the inequality is still valid.
--
-- Note: a single circuit can appear as the linear-dependence relation in
-- multiple (d+1)-walls when the circuit support is strictly smaller than
-- d+1 (i.e., z has zeros).  Such walls produce identical inequalities of
-- length n; we deduplicate so each distinct circuit appears once.
computeWallCircuits = (M, tri) -> (
    n := numcols M;
    insertWalls := insertionWalls(M, tri);
    -- Each wall c comes with an apex a (c - {a} is a simplex of tri), and z_a
    -- is not 0 (c - {a} is independent).  The side of the circuit containing
    -- a is the side in tri: orient z so that z_a > 0.
    seen := new MutableHashTable;
    for ca in join(wallsAndApexes tri, insertWalls) list (
        (c, a) := ca;
        z := circuitOf(M, c);
        if z#(position(c, i -> i == a)) < 0 then z = - z;
        inTri := c_(positions(z, zi -> zi > 0));
        notInTri := c_(positions(z, zi -> zi < 0));
        key := {inTri, notInTri};
        if seen#?key then continue;
        seen#key = true;
        row := new MutableList from (n : 0);
        scan(#c, k -> row#(c#k) = z#k);
        {inTri, notInTri, toList row}
        )
    )

wallCircuits = method()
wallCircuits Triangulation := T -> T.cache.wallCircuits ??= computeWallCircuits(matrix T, max T)
wallCircuits(Matrix, List) := (A, tri) -> wallCircuits triangulation(A, tri)

-- wallTable T: the wall circuits of T (the same rows as wallCircuits T), as
-- a MutableHashTable with keys
--   {inTri, notInTri} => {count, row}  for each distinct oriented circuit:
--                        count = the number of facets (with two apexes) and
--                        insertion walls giving it, row = the
--                        circuit (a list of length numcols matrix T)
--   "insertion"       => a MutableHashTable  v => sigma: for each unused
--                        column v, the simplex sigma whose cone contains v
--                        (its insertion wall is sigma | {v}, see insertionWalls)
-- Cached in T (T.cache#"wallTable").  If T was made by a flip of a
-- triangulation whose wall table and flip data were known (see
-- flipTriangulation), it is updated from them (updatedWallTable): a flip
-- changes only the walls on the facets of the simplices it removes and adds.
-- For regularity tests along flip walks.  Not exported.
wallTable = method()
wallTable Triangulation := MutableHashTable => T -> (
    if T.cache#?"wallTable" then return T.cache#"wallTable";
    W := if T.cache#?"wallChange" then (
            change := T.cache#"wallChange";
            remove(T.cache, "wallChange");  -- do not keep the parent's data alive
            updatedWallTable(matrix T, change))
        else newWallTable(matrix T, max T);
    T.cache#"wallTable" = W)

-- wallTableKeys W: the keys {inTri, notInTri} of the circuits in W
wallTableKeys = W -> select(keys W, k -> k =!= "insertion")

-- wallTableAdd(W, M, c, a), wallTableDrop(W, M, c, a): count the wall c (a
-- list of columns of M) with apex a (c - {a} a simplex of the triangulation)
-- in, or out of, the wall table W.  The circuit of c is oriented positive on a, as
-- in computeWallCircuits.
wallKey = (M, c, a) -> (
    z := circuitOf(M, c);
    if z#(position(c, i -> i == a)) < 0 then z = - z;
    (z, {c_(positions(z, zi -> zi > 0)), c_(positions(z, zi -> zi < 0))}))
wallTableAdd = (W, M, c, a) -> (
    (z, key) := wallKey(M, c, a);
    if W#?key then W#key = {W#key#0 + 1, W#key#1}
    else (
        row := new MutableList from (numcols M : 0);
        scan(#c, k -> row#(c#k) = z#k);
        W#key = {1, toList row}))
wallTableDrop = (W, M, c, a) -> (
    (z, key) := wallKey(M, c, a);
    if W#key#0 == 1 then remove(W, key) else W#key = {W#key#0 - 1, W#key#1})

-- newWallTable(M, tri): the wall table (see wallTable) of the triangulation
-- tri of the columns of M, from scratch.
-- Each facet with two apexes counts once (several facets can give the same
-- wall c, e.g. three when a column is inside a triangle: so not
-- wallsAndApexes, which removes repeated pairs (c, apex)).
newWallTable = (M, tri) -> (
    W := new MutableHashTable;
    apexes := new MutableHashTable;
    for s in tri do for i from 0 to #s - 1 do (
        f := drop(s, {i, i});
        apexes#f = append(apexes#f ?? {}, s#i));
    for f in keys apexes do (
        a := apexes#f;
        if #a == 2 then wallTableAdd(W, M, sort(f | a), first a));
    ins := new MutableHashTable;
    for cv in insertionWalls(M, tri) do (
        (c, v) := cv;
        ins#v = delete(v, c);
        wallTableAdd(W, M, c, v));
    W#"insertion" = ins;
    W)

-- updatedWallTable(M, (W, D, outgoing, incoming)): the wall table of the
-- triangulation obtained from one with wall table W and flip data D (neither
-- is changed) by removing the simplices in the Set outgoing and adding those
-- in the List incoming, keeping the set of used columns (a flip along a
-- circuit with both sides of size >= 2).  The walls that change are those on
-- the facets of the removed and added simplices: a facet f with apexes
-- {a1, a2} (f | {ai} simplices) gives the wall sort(f | {a1, a2}), with apex
-- a1.  As in updatedFlipData, the facets of the removed simplices are
-- visited first.  An unused column v whose simplex is removed gets the added
-- simplex whose cone contains it.
updatedWallTable = method()
updatedWallTable(Matrix, Sequence) := MutableHashTable => (M, change) -> (
    (W0, D, outgoing, incoming) := change;
    W := copy W0;
    facets := new MutableHashTable;  -- the facets visited => their apexes now
    apexesOf := f -> if facets#?f then facets#f else D#"facets"#f ?? {};
    for s in keys outgoing do for i from 0 to #s - 1 do (
        f := drop(s, {i, i});
        a := apexesOf f;
        if #a == 2 then wallTableDrop(W, M, sort(f | a), first a);
        facets#f = delete(s#i, a));
    for s in incoming do for i from 0 to #s - 1 do (
        f := drop(s, {i, i});
        a := append(apexesOf f, s#i);
        facets#f = a;
        if #a == 2 then wallTableAdd(W, M, sort(f | a), first a));
    -- insertion walls
    ins := copy W0#"insertion";
    for v in keys ins do if outgoing#?(ins#v) then (
        wallTableDrop(W, M, sort append(ins#v, v), v);
        sigma := for t in incoming do (
            c := sort append(t, v);
            z := circuitOf(M, c);
            p := position(c, i -> i == v);
            if all(#c, k -> k == p or z#k * z#p <= 0) then break t);
        if sigma === null then
            error "internal error: updatedWallTable: an unused column is in no new simplex";
        ins#v = sigma;
        wallTableAdd(W, M, sort append(sigma, v), v));
    W#"insertion" = ins;
    W)

-- Regularity tests along a walk: regularityTracker M is a MutableHashTable
--   "matrix" => M, the configuration (the columns)
--   "lp"     => a ConeLPComputation on numcols M variables (heights)
--   "rows"   => a MutableHashTable  key => row id: the wall circuits loaded in
--               the LP (key {inTri, notInTri}, as in wallTable)
--   "keys"   => a MutableHashTable  row id => key (the inverse)
--   "tests"  => the number of trackedRegularity calls that solved the LP
-- trackedRegularity(R, T) tests whether the triangulation T of the columns of
-- M is regular: T is regular iff some height vector w has z . w > 0 for every
-- wall circuit z of T (wallTable T).  The LP is changed from the walls of the
-- triangulation tested before to those of T (rows deleted and added), and
-- solved warm started.  Consecutive triangulations along a flip walk share
-- most of their walls, so this is much faster than a fresh LP each time.
-- The heights are on all columns (not wallMatrixN's coordinates, which depend
-- on a simplex of T): the rows do not depend on T.  Returns
--   {true, w}  w (a List, one integer per column) induces T;
--   {false, y} y a HashTable  key => positive integer, with
--              sum y_key z_key = 0: T is not regular;
--   or, if the LP gives no certified answer (a numerical failure), with a
--   warning, the answer of topcom: {true, null} or {false, null}.
-- The answer is cached in T (T.cache#"trackedRegularity").  Not exported.
regularityTracker = method()
regularityTracker Matrix := MutableHashTable => M -> (
    new MutableHashTable from {
        "matrix" => M,
        "lp" => coneLP numcols M,
        "rows" => new MutableHashTable,
        "keys" => new MutableHashTable,
        "tests" => 0})

trackedRegularity = method()
trackedRegularity(MutableHashTable, Triangulation) := List => (R, T) -> (
    if T.cache#?"trackedRegularity" then return T.cache#"trackedRegularity";
    M := R#"matrix";
    if matrix T =!= M and matrix T != M then
        error "trackedRegularity: the triangulation is not of the tracker's configuration";
    C := R#"lp";
    rows := R#"rows";
    W := wallTable T;
    -- the walls of the triangulation loaded before, but not of T: delete
    dropped := select(keys rows, k -> not W#?k);
    if #dropped > 0 then (
        deleteRows(C, apply(dropped, k -> rows#k));
        scan(dropped, k -> (remove(R#"keys", rows#k); remove(rows, k))));
    -- the walls of T not loaded: add
    added := select(wallTableKeys W, k -> not rows#?k);
    if #added > 0 then (
        ids := addRows(C, matrix apply(added, k -> W#k#1));
        scan(#added, i -> (rows#(added#i) = ids#i; R#"keys"#(ids#i) = added#i)));
    R#"tests" = R#"tests" + 1;
    r := interiorPoint C;
    T.cache#"trackedRegularity" = (
        if r#0 === true then r
        else if r#0 === false then {false, hashTable apply(pairs r#1, (i, c) -> R#"keys"#i => c)}
        else (
            printerr "warning: regularity: the linear program gave no certified answer; using topcom instead";
            {topcomIsRegularTriangulation T, null})))

-- wallRows(M, tris): the wall inequalities of many triangulations tris (lists
-- of sorted simplices) of the columns of M, sharing one table of rows.
-- Returns (G, rowLists): G is an integer matrix, with one row for each
-- distinct oriented circuit occurring as a wall (or insertion wall, see
-- insertionWalls) of some triangulation, restricted to the columns N0 not in
-- a fixed basis B0 (the first simplex of the first triangulation); rowLists#i
-- is the list of rows of G for tris#i.  Then tris#i is regular iff
-- G^(rowLists#i) t > 0 has a solution: any height vector is congruent, modulo
-- the row space of M, to one that vanishes on B0, and z . w = z_N0 . w_N0 for
-- such w and every circuit z (as for wallMatrixN, but with B0 fixed, so that
-- the rows are shared).  The rows are the same as those of wallCircuits: a
-- wall c with apex a gives the circuit of c, oriented positive on a.
wallRows = method()
wallRows(Matrix, List) := Sequence => (M, tris) -> (
    n := numcols M;
    N0 := if #tris == 0 then {} else toList(0 .. n - 1) - set first first tris;
    rowOf := new MutableHashTable;   -- {inTri, notInTri} => row number
    rowOfWall := new MutableHashTable;  -- (c, a) => row number
    rows := new MutableList;
    rowNumber := (c, a) -> rowOfWall#(c, a) ??= (
        z := circuitOf(M, c);
        if z#(position(c, i -> i == a)) < 0 then z = - z;
        key := {c_(positions(z, zi -> zi > 0)), c_(positions(z, zi -> zi < 0))};
        rowOf#key ??= (
            r := new MutableList from (n : 0);
            scan(#c, k -> r#(c#k) = z#k);
            rN := (toList r)_N0;
            d := lcm apply(rN, x -> denominator(x * 1_QQ));
            rows#(#rows) = apply(rN, x -> lift(d * x * 1_QQ, ZZ));
            #rows - 1));
    rowLists := for tri in tris list
        unique for ca in join(wallsAndApexes tri, insertionWalls(M, tri)) list rowNumber ca;
    G := if #rows == 0 then map(ZZ^0, ZZ^(#N0), 0) else matrix toList rows;
    (G, rowLists))

-- regularities Ts: isRegularTriangulation for each of the triangulations Ts
-- (a list of Booleans), for triangulations of one configuration: the walls
-- are shared (wallRows), and so are the certificates of non-regularity
-- (coneInteriorLatticePoints).  Much faster than testing them one at a time
-- (h11 = 6, 5196 fine fans: 1.7 s instead of 4 s).
regularities = method()
regularities List := List => Ts -> (
    if #Ts == 0 then return {};
    (G, rowLists) := wallRows(matrix first Ts, Ts/max);
    rs := coneInteriorLatticePoints(- G, rowLists);
    for i from 0 to #Ts - 1 list (
        r := rs#i;
        if r#0 =!= null then r#0
        else (
            printerr "warning: regularity: the linear program gave no certified answer; using topcom instead";
            topcomIsRegularTriangulation Ts#i))
    )

-- Gale dual (charge matrix) Q of a configuration A: an integer matrix whose rows form
-- a basis of ker A over ZZ.  Rows generate the lattice of linear relations
-- on the columns of A.  In the GLSM/CY context the rows are the U(1)
-- charges of the chiral fields.  Defined as transpose syz A; users who
-- want a reduced basis (e.g., LLL) can compute it themselves and pass it
-- via GaleDual => myQ to secondaryCone.
galeDual = method()
galeDual Matrix := Matrix => A -> A.cache#"galeDual" ??= transpose syz A
galeDual Triangulation := Matrix => T -> galeDual matrix T

-- Secondary cone of a triangulation, returned as an integer inequality
-- matrix M such that the secondary cone (modulo lineality) is
--   { t in QQ^(N-d) : M * t >= 0 },
-- where t = Q * w represents weights modulo the row span of A (the
-- lineality space).  By default Q = galeDual(matrix T) (rows are a
-- basis of ker A); pass GaleDual => myQ to use a different basis.
-- Each wall-circuit row z (length N, in ker A) is expressed as z = z' * Q
-- with z' of length (N-d) (unique, as the rows of Q are independent); the rows
-- of M are these z' (integers when the rows of Q are a basis of the lattice
-- ker A, as for galeDual; otherwise each row is scaled by a positive
-- integer, which does not change the cone).
-- (A, tri) is regular iff this cone has nonempty interior, which can be
-- tested with interiorPoint coneLP M.

-- qCoordinates(M, Q, B): a matrix L over QQ with Q * L = 1, so z' = z * L
-- for z = z' * Q in the row space of Q (any such L gives the same z').  B is a
-- list of columns of M forming a basis of its column space (e.g. a maximal
-- simplex of a triangulation), and N the other columns; then the square
-- submatrix Q_N is invertible, and L is Q_N^-1 on the rows N, 0 on the rows B.
-- (Faster than id // Q over ZZ, a Groebner basis computation that does not
-- finish for 400 x 400 matrices.)  Cached in M.cache, for each Q.
qCoordinates = method()
qCoordinates(Matrix, Matrix, List) := Matrix => (M, Q, B) -> (
    Ls := M.cache#"qCoordinates" ??= new MutableHashTable;
    Ls#Q ??= (
        N := toList(0 .. numcols M - 1) - set B;
        (id_(QQ^(numcols M)))_N * inverse promote(Q_N, QQ))
    )

secondaryCone = method(Options => {GaleDual => null})
secondaryCone Triangulation := Matrix => opts -> T -> (
    M := matrix T;
    Q := if opts.GaleDual === null then galeDual M else opts.GaleDual;
    wcs := wallCircuits T;
    if #wcs == 0 then return map(ZZ^0, ZZ^(numrows Q), 0);
    L := qCoordinates(M, Q, first max T);
    Z := map(QQ^(#wcs), QQ^(numcols M), wcs/last) * L;  -- one row z' per wall circuit
    if ring M =!= ZZ then return Z;
    -- M over ZZ: Z is integral if Q is a basis of the lattice ker M; if not,
    -- scale each row to integers
    try lift(Z, ZZ) else matrix apply(entries Z, r -> (
            d := lcm apply(r, denominator);
            apply(r, a -> lift(d * a, ZZ))))
    )
secondaryCone(Matrix, List) := Matrix => opts -> (A, tri) -> secondaryCone(triangulation(A, tri), opts)

-- previously in triangulations-code.m2,
link = method()
link(List, List) := (tau, triangulation) -> (
    S := select(triangulation, t -> isSubset(tau, t));
    sort for s in S list sort toList (set s - set tau)
    )

bistellarFlip = method()

-- simplicesContaining tri: a hash table from each vertex to the list of the
-- simplices of tri containing it (used to compute links quickly).
simplicesContaining = tri -> (
    P := partition(first, flatten for s in tri list for v in s list (v, s));
    applyValues(P, L -> L/last)
    )

-- linkOf(tau, containing): the link of the face tau in the triangulation
-- indexed by containing (see simplicesContaining): the sorted list of t - tau
-- for the simplices t containing tau.  Same as link(tau, tri).
linkOf = (tau, containing) -> (
    if any(tau, v -> not containing#?v) then return {};
    candidates := first sort apply(tau, v -> (#containing#v, containing#v));
    sort for t in candidates#1 list (
        if isSubset(tau, t) then sort toList(set t - set tau) else continue)
    )

-- flipSimplices(tri, containing, affineCircuit): the list of simplices of the
-- bistellar flip of tri along affineCircuit = {neg, pos} (the signed parts of a
-- circuit, e.g. from flipCandidates), not sorted; or null if tri cannot be
-- flipped there.  The two triangulations of the circuit are
-- T1 = {whole - {v} : v in neg} and T2 = {whole - {v} : v in pos}.  A flip is
-- possible iff exactly one of them is in tri, with a common link L; then L*T1
-- is replaced by L*T2 (or the other way).  containing: see simplicesContaining.
flipSimplices = (tri, containing, affineCircuit) -> (
    P := flipParts(tri, containing, affineCircuit);
    if P === null then null else select(tri, t -> not P#0#?t) | P#1
    )

-- flipParts(tri, containing, affineCircuit): null, or the Sequence
-- (outgoing, incoming) for flipSimplices: the Set of simplices of tri that the
-- flip removes, and the List of (sorted) simplices that it adds.
-- containing: the HashTable simplicesContaining tri.
flipParts = method()
flipParts(List, HashTable, List) := Sequence => (tri, containing, affineCircuit) -> (
    if any(affineCircuit, side -> #side == 0) then return null;  -- e.g. a totally cyclic circuit
    whole := sort unique flatten affineCircuit;
    T1 := for v in affineCircuit#0 list delete(v, whole);
    T2 := for v in affineCircuit#1 list delete(v, whole);
    S1 := unique for tau in T1 list linkOf(tau, containing);
    S2 := unique for tau in T2 list linkOf(tau, containing);
    if #S1 > 1 or #S2 > 1 then return null;  -- one side partly present
    S1 = first S1;
    S2 = first S2;
    if #S1 == 0 and #S2 == 0 then return null;  -- neither side present
    -- Both sides cannot be present: the points of `whole` would then be
    -- triangulated in two ways.
    assert(#S1 == 0 or #S2 == 0);
    if #S1 == 0 then (
        S1 = S2;
        (T1,T2) = (T2,T1);
        );
    outgoing := set flatten for s in S1 list for tau in T1 list sort join(s,tau);
    incoming := flatten for s in S1 list for tau in T2 list sort join(s,tau);
    (outgoing, incoming)
    )

-- insertSorted(L, N): the sorted list of the elements of L and N, for L sorted
-- (and usually long) and N short: each element of N is put in place by binary
-- search, so only about #N * log(#L) comparisons are made.
insertSorted = method()
insertSorted(List, List) := List => (L, N) -> (
    N = sort N;
    -- pos(x): the number of elements of L that are < x
    pos := x -> (
        lo := 0; hi := #L;
        while lo < hi do (
            mid := (lo + hi) // 2;
            if (L#mid ? x) === symbol < then lo = mid + 1 else hi = mid);
        lo);
    ps := apply(N, pos);
    starts := prepend(0, ps);
    ends := append(ps, #L);
    flatten for k from 0 to #N list (
        piece := L_{starts#k .. ends#k - 1};
        if k < #N then append(piece, N#k) else piece)
    )

-- bistellarFlip: see flipSimplices.  Returns null if the candidate is not
-- flippable in tri (the simplices of one side are present but with different
-- links, or neither side is present).
bistellarFlip(List,List) := (tri, affineCircuit) -> (
    tri' := flipSimplices(tri, simplicesContaining tri, affineCircuit);
    if tri' === null then null else sortTriangulation tri'
    )

-- flipTriangulation(T, containing, affineCircuit): bistellarFlip(T, ...), with
-- the index containing = simplicesContaining max T (a HashTable) computed by
-- the caller.  Returns the flipped Triangulation, or null if T cannot be
-- flipped along affineCircuit.
flipTriangulation = method()
flipTriangulation(Triangulation, HashTable, List) := Triangulation => (T, containing, affineCircuit) -> (
    P := flipParts(max T, containing, affineCircuit);
    if P === null then return null;
    (outgoing, incoming) := P;
    incoming = shareCells(matrix T, incoming);
    -- max T is sorted, and removing simplices keeps it sorted; its simplices
    -- are (usually) already shared
    kept := select(max T, t -> not outgoing#?t);
    T1 := makeTriangulation(matrix T, vectors T, insertSorted(kept, incoming));
    -- store the change, so that flipData T1 can be built from T's flip data
    -- when needed (if both sides have size >= 2, the used columns stay the same)
    if T.cache#?(symbol flipData) and all(affineCircuit, side -> #side >= 2) then (
        T1.cache#"flipChange" = (T.cache.flipData, outgoing, incoming);
        -- the same for the wall table (see wallTable)
        if T.cache#?"wallTable" then
            T1.cache#"wallChange" = (T.cache#"wallTable", T.cache.flipData, outgoing, incoming));
    T1
    )

bistellarFlip(Triangulation, List) := (T, affineCircuit) ->
    flipTriangulation(T, simplicesContaining max T, affineCircuit)

-- flipCircuits(T, fine): the candidate circuits {neg, pos} for flips of T
-- (from flipCandidates).  fine = true: only circuits with both sides of size
-- >= 2, so a flip preserves the support of T.  fine = false: size-1 sides are
-- also allowed, which can drop a vertex from the support (or add one).
flipCircuits = method()
flipCircuits(Triangulation, Boolean) := List => (T, fine) -> (
    cs := flipCandidates T;
    if fine then select(cs, z -> #z#0 > 1 and #z#1 > 1)
    else select(cs, z -> #z#0 >= 1 and #z#1 >= 1)
    )

flipNeighbors = method(Options => {Fine => true})
flipNeighbors Triangulation := List => opts -> T -> (
    -- each element of the result is of the form:
    -- {circuit, triangulation}
    -- With Fine => true (default), only flips preserving the support (see
    -- flipCircuits).
    containing := simplicesContaining max T;
    for c in flipCircuits(T, opts.Fine) list (
        T1 := flipTriangulation(T, containing, c);
        if T1 === null then continue else {c, T1}
        )
    )

-- walkRegularity T0: a function T -> isRegularTriangulation T, for the
-- triangulations met along a walk on the flip graph from T0 (any
-- triangulations of matrix T0, in fact).  It uses one live LP for all of them
-- (regularityTracker): consecutive triangulations of a walk share most of
-- their walls, so each test changes a few rows of the LP and starts from the
-- previous solution (at 406 columns: 5-70 ms, instead of 0.5 s).  T0 is
-- tested first, so that its wall table is known: then those of its flips are
-- updated from it (see wallTable).  Without the engine's cone LP (older
-- Macaulay2): isRegularTriangulation.
walkRegularity = T0 -> (
    if rawConeLP === null then return T -> isRegularTriangulation T;
    R := regularityTracker matrix T0;
    trackedRegularity(R, T0);
    T -> first trackedRegularity(R, T))

-- flipWalk(T0, fine, keep, limit): breadth-first search over the flip graph
-- from T0, through the triangulations T with keep T (T0 is always kept); at
-- most limit of them are returned.  fine: only support-preserving flips (see
-- flipNeighbors).  'seen' records every triangulation encountered, kept or not,
-- so that keep (e.g. a regularity test) is called once per triangulation.
-- 'queue' is both the frontier and the result so far.
flipWalk = (T0, fine, keep, limit) -> (
    seen := new MutableHashTable;
    seen#T0 = true;
    queue := new MutableList from {T0};
    nextIdx := 0;
    while nextIdx < #queue and #queue < limit do (
        cur := queue#nextIdx;
        nextIdx = nextIdx + 1;
        -- the flips of cur, made one at a time (not all at once, as flipNeighbors
        -- does), so that we stop as soon as we have limit triangulations
        containing := simplicesContaining max cur;
        for c in flipCircuits(cur, fine) do (
            if #queue >= limit then break;
            T1 := flipTriangulation(cur, containing, c);
            if T1 === null or seen#?T1 then continue;
            seen#T1 = true;
            if keep T1 then queue#(#queue) = T1
            else (
                -- T1 is not flipped further: do not keep cur's data alive
                remove(T1.cache, "flipChange");
                remove(T1.cache, "wallChange"));
            );
        -- the flips of cur are made, and its neighbours have their wall
        -- tables (if keep tests regularity): cur's is not needed any more
        remove(cur.cache, "wallTable");
        if debugLevel > 0 then
            << "todo = " << (#queue - nextIdx) << " and #triang = " << #queue << endl;
        );
    toList queue
    )


-- randomWalk(T0, fine, keep, steps): a random walk on the flip graph from T0,
-- through the triangulations T with keep T, for steps steps; returns where it
-- ends.  Each step: pick one of the C(T) = #flipCircuits(T, fine) candidate
-- circuits of the current T uniformly at random; if the flip T1 exists, keep T1
-- holds, and a Metropolis test passes (accept with probability
-- min(1, C(T)/C(T1))), move to T1; otherwise stay at T.  Then T -> T1 has
-- probability min(1/C(T), 1/C(T1)), which is symmetric, so in the long run
-- each triangulation reachable from T0 (through ones with keep) is equally
-- likely.  Uses random, so setRandomSeed makes it reproducible.
randomWalk = method()
randomWalk(Triangulation, Boolean, Function, ZZ) := Triangulation => (T0, fine, keep, steps) -> (
    cur := T0;
    cs := flipCircuits(cur, fine);
    containing := simplicesContaining max cur;
    for i from 1 to steps do (
        if #cs == 0 then break;
        T1 := flipTriangulation(cur, containing, cs#(random(#cs)));
        if T1 === null then continue;
        cs1 := flipCircuits(T1, fine);
        -- accept with probability min(1, #cs / #cs1)
        if #cs1 > #cs and random(#cs1) >= #cs then continue;
        if not keep T1 then continue;
        cur = T1;
        cs = cs1;
        containing = simplicesContaining max cur;
        );
    cur
    )

randomTriangulation = method(Options => {
        Steps => 100,
        Fine => null,         -- null: true for a Matrix, isFine T0 for a Triangulation
        RegularOnly => null,  -- null: true for a Matrix, isRegularTriangulation T0 for a Triangulation
        Homogenize => true})
randomTriangulation Triangulation := Triangulation => opts -> T0 -> (
    fine := opts.Fine ?? isFine T0;
    -- one live LP for the regularity tests of the walk (walkRegularity)
    isReg := if opts.RegularOnly === false then null else walkRegularity T0;
    regular := opts.RegularOnly ?? isReg T0;
    keep := if regular then isReg else T -> true;
    randomWalk(T0, fine, keep, opts.Steps)
    )
randomTriangulation Matrix := Triangulation => opts -> A -> (
    fine := opts.Fine ?? true;
    T0 := oneTriangulation(A, Homogenize => opts.Homogenize, Fine => fine);
    if T0 === null then return null;
    randomTriangulation(T0, Steps => opts.Steps, Fine => fine, RegularOnly => opts.RegularOnly ?? true)
    )

-- randomSimplicialFan A, randomStarFan A: start at oneSimplicialFan A or
-- oneStarFan A (Fine and RegularOnly default to true).
-- randomSimplicialFan T0, randomStarFan T0: continue a walk from T0 (Fine and
-- RegularOnly default to isFine T0 and isRegularTriangulation T0), so that
-- T = randomStarFan T, repeated, samples along one long walk.
randomSimplicialFan = method(Options => {Steps => 100, Fine => null, RegularOnly => null})
randomSimplicialFan Matrix := Triangulation => opts -> A -> (
    T0 := oneSimplicialFan(A, Fine => opts.Fine ?? true);
    if T0 === null then return null;
    randomSimplicialFan(T0, Steps => opts.Steps, Fine => opts.Fine ?? true,
        RegularOnly => opts.RegularOnly ?? true)
    )
randomSimplicialFan Triangulation := Triangulation => opts -> T0 ->
    randomTriangulation(T0, Steps => opts.Steps, Fine => opts.Fine, RegularOnly => opts.RegularOnly)

randomStarFan = method(Options => {Steps => 100, Fine => null, RegularOnly => null})
randomStarFan Matrix := Triangulation => opts -> A -> (
    starSetup(A, "randomStarFan");
    T0 := oneStarFan(A, Fine => opts.Fine ?? true);
    if T0 === null then return null;
    randomStarFan(T0, Steps => opts.Steps, Fine => opts.Fine ?? true,
        RegularOnly => opts.RegularOnly ?? true)
    )
randomStarFan Triangulation := Triangulation => opts -> T0 -> (
    starSetup(matrix T0, "randomStarFan");  -- the origin is interior, no column is zero
    if not refinesFaceFan T0 then
        error "randomStarFan: expected a star fan (a fan refining the face fan of the convex hull of the columns)";
    fine := opts.Fine ?? isFine T0;
    isReg := if opts.RegularOnly === false then null else walkRegularity T0;
    regular := opts.RegularOnly ?? isReg T0;
    keep := T -> refinesFaceFan T and (not regular or isReg T);
    randomWalk(T0, fine, keep, opts.Steps)
    )

-- Star fans and star triangulations.  A star fan F on A (a fan refining the
-- face fan of the convex hull of the columns of A) and the star triangulation T
-- of the point set A + origin (the origin is the last column, index
-- numColumns A) determine each other: the simplices of T are the cones of F
-- with the origin added.  The two matrices are made once and linked (cached in
-- each other's cache), so that all conversions from fans on A give
-- triangulations on the same matrix, and back; F and T are also cached in each
-- other's cache, so converting back returns the original object.
-- starPointMatrix(A, vecsA): (M0, vecs0), M0 = augment(A | 0), the matrix of the
-- triangulations of the point set A + origin.
starPointMatrix = (A, vecsA) -> A.cache#"starPointMatrix" ??= (
    M0 := augment(A | matrix(ring A, toList(numRows A : {0})));
    vecs0 := transpose entries M0;
    M0.cache#"starFanMatrix" = (A, vecsA);
    (M0, vecs0)
    )

-- starFanMatrix(M0, vecs0): (A, vecsA), the inverse of starPointMatrix: A is M0
-- without its last row (the ones) and its last column (the origin).
starFanMatrix = (M0, vecs0) -> M0.cache#"starFanMatrix" ??= (
    A := M0^(toList(0 .. numRows M0 - 2))_(toList(0 .. numColumns M0 - 2));
    vecsA := transpose entries A;
    A.cache#"starPointMatrix" = (M0, vecs0);
    (A, vecsA)
    )

-- starFanToTriangulation F: the star triangulation of A + origin whose star fan
-- is F (A = matrix F).  The cones of F are sorted, and so is the list of them;
-- appending n (larger than every column index of A) keeps both sorted.
starFanToTriangulation = method()
starFanToTriangulation Triangulation := Triangulation => F -> F.cache#"starTriangulation" ??= (
    fn := "starFanToTriangulation";
    A := matrix F;
    if #first max F != numRows A then
        error(fn | ": expected a fan (a triangulation of a vector configuration)");
    starSetup(A, fn);  -- the origin is interior, no column is zero
    if not refinesFaceFan F then
        error(fn | ": expected a fan refining the face fan of the convex hull of the columns");
    (M0, vecs0) := starPointMatrix(A, vectors F);
    n := numColumns A;
    T := newTriangulationSorted(M0, vecs0, apply(max F, c -> append(c, n)));
    T.cache#"starFan" = F;
    T
    )

-- starTriangulationToFan T: the star fan of T, a star triangulation of a point
-- set whose last column is the origin.  The origin is the last index of each
-- simplex; dropping it keeps the simplices and the list of them sorted.
starTriangulationToFan = method()
starTriangulationToFan Triangulation := Triangulation => T -> T.cache#"starFan" ??= (
    fn := "starTriangulationToFan";
    M0 := matrix T;
    d := numRows M0 - 1;
    if #first max T != d + 1 or any(flatten entries M0^{d}, x -> x != 1) then
        error(fn | ": expected a triangulation of a point set");
    if any(drop(last vectors T, -1), x -> x != 0) then
        error(fn | ": expected the last column to be the origin");
    if not isStar T then
        error(fn | ": expected every simplex to contain the origin (the last column)");
    (A, vecsA) := starFanMatrix(M0, vectors T);
    starSetup(A, fn);  -- the origin is interior, no other column is zero
    F := newTriangulationSorted(A, vecsA, apply(max T, s -> drop(s, -1)));
    F.cache#"starTriangulation" = T;
    F
    )

flipGraph = method(Options => {
        Limit=>infinity,
        RegularOnly=>false,
        Fine => true,
        Homogenize => null,  -- Matrix form: null means true; (A, tri): see triangulation
        Strategy => Engine}
    )
flipGraph Triangulation := HashTable => opts -> T0 -> (
    -- Breadth first search over the bistellar-flip graph starting at T0, recording both the
    -- list of triangulations reached and the edges (i, j, circuit) connecting them.
    -- index#T encodes either the position in 'queue' (a non-negative integer)
    -- or -1 to mark a triangulation that was visited but rejected (e.g.
    -- non-regular under RegularOnly => true), so we don't re-test it.
    -- Edges are recorded once per undirected pair, when discovered from the
    -- lower-indexed endpoint (j > i guard skips back-edges to already-processed nodes).
    -- Strategy selects the regularity test (see isRegularTriangulation); with
    -- Engine, one live LP for all the tests (walkRegularity).
    isReg := if not opts.RegularOnly then null
        else if opts.Strategy === Engine then walkRegularity T0
        else T -> isRegularTriangulation(T, Strategy => opts.Strategy);
    index := new MutableHashTable;
    index#T0 = 0;
    queue := new MutableList from {T0};
    edges := new MutableList from {};
    nextIdx := 0;
    while nextIdx < #queue and #queue < opts.Limit do (
        cur := queue#nextIdx;
        i := nextIdx;
        nextIdx = nextIdx + 1;
        for cT1 in flipNeighbors(cur, Fine => opts.Fine) do (
            if #queue >= opts.Limit then break;
            (c, T1) := (cT1#0, cT1#1);
            if index#?T1 then (
                jSeen := index#T1;
                if jSeen === -1 then continue;
                if jSeen > i then edges#(#edges) = (i, jSeen, c);
                continue;
                );
            if opts.RegularOnly and not isReg T1 then (
                index#T1 = -1;
                continue;
                );
            jNew := #queue;
            index#T1 = jNew;
            queue#(#queue) = T1;
            edges#(#edges) = (i, jNew, c);
            );
        if debugLevel > 0 then
            << "todo = " << (#queue - nextIdx) << " and #triang = " << #queue << endl;
        );
    hashTable {
        symbol Triangulations => toList queue,
        symbol Edges => toList edges
        }
    )

flipGraph Matrix := HashTable => opts -> A -> (
    flipGraph(oneTriangulation(A, Homogenize => opts.Homogenize ?? true, Fine => true), opts)
    )
flipGraph(Matrix, List) := HashTable => opts -> (A, tri) -> (
    flipGraph(triangulation(A, tri, Homogenize => opts.Homogenize), opts)
    )

-- Secondary fan: the flipGraph of the regular triangulations of A (only
-- those with the support of the seed if Fine => true), augmented with each
-- triangulation's secondaryCone in a shared GaleDual Q.  Returns a
-- HashTable with keys
--   Triangulations  -- list of regular triangulations of A
--   Edges           -- list of (i, j, circuit) flips between them
--   Cones           -- list of integer matrices, one per triangulation,
--                      each giving the inequalities of the corresponding
--                      secondary cone in coordinates of Q
--   GaleDual    -- the Q used (so callers can lift t in (N-d)-coords
--                      back to weights w in N-coords via solve(Q, t))
secondaryFan = method(Options => {
        Fine => false,
        Limit => infinity,
        GaleDual => null,
        Strategy => Engine,
        Homogenize => true  -- Matrix form only
        })
secondaryFan Triangulation := HashTable => opts -> T -> (
    -- The walk only finds the whole (fine) secondary fan from a regular start,
    -- and with Fine => true from a fine one: see secondaryFan-review.md.
    if not isRegularTriangulation(T, Strategy => opts.Strategy) then
        error "secondaryFan: expected a regular triangulation";
    if opts.Fine and not isFine T then
        error "secondaryFan: expected a fine triangulation, since Fine => true";
    Q := if opts.GaleDual === null then galeDual T else opts.GaleDual;
    G := flipGraph(T,
        Limit => opts.Limit,
        RegularOnly => true,
        Fine => opts.Fine,
        Strategy => opts.Strategy);
    cones := apply(G.Triangulations, Ti -> secondaryCone(Ti, GaleDual => Q));
    hashTable {
        symbol Triangulations => G.Triangulations,
        symbol Edges          => G.Edges,
        symbol Cones          => cones,
        symbol GaleDual   => Q
        }
    )
secondaryFan Matrix := HashTable => opts -> A -> (
    T := oneTriangulation(A, Homogenize => opts.Homogenize, Fine => opts.Fine);
    if T === null then error(
        if opts.Fine then "secondaryFan: the configuration has no fine triangulation"
        else "secondaryFan: the configuration has no triangulation (the columns do not span)");
    secondaryFan(T, opts)
    )

volumeVector = method()
volumeVector Triangulation := T -> (
    M := matrix T;
    tri := max T;
    d := numRows M - 1;
    vol := hashTable for t in tri list t => (abs det M_t)/d!;
    if debugLevel > 0 then << "Volume = " << sum values vol << endl;
    for i from 0 to numColumns M - 1 list sum(select(tri, t -> member(i, t)), t -> vol#t)
    )
volumeVector(Matrix, List) := (A, tri) -> volumeVector triangulation(A, tri)

gkzVector = volumeVector

--------------------------------------------------------------------
-- Legacy functions: kept so that existing code keeps working; not for
-- new code (see the "Legacy functions" section of the doc node
-- Triangulations, and the doc node of each, for what to use instead).
--------------------------------------------------------------------

-- neighbors: renamed flipNeighbors (Graphs and EdgeIdeals also export
-- neighbors, so the name is not usable when they are loaded too).
neighbors = method(Options => {Fine => true})
neighbors Triangulation := List => opts -> T -> flipNeighbors(T, Fine => opts.Fine)

-- XXX working on this 15 June 2022.
-- Change all uses of fineStarTriangulation to return what?
-- Assumptions: A is a dxn matrix over the integers, or rationals.
--              convexHull A 
-- all columns of A should be boundary points (with the possible exception of the last column).
-- A can either contain the interior point to cone over, or not.
-- If it does contain it, I believe that no element of tri should use that index.

-- Returns: a new triangulation of the point set A | 0.
--  NOTE: not yet!  it currently returns a list of subsets, such that if one appends to each subset 
--    the number "numcols A", this will be a star triangulation.
--  NOTE: I'm not sure why this would need to be regular either...

fineStarTriangulation = method(Options => {ConeIndex => null})
fineStarTriangulation(Matrix, List) := List => opts -> (A, tri) -> (
    coneindex := if opts.ConeIndex === null then 
                     numcols A -- in this case, assume that the cone point is a new index, which would be 'numcols A'
                 else if instance(opts.ConeIndex, ZZ) and opts.ConeIndex >= 0 and opts.ConeIndex <= numcols A + 1 then
                     opts.ConeIndex
                 else
                     error "ConeIndex must be an index from 0 .. number of columns + 1...";
    aA := augment A;
    -- H := first halfspaces convexHull aA;
    H := transpose(-(first fourierMotzkin aA));
    myfacets := for e in entries H list (
        positions(flatten entries(matrix {e} * aA), x -> x == 0)
        );
    sort unique flatten for f in tri list for g in myfacets list (
        a := toList(set g * set f); 
        if #a < numRows A then 
            continue 
        else 
            sort append(a, coneindex)
        )
    )

-- TODO: is this really a regular triangulation?
-- I think it might be, as long as the cone index is not used in regularFineTriangulation.
regularFineStarTriangulation = method(Options => options fineStarTriangulation)
regularFineStarTriangulation Matrix := List => opts -> (A) -> (
    T := oneTriangulation(A, Fine => true);
    if T === null then error "regularFineStarTriangulation: no fine triangulation of the points exists";
    fineStarTriangulation(A, max T, opts)
    )

-- For a non-acyclic vector configuration A whose columns all lie on the
-- boundary of conv(A) and whose origin is interior to conv(A), this
-- function computes a regular, fine, star fan triangulation of A:
--   1. regular fine triangulation of conv(A) (as a point configuration);
--   2. for each polytope simplex f and each boundary facet g of conv(A),
--      collect the intersection f ∩ g; keep those of size d (these are
--      the (d-1)-faces of f lying on ∂conv(A) -- equivalently, the
--      polytope-tri (d-1)-faces on the boundary of conv(A));
--   3. wrap as a vector-config Triangulation; the origin is the implicit
--      cone vertex and is not stored.
-- (This is `fineStarTriangulation` with the cone-index append step
-- omitted -- the omitted vertex is the implicit origin.)
regularFineFanTriangulation = method()
regularFineFanTriangulation Matrix := Triangulation => A -> (
    polyT := oneTriangulation(A, Fine => true);  -- of the columns, as points
    if polyT === null then
        error "regularFineFanTriangulation: no fine triangulation of the columns, as points, exists";
    triangulation(A, boundaryFan(A, max polyT, first facetIndices A), Homogenize => false)
    )

regularFineTriangulation = method(Options => {Homogenize => true})
-- regularFineTriangulation A: oneTriangulation A (fine, from heights, by the
-- engine; see oneTriangulation).  We do not use topcom's
-- fine triangulation (topcomRegularFineTriangulation): it is wrong on some
-- point sets, and on non-acyclic vector configurations.
regularFineTriangulation Matrix := Triangulation => opts -> (A) ->
    oneTriangulation(A, Homogenize => opts.Homogenize, Fine => true)

-- regularFineTriangulation(Triangulation): walk to a fine + regular
-- triangulation via bistellar flips.  Stage 1: support-increasing
-- flips to reach a fine triangulation (@TO makeFine@).  Stage 2: BFS
-- over the fine-flip graph until a regular triangulation is reached.
-- The stage-2 error is not a bug: a fine triangulation that is not
-- connected to any regular fine triangulation via fine flips is a
-- known (rare, large) phenomenon worth reporting.
regularFineTriangulation Triangulation := Triangulation => opts -> T0 -> (
    T := makeFine T0;
    isReg := walkRegularity T;  -- one live LP for the search
    if isReg T then return T;
    seen := new MutableHashTable;
    seen#T = true;
    queue := new MutableList from {T};
    nextIdx := 0;
    while nextIdx < #queue do (
        cur := queue#nextIdx;
        nextIdx = nextIdx + 1;
        for cT1 in flipNeighbors cur do (
            T1 := cT1#1;
            if seen#?T1 then continue;
            seen#T1 = true;
            if isReg T1 then return T1;
            queue#(#queue) = T1;
            );
        );
    error("regularFineTriangulation: the fine triangulation reached is in a "
        | "connected component of the fine-flip graph with no regular "
        | "triangulation (visited " | toString #queue | " fine triangulations); "
        | "this is rare and worth reporting if encountered.")
    )

-- someTriangulation A: a regular triangulation of the vector configuration A,
-- fine if a fine one exists (oneTriangulation, Homogenize => false).
someTriangulation = method()
someTriangulation Matrix := Triangulation => A -> (
    T := oneTriangulation(A, Homogenize => false, Fine => true) ?? oneTriangulation(A, Homogenize => false, Fine => false);
    if T === null then error "someTriangulation: the columns of A do not span";
    T
    )

allTriangulations = method(Options => options topcomAllTriangulations)
allTriangulations Matrix := List => opts -> A -> (
    tris := topcomAllTriangulations(A, opts);
    M := if opts.Homogenize then augment A else A;
    vecs := transpose entries M;
    for t in tris list newTriangulation(M, vecs, t)
    )

-- Note: a Triangulation stores its points as vectors (i.e. the hogenization is already done or not done).
-- Second, this returns all flips (not just "Fine" flips), i.e. ones that would change the number of vectors.
flips = method(Options => {RegularOnly => true})
flips Triangulation := List => opts -> T -> (
    topcomFlips(matrix T, max T, Homogenize => false, RegularOnly => opts.RegularOnly)
    )

generateTriangulations = method(Options => {
        Limit=>infinity,
        RegularOnly=>false,
        Fine => true,
        Homogenize => null,  -- Matrix form: null means true; (A, tri): see triangulation
        Strategy => Engine})
generateTriangulations Triangulation := opts -> T0 -> (
    keep := if not opts.RegularOnly then T -> true
            else if opts.Strategy === Engine then walkRegularity T0
            else T -> isRegularTriangulation(T, Strategy => opts.Strategy);
    flipWalk(T0, opts.Fine, keep, opts.Limit)
    )
generateTriangulations Matrix := opts -> A -> (
    T := regularFineTriangulation(A, Homogenize => opts.Homogenize ?? true);
    generateTriangulations(T, opts)
    )
generateTriangulations(Matrix, List) := opts -> (A, tri) -> (
    T := triangulation(A, tri, Homogenize => opts.Homogenize);
    -- plain lists, as allTriangulations gave in earlier versions
    (generateTriangulations(T, opts))/max
    )

beginDocumentation()

doc ///
  Key
    Triangulations
  Headline
    generating and manipulating triangulations of point or vector configurations
  Description
    Text
      This package generates and manipulates triangulations of point or vector configurations,
      where the points or vectors all have {\bf integer} entries.
    Text
      @SUBSECTION "Data of a triangulation"@
    Text
      @UL {
          TO Triangulation,
          TO (triangulation, Matrix, List),
          TO (max, Triangulation),
          TO (vectors, Triangulation),
          TO (matrix, Triangulation)
          }@
    Text
      @SUBSECTION "Creating triangulations"@
    Text
      All (or many) of them, one of them, or a random one, of a point set or
      vector configuration, as simplicial fans, or as star fans.
    Text
      {\bf All these functions return only fine regular triangulations,
      unless asked otherwise}: the options {\tt Fine} and
      {\tt RegularOnly} are {\tt true} by default.  For example,
      {\tt triangulations A} is the list of the fine regular triangulations
      of the point set $A$, and
      {\tt triangulations(A, Fine => false, RegularOnly => false)} the list
      of all its triangulations.
    Text
      @UL {
          TO (triangulations, Matrix),
          TO (oneTriangulation, Matrix),
          TO (randomTriangulation, Matrix)
          }@
    Text
      @DIV{HR{}}@
    Text
      @UL {
          TO (simplicialFans, Matrix),
          TO (oneSimplicialFan, Matrix),
          TO (randomSimplicialFan, Matrix)
          }@
    Text
      @DIV{HR{}}@
    Text
      @UL {
          TO (starFans, Matrix),
          TO (oneStarFan, Matrix),
          TO (randomStarFan, Matrix)
          }@
    Text
      @DIV{HR{}}@
    Text
      @UL {
          TO (starFanToTriangulation, Triangulation),
          TO (makeFine, Triangulation)
          }@
    Text
      @DIV{HR{}}@
    Text
      The regular triangulation, simplicial fan, or star fan given by
      heights on the columns (fast, but not fine unless the heights make it so):
    Text
      @UL {
          TO "Triangulations :: regularTriangulation(Matrix,List)",
          TO (regularSimplicialFan, Matrix, List),
          TO (regularStarFan, Matrix, List)
          }@
    Text
      @SUBSECTION "Properties of triangulations"@
    Text
      @UL {
          TO (isWellDefined, Triangulation),
          TO (isRegularTriangulation, Triangulation),
          TO (regularTriangulationWeights, Triangulation),
          TO (isStar, Triangulation),
          TO (isFine, Triangulation)
          }@
    Text
      @SUBSECTION "Exploring the set of triangulations"@
    Text
      @UL {
          TO (flipCandidates, Triangulation),
          TO (bistellarFlip, Triangulation, List),
          TO (flipNeighbors, Triangulation),
          TO (flipGraph, Triangulation),
          TO (secondaryFan, Triangulation),
          TO (secondaryCone, Triangulation),
          TO (wallCircuits, Triangulation)
          }@
    Text
      @SUBSECTION "Linear programs for cones"@
    Text
      @UL {
          TO ConeLPComputation
          }@
    Text
      @SUBSECTION "Volumes and GKZ vectors"@
    Text
      @UL {
          TO (volumeVector, Triangulation)
          }@
    Text
      @SUBSECTION "Delaunay subdivisions"@
    Text
      @UL {
          TO (delaunayWeights, Matrix),
          TO (delaunaySubdivision, Matrix)
          }@
    Text
      @SUBSECTION "Legacy functions"@
    Text
      These functions are kept so that existing code keeps working.  New code
      should use the functions above instead.
    Text
      @UL {
          {TO (allTriangulations, Matrix), ": use ", TO triangulations, " or ", TO simplicialFans},
          {TO generateTriangulations, ": use ", TO triangulations, " with ", TT "Limit", ", or ", TO flipGraph},
          {TO regularFineTriangulation, ": use ", TO oneTriangulation},
          {TO (regularFineStarTriangulation, Matrix), ": use ", TO oneStarFan},
          {TO (fineStarTriangulation, Matrix, List), ": use ", TO oneStarFan},
          {TO (someTriangulation, Matrix), ": use ", TO oneSimplicialFan},
          {TO (regularFineFanTriangulation, Matrix), ": use ", TO oneStarFan},
          {TO (flips, Triangulation), ": use ", TO flipNeighbors},
          {TO (neighbors, Triangulation), ": use ", TO flipNeighbors}
          }@
    Text
      @SUBSECTION "Chirotopes"@
    Text
      @UL {
          TO Chirotope,
          TO (chirotope, Matrix),
          TO (naiveChirotope, Matrix)
          }@
    Text
      This package is designed to help compute and explore the set of all (or many) triangulations
      of a point set or a vector configuration.

      We give a sample use of this package.
    Example
      LP = {{-1, 0, -1, 1}, {-1, 0, 1, 0}, {-1, 0, 2, -1}, {-1, 1, -1, 0}, {1, 0, -1, 0}, {1, 0, 1, 0}, {2, -1, -1, 0}, {0, 0, 1, 0}, {1, 0, 0, 0}, {0,0,0,0}}      
      A = transpose matrix LP
      elapsedTime Ts = triangulations A;
      #Ts == 51
      select(Ts, T -> isStar T)
      T = oneTriangulation A
      G = flipGraph(T, RegularOnly => true);
      #G.Triangulations == #Ts
  SeeAlso
    "Polyhedra::Polyhedra"
    "Topcom::Topcom"
    "ReflexivePolytopesDB::ReflexivePolytopesDB"
///

doc ///
  Key
    isRegularTriangulation
    (isRegularTriangulation, Triangulation)
    (isRegularTriangulation, Matrix, List)
    [isRegularTriangulation, Strategy]
  Headline
    determine if a given triangulation is a regular triangulation
  Usage
    isRegularTriangulation T
  Inputs
    T:Triangulation
      a triangulation of a point or vector configuration
    Strategy => Symbol
      either {\tt Engine} (a linear program in Macaulay2, with an exactly
      checked answer; see below) or {\tt Topcom} (topcom's {\tt checkregularity}, run as a
      separate process, much slower)
  Outputs
    :Boolean
      whether the given triangulation is regular
  Description
    Text
      The form {\tt isRegularTriangulation(A, tri)} is the same as {\tt isRegularTriangulation triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      A triangulation is called regular if it can be constructed in the following way: place the
      point set in one higher dimension at various heights in the new variable.  Compute the
      convex hull.  Collect the list of facets with downward pointing normal (last coordinate of normal vector
      is negative).  If each of these is a simplex, then these form a triangulation of the
      original point set.  A triangulation which arises this way is called {\it regular}.  See
      the book [deLoera et al] for more details and many beautiful properties of such triangulations.
    Text
      With {\tt Strategy => Engine}, the triangulation is regular iff some
      height vector $w$ has $z \cdot w > 0$ for every row $z$ of
      @TO wallCircuits@ (one row per wall between two maximal simplices, and
      one per unused column).  Adding a linear function to $w$ changes
      nothing, so we may take $w = 0$ on the columns of the first simplex
      of $T$; with $Z$ the matrix of the rows $z$ restricted to the other
      columns, $T$ is regular iff $Z t > 0$ has a solution $t$.  No choice
      of coordinates (no @TO galeDual@) is needed.
      A linear program decides this, and the answer
      is then checked exactly: an integer such point when the answer is yes,
      and a nonzero integer vector $y \ge 0$ with $y^T Z = 0$ when it is no.
      If neither can be made exact (a numerical failure), a warning is
      printed and topcom is used instead.  With {\tt Strategy => Topcom},
      this is @TO "Topcom::topcomIsRegularTriangulation"@.
    Text
      The following example is one of the simplest examples of a non-regular
      triangulation.  Notice that {\tt tri} is a triangulation of the
      polytope which is the convex hull of the columns of $A$, which are
      the only points allowed in the triangulation.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      tri = {{0,1,2}, {1,3,5}, {2,3,4}, {0,1,5},
          {0,2,4}, {3,4,5}, {1,2,3}}
      T = triangulation(A, tri)
    Text
      We check that {\tt T} is indeed a triangulation, and whether it is a regular triangulation.
    Example
      isWellDefined T
      isRegularTriangulation T
  SeeAlso
    (regularTriangulationWeights, Triangulation)
    secondaryCone
    "Topcom::topcomIsRegularTriangulation"
    oneTriangulation
    (isWellDefined, Triangulation)
///

doc ///
  Key
    Triangulation
  Headline
    a triangulation of a point or vector configuration
  Description
    Text
      A {\tt Triangulation} packages a point (or vector) configuration $A$
      together with a triangulation of the columns of $A$, given as a list
      of maximal simplices.  Each simplex is a sorted list of column
      indices into $A$, and the outer list is sorted as well.
    Text
      Construct a {\tt Triangulation} with @TO triangulation@ from an
      explicit matrix and list, or from just a matrix with
      @TO oneTriangulation@, @TO triangulations@, or the other functions
      listed in @TO Triangulations@.  Inspect one with the accessors
      @TO (max, Triangulation)@, @TO (vectors, Triangulation)@, and
      @TO (matrix, Triangulation)@.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      max T
      matrix T
      vectors T
    Text
      By default, the matrix stored in {\tt T} is the {\it homogenized}
      configuration, with a final row of $1$'s appended; most algorithms
      in this package operate on homogenized vectors.  Pass
      {\tt Homogenize => false} to @TO triangulation@ if the input is
      already a vector configuration.
  SeeAlso
    triangulation
    oneTriangulation
    triangulations
    (max, Triangulation)
    (vectors, Triangulation)
    (matrix, Triangulation)
///

doc ///
  Key
    triangulation
    (triangulation, Matrix, List)
    (triangulation, List, List)
    [triangulation, Homogenize]
  Headline
    make a Triangulation object
  Usage
    triangulation(A, T)
    triangulation(vecs, T)
  Inputs
    A:Matrix
      whose columns are the points or vectors of the configuration
    vecs:List
      a list of points or vectors (each entry a list of integers or rationals);
      equivalent to passing {\tt transpose matrix vecs}
    T:List
      representing a triangulation of the columns of $A$ (each element in the list
      is a list of indices in the range $0, \ldots, n-1$, where $n$ is the number of
      columns of $A$)
    Homogenize => Boolean
      controls how $A$ is interpreted.  If {\tt null}, the
      interpretation is inferred from the size of the max simplices in $T$
      (see Description below).  Pass {\tt true} to force a point-set
      interpretation (a row of $1$'s is appended to $A$ before storing) or
      {\tt false} to force a vector-configuration interpretation (matrix
      stored as-is).  An explicit value inconsistent with the simplex sizes
      is an error.
  Outputs
    :Triangulation
      A @TO Triangulation@ object.  Very little computation is performed:
      the indices are checked to be in range, but not that $T$ is a
      triangulation (use @TO (isWellDefined, Triangulation)@ for that).  A
      point set is stored as its homogenized vector configuration
      (see @TO (vectors, Triangulation)@ and @TO (matrix, Triangulation)@).
  Description
    Text
      The {\tt Homogenize} option determines how $A$ is interpreted, not
      just how it is stored.  By default the constructor inspects the size
      of the max simplices in $T$:
    Text
      $\bullet$ if every max simplex has size {\tt numRows A + 1},
      $A$ is treated as a point set and the stored matrix is $A$ with an
      appended row of $1$'s (homogenisation);
    Text
      $\bullet$ if every max simplex has size {\tt numRows A},
      $A$ is already a vector configuration (e.g., a $d \times n$ matrix
      of rays in $\RR^d$) and is stored as given.
    Text
      Downstream routines (regularity, flips, chirotope, $\ldots$) read the
      ambient dimension from the stored matrix, so the two interpretations
      yield genuinely different triangulations of the same combinatorial $T$.
      Passing {\tt Homogenize => true} or {\tt false} forces a particular
      interpretation; an explicit value inconsistent with the inferred one
      is rejected.
    Example
      P = hypercube 3
      A = vertices P
      T = topcomRegularFineTriangulation A
      tri = triangulation(A, T)
      matrix tri
      vectors tri
      max tri
      isWellDefined tri
      netList flipCandidates tri
      isFine tri
      isStar tri
      isRegularTriangulation tri
    Text
      A vector configuration: simplex size matches the row count of $A$,
      so no homogenisation is applied.
    Example
      V = transpose matrix {{1,1,1,1},{0,1,1,1},{1,0,1,1},{1,1,0,1},{0,0,1,1},{0,1,0,1},{1,0,0,1},{0,0,0,1}}
      triV = {{0,1,2,3},{1,2,3,4},{1,3,4,5},{2,3,4,6},{3,4,5,6},{4,5,6,7}}
      Tv = triangulation(V, triV)
      matrix Tv
    Text
      The (List, List) form is convenient when the configuration is given
      as a list of vectors:
    Example
      triangulation({{0,0},{1,0},{0,1},{1,1}}, {{0,1,2},{1,2,3}})
  Caveat
  SeeAlso
    Triangulation
    (max, Triangulation)
    (vectors, Triangulation)
    (matrix, Triangulation)
    oneTriangulation
    (isWellDefined, Triangulation)
///

doc ///
  Key
    makeFine
    (makeFine, Triangulation)
  Headline
    make a triangulation fine by stellar subdivisions
  Usage
    T = makeFine T0
  Inputs
    T0:Triangulation
      a triangulation, possibly non-fine (some columns of $A$ unused)
  Outputs
    T:Triangulation
      a fine triangulation obtained from $T_0$ by adding the unused columns
  Description
    Text
      Each unused column $v$, in column order, is added by a stellar
      subdivision: each cone of $T_0$ containing $v$ is replaced by the cones
      spanned by $v$ and the facets of that cone that do not contain $v$.
      These are
      exactly the support-increasing bistellar flips.  A stellar subdivision
      of a regular triangulation is regular, so if $T_0$ is regular, so is
      the result.
    Text
      It is an error if no fine triangulation exists, which happens exactly
      when a column is zero or two columns are positive multiples of each
      other (for a point set: a repeated point).
    Example
      A = transpose matrix {{-1,-1,1,1},{-1,-1,1,2},{-1,-1,2,1},{-1,3,-1,-1},{2,-1,-1,-1},{-1,1,0,0}}
      t0 = triangulation(A, {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}})
      isFine t0
      T = makeFine t0
      isFine T
  SeeAlso
    oneTriangulation
    isFine
    flipNeighbors
///

doc ///
  Key
    (max, Triangulation)
  Headline
    the maximal simplices of a triangulation
  Usage
    max T
  Inputs
    T:Triangulation
  Outputs
    :List
      of lists, each a sorted list of column indices defining a maximal
      simplex of $T$
  Description
    Text
      Returns the list of maximal simplices of the triangulation.  The
      outer list is sorted, and each inner list (a simplex) is sorted as
      well, so that two triangulations with the same simplices have
      identical {\tt max}.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      max T
  SeeAlso
    Triangulation
    (vectors, Triangulation)
    (matrix, Triangulation)
///

doc ///
  Key
    vectors
    (vectors, Triangulation)
  Headline
    the column vectors of the configuration underlying a triangulation
  Usage
    vectors T
  Inputs
    T:Triangulation
  Outputs
    :List
      whose $i$-th entry is the $i$-th column of @TO (matrix, Triangulation)@,
      represented as a list of integers
  Description
    Text
      Returns the columns of the matrix associated to $T$ as a list of
      column vectors.  If $T$ was constructed with the default
      {\tt Homogenize => true}, each vector ends with a $1$.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      vectors T
  SeeAlso
    Triangulation
    (matrix, Triangulation)
    (max, Triangulation)
///

doc ///
  Key
    (matrix, Triangulation)
  Headline
    the matrix whose columns are the points of a triangulation
  Usage
    matrix T
  Inputs
    T:Triangulation
  Outputs
    :Matrix
      whose columns are the points (or vectors) of the configuration
      that $T$ triangulates
  Description
    Text
      Returns the configuration matrix stored in $T$.  By default this is
      the homogenized matrix, with a final row of $1$'s appended; if $T$
      was constructed with {\tt Homogenize => false}, it is the original
      matrix passed to the constructor.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      matrix T
      numRows matrix T == numRows A + 1
  SeeAlso
    Triangulation
    (vectors, Triangulation)
    (max, Triangulation)
    triangulation
///

doc ///
  Key
    (isWellDefined, Triangulation)
  Headline
    test whether the simplices of a triangulation form a valid triangulation
  Usage
    isWellDefined T
  Inputs
    T:Triangulation
  Outputs
    :Boolean
      whether the simplices in {\tt max T} form a valid triangulation of
      the columns of {\tt matrix T}
  Description
    Text
      Defers to @TO "Topcom::topcomIsTriangulation"@ for the
      authoritative check.  A {\tt Triangulation} object is just
      packaging: its construction does not verify that the input simplices
      actually form a triangulation, so use this method to confirm.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      isWellDefined T
  SeeAlso
    isRegularTriangulation
    triangulation
///

doc ///
  Key
    isFine
    (isFine, Triangulation)
    (isFine, Matrix, List)
  Headline
    test whether a triangulation uses every point in the configuration
  Usage
    isFine T
    isFine(A, tri)
  Inputs
    T:Triangulation
    A:Matrix
      whose columns are the points of a configuration
    tri:List
      a triangulation of the columns of $A$
  Outputs
    :Boolean
      whether every column index appears in some maximal simplex of the
      triangulation
  Description
    Text
      The form {\tt isFine(A, tri)} is the same as {\tt isFine triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      A triangulation is {\it fine} if every point of the configuration is
      a vertex of some simplex.  Non-fine triangulations triangulate the
      convex hull but leave one or more points (typically interior or on
      the relative boundary) unused.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      Ts = triangulations(A, Fine => false);
      tally apply(Ts, isFine)
  Caveat
    This function does not check that {\tt tri} is a valid triangulation;
    it only inspects the support.  See
    @TO (isWellDefined, Triangulation)@
    for that.
  SeeAlso
    isStar
    makeFine
    (isWellDefined, Triangulation)
    isRegularTriangulation
///

doc ///
  Key
    isStar
    (isStar, Triangulation)
    (isStar, Matrix, List)
  Headline
    test whether a triangulation is a star with respect to its last point
  Usage
    isStar T
    isStar(A, tri)
  Inputs
    T:Triangulation
    A:Matrix
    tri:List
  Outputs
    :Boolean
      whether every maximal simplex contains the last column index of
      the configuration
  Description
    Text
      The form {\tt isStar(A, tri)} is the same as {\tt isStar triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      A triangulation is a {\it star} (with respect to a distinguished
      point $p$) if every maximal simplex contains $p$ as a vertex.  This
      function uses the convention that $p$ is the {\bf last} column of
      the configuration: $T$ is a star iff every simplex of {\tt max T}
      contains the index {\tt numColumns(matrix T) - 1}.
    Text
      This convention is common when triangulating a reflexive polytope
      with the origin placed last: a fine star triangulation refines the
      polytope into simplices all sharing the origin.
    Example
      A = transpose matrix {{1,1},{-1,1},{-1,-1},{1,-1},{0,0}}
      T = oneTriangulation A
      max T
      isStar T
  Caveat
    This function does not check that {\tt tri} is a valid triangulation
    or that the last column is genuinely interior; it only inspects the
    indices.
  SeeAlso
    isFine
    refinesFaceFan
    starFans
    starTriangulationToFan
    (isWellDefined, Triangulation)
///

doc ///
  Key
    refinesFaceFan
    (refinesFaceFan, Triangulation)
  Headline
    whether a fan refines the face fan of the convex hull of its vectors
  Usage
    refinesFaceFan T
  Inputs
    T:Triangulation
      of a vector configuration $A$ (for example a complete simplicial fan),
      with the origin in the interior of the convex hull of the columns of $A$
  Outputs
    :Boolean
      whether the vectors of each maximal cone of $T$ lie on a common facet
      of the convex hull of the columns of $A$
  Description
    Text
      Let $P$ be the convex hull of the columns of $A$, with the origin in
      its interior.  The face fan of $P$ is the fan of cones over the faces
      of $P$.  A triangulation $T$ of $A$ refines it exactly when $T$ is the
      fan of a star triangulation of the point configuration $A \cup \{0\}$
      (every simplex containing the origin): the cones of $T$ are the cones
      over the boundary simplices of that star triangulation.
    Text
      For example, take the square with corners $(\pm 1, \pm 1)$ and the two
      edge midpoints $(1,0)$ and $(0,1)$.  The first fan below uses every
      ray, and each cone lies on an edge of the square.  The second fan has
      the cone spanned by $(1,0)$ and $(0,1)$, which lie on different edges.
    Example
      A = transpose matrix {{1,1},{-1,1},{-1,-1},{1,-1},{1,0},{0,1}}
      T1 = triangulation(A, {{0,4},{0,5},{1,5},{1,2},{2,3},{3,4}})
      T2 = triangulation(A, {{4,5},{1,5},{1,2},{2,3},{3,4}})
      assert(isWellDefined T1 and isWellDefined T2)
      refinesFaceFan T1
      refinesFaceFan T2
    Text
      A star fan (see @TO starFans@) always refines the face fan.
    Example
      refinesFaceFan oneStarFan A
  Caveat
    This function does not check that $T$ is a triangulation; see
    @TO (isWellDefined, Triangulation)@.  It is an error if the origin is
    not in the interior of the convex hull of the vectors, which is always
    the case for a triangulation of a point set.
  SeeAlso
    isStar
    starFans
    simplicialFans
    triangulation
///

doc ///
  Key
    regularTriangulationWeights
    (regularTriangulationWeights, Triangulation)
    (regularTriangulationWeights, Matrix, List)
    [regularTriangulationWeights, Strategy]
  Headline
    height vector inducing a regular triangulation, if one exists
  Usage
    regularTriangulationWeights T
    regularTriangulationWeights(A, tri)
  Inputs
    T:Triangulation
    A:Matrix
    tri:List
    Strategy => Symbol
      either {\tt Engine} (a linear program in Macaulay2, with an exactly
      checked answer; see below) or {\tt Topcom} (topcom's {\tt checkregularity}, run as a
      separate process, much slower)
  Outputs
    :List
      one height per column of the configuration, whose lower envelope
      yields the triangulation (integers with {\tt Strategy => Engine},
      rationals with {\tt Strategy => Topcom}); or @TO null@ if the
      triangulation is not regular
  Description
    Text
      The form {\tt regularTriangulationWeights(A, tri)} is the same as {\tt regularTriangulationWeights triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      A triangulation is regular iff there is a height vector such that
      lifting each point to that height and taking the lower facets of
      the resulting upper hull recovers exactly the maximal simplices of
      the triangulation.
    Text
      With {\tt Strategy => Engine}: as in @TO isRegularTriangulation@, a
      height vector inducing $T$ is found and checked exactly.  Heights are
      determined only up to adding a linear function of the columns (and
      up to a positive multiple), so we return a normal form: the integer
      height vector with gcd 1 that is orthogonal to the row space of the
      configuration matrix.  It depends only on the regular triangulation
      and the point found, not on how it was computed, so heights of
      different triangulations of the same configuration are directly
      comparable.  If the linear program fails numerically, a warning is
      printed and topcom is used instead.
      With {\tt Strategy => Topcom}, this is
      @TO "Topcom::topcomRegularTriangulationWeights"@.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      regularTriangulationWeights T
      isRegularTriangulation T
    Text
      For a non-regular triangulation, the function returns @TO null@:
    Example
      tri = {{0,1,2}, {1,3,5}, {2,3,4}, {0,1,5},
             {0,2,4}, {3,4,5}, {1,2,3}}
      Tnr = triangulation(A, tri)
      isRegularTriangulation Tnr
      regularTriangulationWeights Tnr
  SeeAlso
    isRegularTriangulation
    secondaryCone
    galeDual
    "Topcom::topcomRegularTriangulationWeights"
///

doc ///
  Key
    triangulations
    (triangulations, Matrix)
    [triangulations, Homogenize]
    [triangulations, Fine]
    [triangulations, RegularOnly]
    [triangulations, ConnectedToRegular]
    [triangulations, Limit]
  Headline
    all triangulations of a point set or vector configuration
  Usage
    triangulations A
    triangulations(A, Homogenize => false, Fine => false, RegularOnly => false)
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are the points (or vectors)
    Homogenize => Boolean
      {\tt true}: the columns are points; {\tt false}: they
      are vectors (a vector configuration; the triangulations are then
      simplicial fans when the vectors span $\RR^d$ positively)
    Fine => Boolean
      if {\tt true}, only fine triangulations (using every
      column)
    RegularOnly => Boolean
      if {\tt true}, only regular triangulations (for a
      complete fan: the projective fans)
    ConnectedToRegular => Boolean
      if {\tt null}, the method is chosen automatically (see below);
      {\tt true} forces topcom's search from a regular triangulation, which
      finds only triangulations connected to it by flips; {\tt false} forces
      the enumeration of all triangulations
    Limit => ZZ
      if given, at most this many triangulations are returned, found by a
      flip walk (see below)
  Outputs
    :List
      of @TO Triangulation@s: all triangulations of the columns of $A$ with
      the requested properties
  Description
    Text
      By default this returns the fine regular triangulations.  To get
      every triangulation, regular or not, fine or not, give
      {\tt Fine => false, RegularOnly => false}.  The options say which
      triangulations are wanted; the answer always contains all of them.
      The method is chosen so that the answer is complete:
      with {\tt RegularOnly => false}, topcom enumerates all triangulations
      (also those not connected by flips to a regular one); with
      {\tt RegularOnly => true}, for a point set, topcom searches from a
      regular triangulation through regular flips, which reaches all regular
      (and all fine regular) triangulations; for a vector configuration,
      topcom enumerates all triangulations and the regular ones are kept,
      using @TO isRegularTriangulation@.
    Text
      With {\tt Limit => n}, topcom is not used for the enumeration.
      Instead, starting from @TO oneTriangulation@, a breadth-first search
      through flips visits the triangulations with the requested properties,
      and stops after $n$ of them.
      Which ones are returned depends on the starting triangulation.  If
      fewer than $n$ are found, the answer is complete when
      {\tt RegularOnly => true} (the regular triangulations are connected by
      flips between regular ones, and the fine regular ones by flips between
      fine regular ones); otherwise it consists of those connected to the
      starting triangulation by flips (by support-preserving flips, if
      {\tt Fine => true}).
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      #triangulations(A, Limit => 3)
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      #triangulations A
      #triangulations(A, Fine => false)
      #triangulations(A, Fine => false, RegularOnly => false)
    Text
      The simplicial fans with rays among 7 given vectors in $\RR^4$:
    Example
      F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
      fans = triangulations(F, Homogenize => false);
      #fans
      first fans
  Caveat
    The number of triangulations grows very quickly.  An empty list means
    that the columns do not span, or that {\tt Fine => true} (the default)
    and no fine triangulation exists, which happens exactly when a column is zero
    or two columns are positive multiples of each other (for a point set: a
    repeated point).  Otherwise a (fine) regular triangulation always exists;
    if topcom returns none, a warning is printed and topcom is called again.
  SeeAlso
    oneTriangulation
    randomTriangulation
    simplicialFans
    starFans
    flipGraph
    isRegularTriangulation
    isFine
    triangulation
///

doc ///
  Key
    oneTriangulation
    (oneTriangulation, Matrix)
    [oneTriangulation, Homogenize]
    [oneTriangulation, Fine]
  Headline
    one regular triangulation of a point set or vector configuration
  Usage
    oneTriangulation A
    oneTriangulation(A, Homogenize => false, Fine => false)
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are the points (or vectors)
    Homogenize => Boolean
      {\tt true}: the columns are points; {\tt false}: they
      are vectors
    Fine => Boolean
      if {\tt true}, the triangulation uses every column
  Outputs
    :Triangulation
      a regular triangulation of the columns of $A$ (fine, unless
      {\tt Fine => false}), or @TO null@ if there is none
  Description
    Text
      The answer is computed without enumerating triangulations.  First a
      regular triangulation is found from heights (see
      @TO "Triangulations :: regularTriangulation(Matrix,List)"@): for a point
      set, the heights $|p|^2$ (@TO delaunayWeights@), which give a fine
      triangulation; for a pointed vector configuration, the same after
      scaling the vectors to lie on a hyperplane; for a totally cyclic
      vector configuration (the origin in the interior of the convex hull),
      the star fan given by the heights $|v|^2$ (see @TO regularStarFan@),
      which uses every column on the boundary of the convex hull.  Then, if
      {\tt Fine => true} (the default), each unused column $v$ is added by a
      stellar subdivision: each cone containing $v$ is replaced by the cones
      over $v$ and its facets not containing $v$.  This keeps the
      triangulation regular.
    Text
      If the columns span, a triangulation exists, and a fine one exists
      unless a column is zero or two columns are positive multiples of each
      other (for a point set: a repeated point).
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      isWellDefined T and isRegularTriangulation T and isFine T
    Text
      A complete fan, using all the vertices of a cube and the center of
      one face:
    Example
      C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0}}
      T = oneTriangulation(C, Homogenize => false)
      isWellDefined T and isRegularTriangulation T and isFine T
  Caveat
    For a vector configuration that is neither pointed nor totally cyclic
    (its cone contains a line, but is not everything), all regular
    triangulations are computed first, which can be slow.
  SeeAlso
    triangulations
    randomTriangulation
    oneSimplicialFan
    oneStarFan
    makeFine
    isRegularTriangulation
    isFine
    triangulation
///

doc ///
  Key
    simplicialFans
    (simplicialFans, Matrix)
    [simplicialFans, Fine]
    [simplicialFans, RegularOnly]
    [simplicialFans, ConnectedToRegular]
    [simplicialFans, Limit]
  Headline
    the simplicial fans with rays among given vectors
  Usage
    simplicialFans A
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are the vectors
    Fine => Boolean
      if {\tt true}, only fans using every column as a ray
    RegularOnly => Boolean
      if {\tt true}, only regular fans (for a complete fan:
      the projective fans)
    ConnectedToRegular => Boolean
      see @TO triangulations@
    Limit => ZZ
      if given, at most this many fans, found by a flip walk; see
      @TO triangulations@
  Outputs
    :List
      of all such fans, as @TO Triangulation@s of the vector configuration $A$
  Description
    Text
      These are the triangulations of the vector configuration $A$:
      {\tt simplicialFans A} is
      {\tt triangulations(A, Homogenize => false)}, with the same options.
      When the origin is in the interior of the convex hull of the columns,
      the fans are complete.
    Example
      F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
      #simplicialFans F
      #simplicialFans(F, Fine => false, RegularOnly => false)
  SeeAlso
    oneSimplicialFan
    randomSimplicialFan
    triangulations
    starFans
    refinesFaceFan
///

doc ///
  Key
    oneSimplicialFan
    (oneSimplicialFan, Matrix)
    [oneSimplicialFan, Fine]
  Headline
    one regular simplicial fan with rays among given vectors
  Usage
    oneSimplicialFan A
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are the vectors
    Fine => Boolean
      if {\tt true}, the fan uses every column as a ray
  Outputs
    :Triangulation
      a regular fan, as a triangulation of the vector configuration $A$, or
      @TO null@ if there is none
  Description
    Text
      This is {\tt oneTriangulation(A, Homogenize => false)}: see
      @TO oneTriangulation@ for how it is computed.  The answer is always
      regular.
    Example
      F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
      T = oneSimplicialFan F
      isWellDefined T and isRegularTriangulation T and isFine T
  SeeAlso
    simplicialFans
    randomSimplicialFan
    oneTriangulation
    oneStarFan
///

doc ///
  Key
    starFans
    (starFans, Matrix)
    [starFans, Fine]
    [starFans, RegularOnly]
    [starFans, Limit]
  Headline
    the star fans on given vectors: the fans of the star triangulations
  Usage
    starFans A
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are nonzero points, with the
      origin in the interior of their convex hull
    Fine => Boolean
      if {\tt true}, only star fans using every column as a ray
    RegularOnly => Boolean
      if {\tt true}, only regular star fans
    Limit => ZZ
      if given, at most this many star fans, found by a flip walk (see below)
  Outputs
    :List
      of all such star fans, as @TO Triangulation@s of the vector
      configuration $A$
  Description
    Text
      A star triangulation of the point set $A \cup \{0\}$ is one in which
      every simplex contains the origin.  Its star fan is the fan of cones
      over its boundary simplices: the origin is dropped, and the indices
      are the column indices of $A$.  The star fans are exactly the
      simplicial fans on $A$ (the triangulations of $A$ as vectors) that
      refine the face fan of the convex hull, see @TO refinesFaceFan@.  A
      star fan is fine, or regular, exactly when its star triangulation is.
      For the lattice points (other than the origin) of a reflexive
      polytope, the fine regular star fans are the fans of the FRSTs (fine
      regular star triangulations).
    Text
      With {\tt RegularOnly => true} (the default), or if {\tt Limit} is
      given, {\tt starFans} walks from
      {\tt oneStarFan A} along flips (see @TO flipNeighbors@), keeping
      only the star fans with the required properties.  The
      regular star fans are connected by flips through regular
      star fans, so without a {\tt Limit} the walk finds all of
      them.  (Non-regular ones need not be connected to the start in this
      way, so with {\tt RegularOnly => false} and a {\tt Limit} the walk
      may miss some.)  With {\tt RegularOnly => false} and no {\tt Limit}, it
      triangulates the point set $A \cup \{0\}$ (see @TO triangulations@)
      and keeps the star triangulations; this can take much longer, since
      the star triangulations are often a small part of all triangulations.
    Text
      A column in the interior of the convex hull is in no star fan, so
      with {\tt Fine => true} the answer is then empty.
    Example
      C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
      #starFans C
      #starFans(C, RegularOnly => false)
  Caveat
    It is an error if the origin is not in the interior of the convex hull
    of the columns, or if a column is zero (the origin is added by the
    function).
  SeeAlso
    oneStarFan
    randomStarFan
    refinesFaceFan
    isStar
    starFanToTriangulation
    simplicialFans
    triangulations
///

doc ///
  Key
    oneStarFan
    (oneStarFan, Matrix)
    [oneStarFan, Fine]
  Headline
    one regular star fan on given vectors
  Usage
    oneStarFan A
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are nonzero points, with the
      origin in the interior of their convex hull
    Fine => Boolean
      if {\tt true}, the star fan uses every column as a ray
  Outputs
    :Triangulation
      a regular star fan, as a triangulation of the vector configuration
      $A$, or @TO null@ if there is none
  Description
    Text
      See @TO starFans@ for what a star fan is.  {\tt oneStarFan A} is
      the regular star fan given by the heights $|v|^2$, that is,
      {\tt regularStarFan(A, delaunayWeights A)} (see @TO regularStarFan@
      and @TO delaunayWeights@).  On each facet of the convex hull these
      heights are a strictly convex function, so every column on the
      boundary of the convex hull is used.  A column in the interior of the
      convex hull is in no star fan: with {\tt Fine => true}, the answer is
      then @TO null@.
    Example
      C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
      T = oneStarFan C
      refinesFaceFan T and isRegularTriangulation T and isFine T
  Caveat
    It is an error if the origin is not in the interior of the convex hull
    of the columns, or if a column is zero.
  SeeAlso
    starFans
    randomStarFan
    starFanToTriangulation
    regularStarFan
    oneSimplicialFan
    oneTriangulation
///

doc ///
  Key
    (regularTriangulation, Matrix, List)
    (regularTriangulation, Matrix, Matrix)
    (regularTriangulation, Matrix)
  Headline
    the regular triangulation of a point set given by heights
  Usage
    regularTriangulation(A, h)
    regularTriangulation A
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are distinct points
    h:List
      of numbers (integers or rational numbers), one height for each
      column; or a @TO Matrix@ with one column for each column of $A$,
      whose rows are height levels
  Outputs
    :Triangulation
      the regular triangulation of the points $A$ given by the heights,
      or @TO null@ if the points lie on a hyperplane
  Description
    Text
      Lift each point (column) of $A$ to its height, and project the lower
      faces of the convex hull of the lifted points back down.  If the
      heights are generic, these faces are simplices, and form the
      regular triangulation given by the heights.  Ties are broken by a
      small perturbation, so that the answer is always a triangulation:
      if $h$ is a matrix, its first row is the height, the second row
      breaks ties of the first, and so on; remaining ties are broken by
      the column index, a column with a smaller index being lifted
      slightly higher.  {\tt regularTriangulation A} uses only the
      column index.
    Example
      A = transpose matrix {{0,0},{2,0},{0,2},{2,2},{1,1}}
      max regularTriangulation A
    Text
      Lifting the center up, it is in no simplex, and the tie between the
      two diagonals is broken by the column index.  A second height level
      lifting the point $(2,0)$ chooses the other diagonal.
    Example
      max regularTriangulation(A, {0,0,0,0,1})
      max regularTriangulation(A, matrix {{0,0,0,0,1},{0,1,0,0,0}})
    Text
      So the triangulation need not be fine.  Heights $|p|^2$ (see
      @TO delaunayWeights@) lift every point onto a paraboloid, so then
      every point is used.
    Example
      isFine regularTriangulation(A, {0,0,0,0,1})
      isFine regularTriangulation(A, delaunayWeights A)
    Text
      Every regular triangulation arises this way: its heights are given by
      @TO regularTriangulationWeights@.
    Example
      T = oneTriangulation A
      regularTriangulation(A, regularTriangulationWeights T) == T
    Text
      The computation is done in the engine, with exact integer
      arithmetic, by an incremental algorithm: the points are inserted one at
      a time.  It is fast even for several hundred points.
    Text
      The function @TO regularTriangulation@ is from the package
      @TO Polyhedra@; this package adds these methods.
  Caveat
    This needs a version of Macaulay2 whose engine has the function
    {\tt rawRegularTriangulation}.
  SeeAlso
    regularSimplicialFan
    regularStarFan
    regularTriangulationWeights
    delaunayWeights
    oneTriangulation
///

doc ///
  Key
    regularSimplicialFan
    (regularSimplicialFan, Matrix, List)
    (regularSimplicialFan, Matrix, Matrix)
    (regularSimplicialFan, Matrix)
  Headline
    the regular simplicial fan of a vector configuration given by heights
  Usage
    regularSimplicialFan(A, h)
    regularSimplicialFan A
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are distinct vectors
    h:List
      of numbers, one height for each column; or a @TO Matrix@ with one
      column for each column of $A$, whose rows are height levels
  Outputs
    :Triangulation
      the regular triangulation of the vector configuration $A$ given by the
      heights, or @TO null@ if the columns do not span, or if the heights
      are not valid
  Description
    Text
      This is the version of @TO "Triangulations :: regularTriangulation(Matrix,List)"@ for
      vectors: lift each vector to its height, and take the cones over the
      lower faces of the cone generated by the lifted vectors and the
      upward direction.  Ties are broken as for
      @TO "Triangulations :: regularTriangulation(Matrix,List)"@.
      The result is a simplicial fan whose support is the cone generated by
      the columns.
    Example
      W = transpose matrix {{1,0},{1,1},{0,1},{-1,-1}}
      max regularSimplicialFan(W, {1,1,1,1})
      max regularSimplicialFan(W, {1,3,1,1})
    Text
      If the cone generated by the columns contains a line, not all heights
      are valid: the lower faces must not include the line.  Then the answer
      is @TO null@.  Here the heights must satisfy
      $h_0 + h_2 + h_3 > 0$ (since $v_0 + v_2 + v_3 = 0$).
    Example
      regularSimplicialFan(W, {-1,-1,-1,-1}) === null
  Caveat
    This needs a version of Macaulay2 whose engine has the function
    {\tt rawRegularTriangulation}.
  SeeAlso
    "Triangulations :: regularTriangulation(Matrix,List)"
    regularStarFan
    oneSimplicialFan
    regularTriangulationWeights
///

doc ///
  Key
    ConeLPComputation
    coneLP
    (coneLP, ZZ)
    (coneLP, Matrix)
    addRows
    (addRows, ConeLPComputation, Matrix)
    deleteRows
    (deleteRows, ConeLPComputation, List)
    rowIds
    (rowIds, ConeLPComputation)
    (matrix, ConeLPComputation)
    (interiorPoint, ConeLPComputation)
  Headline
    a linear program for the interior of a cone, whose inequalities can change
  Usage
    C = coneLP n
    C = coneLP Z
    ids = addRows(C, Z)
    deleteRows(C, ids)
    interiorPoint C
  Inputs
    n:ZZ
      the number of variables
    Z:Matrix
      over $\ZZ$ or $\QQ$, with $n$ columns, whose rows $z$ are added as
      the inequalities $z \cdot x > 0$
    ids:List
      of row ids, as returned by {\tt addRows}
  Outputs
    C:ConeLPComputation
      holding the rows; {\tt coneLP Z} has the rows of $Z$
    ids:List
      {\tt addRows} returns the ids of the new rows
    :List
      {\tt interiorPoint C} returns {\tt \{true, w\}}, {\tt \{false, y\}}
      or {\tt \{null, r\}}, see below
  Description
    Text
      A cone LP decides whether the open cone
      $\{x \in \RR^n : z \cdot x > 0$ for every row $z\}$ is nonempty.  Rows
      can be added and deleted, and each call to {\tt interiorPoint} starts
      from the solution of the previous one.  This is much faster than
      solving from scratch when only a few rows change, as along a walk
      through flips, or in a depth first search that adds and removes
      blocks of rows.
    Text
      {\tt interiorPoint C} returns
    Text
      @UL {
          {TT "{true, w}", ": the cone is nonempty; ", TT "w", " is a list of
              integers with ", TEX "$z \\cdot w > 0$", " for every row ",
              TEX "$z$", " (checked exactly), and gcd 1 (", TT "w = 0",
              " if there are no rows)"},
          {TT "{false, y}", ": the cone is empty; ", TT "y", " is a hash
              table from row ids to positive integers, with ",
              TEX "$\\sum y_i z_i = 0$", " exactly (a certificate, by
              Gordan's theorem)"},
          {TT "{null, r}", ": the linear program's floating point answer
              could not be made exact (this should be rare); ", TT "r",
              " is the engine's answer"}
          }@
    Text
      Each row has an id, which does not change while the row is there, and
      is not used again after it is deleted.  {\tt rowIds C} gives the ids
      of the current rows, in the order of the rows of {\tt matrix C}.
    Example
      C = coneLP 2
      ids = addRows(C, matrix {{1,0}, {0,1}, {1,1}})
      interiorPoint C
      deleteRows(C, {ids#1})
      addRows(C, matrix {{-1,0}})
      interiorPoint C
      rowIds C
      matrix C
    Text
      The linear program maximizes $t$ subject to $z \cdot x - t \ge 0$ for
      every row and $-1 \le x_i \le 1$, in floating point (with GLPK).  When
      $t > 0$, a multiple of $x/t$ is rounded to an integer vector, which
      the engine checks exactly.  When $t = 0$, the certificate is computed
      exactly from the rows on which the dual solution is positive.
  Caveat
    This needs a version of Macaulay2 whose engine has the function
    {\tt rawConeLP}.
  SeeAlso
    (secondaryCone, Triangulation)
    (isRegularTriangulation, Triangulation)
///

doc ///
  Key
    regularStarFan
    (regularStarFan, Matrix, List)
    (regularStarFan, Matrix, Matrix)
    (regularStarFan, Matrix)
    regularStarTriangulation
    (regularStarTriangulation, Matrix, List)
    (regularStarTriangulation, Matrix, Matrix)
    (regularStarTriangulation, Matrix)
  Headline
    the regular star fan, and star triangulation, given by heights
  Usage
    regularStarFan(A, h)
    regularStarTriangulation(A, h)
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are distinct nonzero points, with
      the origin in the interior of their convex hull
    h:List
      of numbers, one height for each column; or a @TO Matrix@ with one
      column for each column of $A$, whose rows are height levels
  Outputs
    :Triangulation
      {\tt regularStarFan}: the regular star fan on $A$ given by the
      heights, a triangulation of the vector configuration $A$;
      {\tt regularStarTriangulation}: the corresponding star triangulation
      of the points $A$ and the origin (the origin is the last column), as
      given by @TO starFanToTriangulation@
  Description
    Text
      See @TO starFans@ for what a star fan is.  The star fan given by the
      heights $h$ consists of, for each facet of the convex hull of $A$,
      the cones over the regular triangulation of the columns in that facet
      given by $h$.  Equivalently, it is the fan of the regular triangulation
      of the points $A$ and the origin, in which the origin is lifted far
      below the other points.  A column in the interior of the convex hull
      is in no cone.  Ties are broken as for
      @TO "Triangulations :: regularTriangulation(Matrix,List)"@.
    Example
      C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0}}
      F = regularStarFan(C, {0,0,0,0,0,0,0,0,1})
      refinesFaceFan F and isRegularTriangulation F
      isFine F
      F = regularStarFan(C, delaunayWeights C)
      isFine F
      T = regularStarTriangulation(C, delaunayWeights C)
      isStar T
      starTriangulationToFan T === F
    Text
      Each regular star fan arises this way, for its heights
      @TO regularTriangulationWeights@.
    Example
      F = oneStarFan C
      regularStarFan(C, regularTriangulationWeights F) == F
    Text
      The computation is one call to the engine: the regular simplicial fan
      of the vectors $A$ with two height levels, first $1$ for every column
      (this gives the cones over the facets of the convex hull), and then
      $h$.
  Caveat
    It is an error if the origin is not in the interior of the convex hull
    of the columns, or if a column is zero.  This needs a version of
    Macaulay2 whose engine has the function {\tt rawRegularTriangulation}.
  SeeAlso
    starFans
    oneStarFan
    starFanToTriangulation
    regularSimplicialFan
    "Triangulations :: regularTriangulation(Matrix,List)"
///

doc ///
  Key
    starFanToTriangulation
    (starFanToTriangulation, Triangulation)
    starTriangulationToFan
    (starTriangulationToFan, Triangulation)
  Headline
    convert between star fans and star triangulations
  Usage
    starFanToTriangulation F
    starTriangulationToFan T
  Inputs
    F:Triangulation
      a star fan on the columns of a matrix $A$: a triangulation of the
      vector configuration $A$ that refines the face fan of the convex hull
      of the columns (see @TO refinesFaceFan@), for example from
      @TO starFans@
    T:Triangulation
      a star triangulation of a point set whose last column is the origin:
      every simplex contains the origin
  Outputs
    :Triangulation
      {\tt starFanToTriangulation F}: the star triangulation of the point
      set $A \cup \{0\}$ whose star fan is $F$, the origin being the last
      column; {\tt starTriangulationToFan T}: the star fan of $T$, on the
      points of $T$ other than the origin
  Description
    Text
      Let the origin be in the interior of the convex hull of the columns of
      $A$.  A star triangulation $T$ of $A \cup \{0\}$ and its star fan $F$
      determine each other: the simplices of $T$ are the cones of $F$ with
      the origin added.  The functions @TO starFans@, @TO oneStarFan@ and
      @TO randomStarFan@ return fans; these two functions convert between
      the two descriptions, for example to compare with the triangulations
      of the point set from @TO triangulations@.
    Example
      C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
      F = oneStarFan C
      T = starFanToTriangulation F
      isWellDefined T and isStar T
      starTriangulationToFan T === F
    Text
      The fine regular star triangulations of the cube and its center
      (the origin is the last column) are those of @TO starFans@:
    Example
      C0 = C | matrix {{0},{0},{0}}
      Ts = select(triangulations C0, isStar);
      #Ts
      Fs = apply(Ts, starTriangulationToFan);
      set(Fs/max) === set((starFans C)/max)
    Text
      The conversions are cheap: no sorting, and no new matrix after the
      first conversion.  The matrix of the point set $A \cup \{0\}$ is
      made once for each matrix $A$, and the two are linked, so that all the
      triangulations obtained from fans on $A$ share one matrix, and
      converting them back gives fans on $A$ itself.  Also, $F$ and $T$ are
      stored with each other, so converting back returns the original
      object (with what has been computed about it).
    Text
      These are errors:
    Text
      @UL {
          {"for both functions: the origin is not in the interior of the convex hull of the columns of $A$, or a column of $A$ is zero;"},
          {"for ", TT "starFanToTriangulation F", ": $F$ is not a fan, or it does not refine the face fan;"},
          {"for ", TT "starTriangulationToFan T", ": $T$ is not a triangulation of a point set, the last column of $T$ is not the origin, or some simplex of $T$ does not contain the origin."}
          }@
    Text
      Neither function checks that its input is a triangulation (see
      @TO (isWellDefined, Triangulation)@).
  Caveat
    Both functions give an error if the origin is not in the interior of
    the convex hull of the columns of $A$, or if a column of $A$ is zero.
    Also, {\tt starFanToTriangulation F} gives an error if $F$ is not a fan,
    or does not refine the face fan.  {\tt starTriangulationToFan T} gives
    an error if $T$ is not a triangulation of a point set, if the last
    column of $T$ is not the origin, or if some simplex of $T$ does not
    contain the origin.  Neither function checks that its input is a triangulation (see
    @TO (isWellDefined, Triangulation)@).
  SeeAlso
    starFans
    isStar
    refinesFaceFan
    triangulation
///

doc ///
  Key
    randomTriangulation
    (randomTriangulation, Triangulation)
    (randomTriangulation, Matrix)
    [randomTriangulation, Steps]
    [randomTriangulation, Fine]
    [randomTriangulation, RegularOnly]
    [randomTriangulation, Homogenize]
    Steps
  Headline
    a random triangulation, by a random walk of flips
  Usage
    randomTriangulation T0
    randomTriangulation A
  Inputs
    T0:Triangulation
      where the walk starts
    A:Matrix
      the walk starts at @TO oneTriangulation@ {\tt A} (with the same
      {\tt Fine} and {\tt Homogenize})
    Steps => ZZ
      the number of steps of the walk, including the steps
      where it stays where it is
    Fine => Boolean
      if {\tt true}, only flips that keep every column used.  {\tt null}
      means {\tt true} for {\tt randomTriangulation A}, and {\tt isFine T0} for
      {\tt randomTriangulation T0}
    RegularOnly => Boolean
      if {\tt true}, the walk stays among regular triangulations.  {\tt null}
      means {\tt true} for {\tt randomTriangulation A}, and whether {\tt T0} is
      regular for {\tt randomTriangulation T0}
    Homogenize => Boolean
      for {\tt randomTriangulation A}: whether the columns of $A$ are points
      ({\tt true}) or vectors ({\tt false}); see @TO triangulation@
  Outputs
    :Triangulation
      where the walk ends, or @TO null@ if there is no starting
      triangulation
  Description
    Text
      At each step, one of the candidate circuits of the current
      triangulation $T$ (see @TO flipCandidates@) is chosen uniformly at
      random.  The walk moves to the triangulation $T_1$ obtained by
      flipping along it if the flip exists, if $T_1$ has the required
      properties (fine, regular), and if a Metropolis test passes;
      otherwise it stays at $T$.
    Text
      The Metropolis test (explained at the end) makes the walk sample
      uniformly: after many steps, every triangulation it can reach is
      (nearly) equally likely.  It can reach every triangulation with the
      required properties that is connected to the start by flips through
      such triangulations; with {\tt RegularOnly => true} that is all of
      them.  How many steps
      are needed for the result to be nearly uniform depends on the
      configuration: for large ones, far more than the default.
    Text
      The choices use @TO random@, so @TO setRandomSeed@ makes the result
      reproducible.
    Example
      setRandomSeed 1;
      A = transpose matrix {{0,0},{1,0},{0,1},{2,0},{0,2},{1,1},{2,1},{1,2}}
      T = randomTriangulation A
      isFine T and isRegularTriangulation T
    Text
      Each call {\tt randomTriangulation A} starts again at
      {\tt oneTriangulation A}, so calling it repeatedly gives walks of
      {\tt Steps} steps from the same start.  On a large configuration,
      these all stay near that start.  To get many random triangulations,
      continue one walk instead: start with {\tt T = randomTriangulation A},
      then repeat {\tt T = randomTriangulation T}.  The first few may still
      be close to the start; after that they are spread over all of them.
      Give any options at each call: by default {\tt Fine} and
      {\tt RegularOnly} come from {\tt T}, so a walk with
      {\tt Fine => false} given only at the start stays among the fine
      triangulations once it reaches one.
    Example
      T = randomTriangulation A;
      Ts = for i from 1 to 20 list (T = randomTriangulation(T, Steps => 10));
      #unique(Ts/max)
      #triangulations A
    Text
      The Metropolis test corrects a bias.  Let $C(T)$ be the number of
      candidate circuits of $T$.  Without the test, the walk would move from
      $T$ to $T_1$ with probability $1/C(T)$, and from $T_1$ back to $T$ with
      probability $1/C(T_1)$; in the long run it would then visit each
      triangulation in proportion to $C(T)$, favoring those with many
      candidate circuits.  The test accepts the move with probability
      $\min(1, C(T)/C(T_1))$ (always if $C(T_1) \le C(T)$), so that both
      directions have the same probability $\min(1/C(T), 1/C(T_1))$.  Then
      after many steps every triangulation the walk can reach is (nearly)
      equally likely.
  Caveat
    The walk does not check the start: with {\tt RegularOnly => true}
    given explicitly, {\tt randomTriangulation T0} stays at a non-regular
    {\tt T0} until it moves to a regular triangulation.
  SeeAlso
    triangulations
    oneTriangulation
    randomSimplicialFan
    randomStarFan
    flipNeighbors
///

doc ///
  Key
    randomSimplicialFan
    (randomSimplicialFan, Matrix)
    (randomSimplicialFan, Triangulation)
    [randomSimplicialFan, Steps]
    [randomSimplicialFan, Fine]
    [randomSimplicialFan, RegularOnly]
  Headline
    a random simplicial fan, by a random walk of flips
  Usage
    randomSimplicialFan A
    randomSimplicialFan T0
  Inputs
    A:Matrix
      the walk starts at @TO oneSimplicialFan@ {\tt A} (with the same
      {\tt Fine})
    T0:Triangulation
      where the walk starts
    Steps => ZZ
      the number of steps of the walk, including the steps
      where it stays where it is; see @TO randomTriangulation@
    Fine => Boolean
      if {\tt true}, the walk stays among fans using every column as a ray.
      {\tt null} means {\tt true} for {\tt randomSimplicialFan A}, and
      {\tt isFine T0} for {\tt randomSimplicialFan T0}
    RegularOnly => Boolean
      if {\tt true}, the walk stays among regular fans.  {\tt null} means {\tt true}
      for {\tt randomSimplicialFan A}, and whether {\tt T0} is regular for
      {\tt randomSimplicialFan T0}
  Outputs
    :Triangulation
      where the walk ends, or @TO null@ if there is no starting fan
  Description
    Text
      This is @TO randomTriangulation@ for the vector configuration $A$:
      {\tt randomSimplicialFan A} is
      {\tt randomTriangulation(A, Homogenize => false)}, and
      {\tt randomSimplicialFan T0} is {\tt randomTriangulation T0}.  See
      @TO randomTriangulation@ for how the walk works.
    Text
      Each call {\tt randomSimplicialFan A} starts again at
      {\tt oneSimplicialFan A}.  To get many random fans, continue one walk:
      start with {\tt T = randomSimplicialFan A}, then repeat
      {\tt T = randomSimplicialFan T}, giving any options at each call
      (see @TO randomTriangulation@).
    Example
      setRandomSeed 1;
      F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
      T = randomSimplicialFan F;
      Ts = for i from 1 to 20 list (T = randomSimplicialFan(T, Steps => 10));
      #unique(Ts/max)
      #simplicialFans F
  SeeAlso
    simplicialFans
    oneSimplicialFan
    randomTriangulation
    randomStarFan
///

doc ///
  Key
    randomStarFan
    (randomStarFan, Matrix)
    (randomStarFan, Triangulation)
    [randomStarFan, Steps]
    [randomStarFan, Fine]
    [randomStarFan, RegularOnly]
  Headline
    a random star fan, by a random walk of flips
  Usage
    randomStarFan A
    randomStarFan T0
  Inputs
    A:Matrix
      over $\ZZ$ or $\QQ$, whose columns are nonzero points, with the
      origin in the interior of their convex hull; the walk starts at
      @TO oneStarFan@ {\tt A} (with the same {\tt Fine})
    T0:Triangulation
      a star fan, where the walk starts
    Steps => ZZ
      the number of steps of the walk, including the steps
      where it stays where it is; see @TO randomTriangulation@
    Fine => Boolean
      if {\tt true}, the walk stays among star fans using every column as a
      ray.  {\tt null} means {\tt true} for {\tt randomStarFan A}, and
      {\tt isFine T0} for {\tt randomStarFan T0}
    RegularOnly => Boolean
      if {\tt true}, the walk stays among regular star fans.  {\tt null}
      means {\tt true} for {\tt randomStarFan A}, and whether {\tt T0} is
      regular for {\tt randomStarFan T0}
  Outputs
    :Triangulation
      where the walk ends, or @TO null@ if there is no starting star fan
  Description
    Text
      The walk is the one of @TO randomTriangulation@, except that it only
      moves to star fans (see @TO starFans@).
      {\tt randomTriangulation T0} would not do this: starting at a star
      fan, it can walk to fans that are not star fans.
    Text
      Each call {\tt randomStarFan A} starts again at {\tt oneStarFan A},
      so calling it repeatedly gives walks of {\tt Steps} steps from the
      same start.  On a large configuration, these all stay near that
      start.  To get many random star fans, continue one walk instead:
      start with {\tt T = randomStarFan A}, then repeat
      {\tt T = randomStarFan T}.  The first few may still be close to the
      start; after that they are spread over all of them.  Give any
      options at each call: by default {\tt Fine} and {\tt RegularOnly}
      come from {\tt T} (see @TO randomTriangulation@).
    Example
      setRandomSeed 1;
      C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
      T = randomStarFan C
      Ts = for i from 1 to 20 list (T = randomStarFan(T, Steps => 10));
      all(Ts, refinesFaceFan)
      #unique(Ts/max)
      #starFans C
  Caveat
    It is an error if the origin is not in the interior of the convex hull
    of the columns, if a column is zero, or if {\tt T0} is not a star fan.
  SeeAlso
    starFans
    oneStarFan
    randomTriangulation
    randomSimplicialFan
    refinesFaceFan
///

doc ///
  Key
    bistellarFlip
    (bistellarFlip, Triangulation, List)
    (bistellarFlip, List, List)
  Headline
    perform a bistellar flip on a triangulation
  Usage
    T' = bistellarFlip(T, c)
    tri' = bistellarFlip(tri, c)
  Inputs
    T:Triangulation
    tri:List
      a triangulation, given as a list of lists of column indices
    c:List
      a pair $\{neg, pos\}$ of disjoint lists of column indices: the signed
      parts of an affine circuit, typically an entry of @TO flipCandidates@
  Outputs
    :Thing
      a @TO Triangulation@ (or, in the {\tt (List, List)} form, a {\tt List})
      obtained from $T$ by flipping along $c$, or @TO null@ if the circuit
      is not flippable in $T$
  Description
    Text
      A circuit on $d{+}1$ points admits two triangulations of its convex hull:
      $T_-$, omitting each vertex listed in {\tt neg}, and $T_+$, omitting each
      vertex listed in {\tt pos}.  Exactly one of these (say $T_-$) sits inside
      $T$, supported on a common link $L$; the bistellar flip replaces
      $L \star T_-$ with $L \star T_+$.
    Text
      If neither side has a common link in $T$ -- for example, the simplices
      of one side appear with mismatched links, or one side is only partially
      present -- the flip is undefined and this returns @TO null@.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      cs = flipCandidates T
    Text
      Many candidate circuits returned by @TO flipCandidates@ are not
      flippable in any given $T$; those return @TO null@.
    Example
      for c in cs list bistellarFlip(T, c)
      c = first select(cs, c -> bistellarFlip(T, c) =!= null)
      T' = bistellarFlip(T, c)
      max T'
      isWellDefined T'
  SeeAlso
    flipCandidates
    wallCircuits
    flipNeighbors
    flipGraph
///

doc ///
  Key
    flipCandidates
    (flipCandidates, Triangulation)
    (flipCandidates, Matrix, List)
  Headline
    candidate affine circuits for bistellar flips of a triangulation
  Usage
    cs = flipCandidates T
    cs = flipCandidates(A, tri)
  Inputs
    T:Triangulation
    A:Matrix
      whose columns are the points of the configuration, either of size
      $d \times n$ (homogenized, with last row all 1's) or $(d{-}1) \times n$
      (which is auto-homogenized internally)
    tri:List
      a triangulation of the columns of $A$
  Outputs
    :List
      of pairs $\{neg, pos\}$ of disjoint column-index lists, the negative
      and positive parts of an affine circuit supported on a $(d{+}1)$-set
      of columns relevant to flipping $T$
  Description
    Text
      The form {\tt flipCandidates(A, tri)} is the same as {\tt flipCandidates triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      Two kinds of $(d{+}1)$-sets are considered:
    Text
      $\bullet$ codim-2 walls of $T$ -- $(d{+}1)$-sets formed as the union
      of two adjacent maximal simplices of $T$.  These support the standard
      "fine" flips that preserve the vertex set.
    Text
      $\bullet$ $\sigma \cup \{v\}$ for each maximal simplex $\sigma$ of $T$
      and each column $v$ not used in $T$.  These are not walls of $T$, but
      they are the supports of bistellar flips that {\it insert} $v$; in
      non-acyclic configurations (e.g., complete simplicial fans) such
      insertion flips can be the only non-fine neighbors of $T$.
    Text
      For each $(d{+}1)$-set $c$, the function returns the signed kernel
      partition of those columns as a pair $\{neg, pos\}$ of column indices.
    Text
      Each returned circuit is a {\bf candidate} input for @TO bistellarFlip@,
      but not all candidates yield a valid flip in $T$; see @TO bistellarFlip@.
      In contrast, @TO "Topcom::orientedCircuits"@ returns {\it all} circuits
      of the underlying point configuration (most of which are not supported
      on walls of $T$), and @TO flipNeighbors@ returns only the circuits
      that are actually flippable in $T$, with the triangulations the flips
      give.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      flipCandidates T
  SeeAlso
    bistellarFlip
    wallCircuits
    flipNeighbors
    "Topcom::orientedCircuits"
///

doc ///
  Key
    wallCircuits
    (wallCircuits, Triangulation)
    (wallCircuits, Matrix, List)
  Headline
    distinct codim-2 wall circuits of a triangulation, with sign convention
  Usage
    wcs = wallCircuits T
    wcs = wallCircuits(A, tri)
  Inputs
    T:Triangulation
    A:Matrix
      whose columns are the points or vectors of the configuration
    tri:List
      a triangulation of the columns of $A$
  Outputs
    :List
      of triples $\{inTri, notInTri, z\}$, one per distinct circuit
      supported on a codim-2 wall of the triangulation
  Description
    Text
      The form {\tt wallCircuits(A, tri)} is the same as {\tt wallCircuits triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      A codim-2 wall of $T$ is given by two adjacent maximal simplices whose intersection
      has dimension one less.  Taking the union of the index sets, this is
      determined by
      a $(d{+}1)$-element subset $c$ of column indices.  The circuit
      supported on $c$ is the integer kernel relation $\sum_{i \in c} z_i A_i = 0$.
      When the
      circuit support is strictly smaller than $d{+}1$ -- which happens when
      one of the wall vertices has $z = 0$ -- the same circuit can appear in
      several different walls; these duplicates are removed so each entry of
      the returned list is a distinct circuit.
    Text
      Each triple $\{inTri, notInTri, z\}$ records:
    Text
      $\bullet$ {\tt inTri}: the support indices with $z_i > 0$.
    Text
      $\bullet$ {\tt notInTri}: the support indices with $z_i < 0$.
    Text
      $\bullet$ {\tt z}: an integer vector of length the number of columns of $A$.
      signed so the
      facet inequality
        $$\sum_{i \in {\tt inTri} \cup {\tt notInTri}} z_i \, w_i \;\ge\; 0$$
      holds for every $w$ that induces the same triangulation $T$.
    Text
      For a {\bf balanced} circuit (both signs present), {\tt inTri} is exactly
      the half whose simplices $c \setminus \{v\}$ appear in $T$.  For a
      {\bf totally cyclic} circuit (e.g. when $0$ lies in the interior of
      $\mathrm{cone}(c)$, as in many complete simplicial fans), $z$ is one-sided:
      {\tt inTri} is the full circuit support and {\tt notInTri} is empty,
      yet the inequality still holds.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      netList wallCircuits T
  SeeAlso
    flipCandidates
    secondaryCone
///

doc ///
  Key
    galeDual
    (galeDual, Matrix)
    (galeDual, Triangulation)
  Headline
    the Gale dual: a matrix whose rows are a basis of the linear relations among the columns
  Usage
    Q = galeDual A
    Q = galeDual T
  Inputs
    A:Matrix
      a $d \times N$ integer configuration matrix
    T:Triangulation
  Outputs
    :Matrix
      an integer matrix of shape $(N - d) \times N$ whose rows are a
      $\mathbb{Z}$-basis of $\ker A$
  Description
    Text
      The matrix $Q$ is computed as {\tt transpose syz A}.  Its columns
      are a Gale dual (Gale transform) of the columns of $A$: the $i$-th
      column of $Q$ is the Gale vector of the $i$-th column of $A$.  In the
      GLSM/Calabi-Yau context, $Q$ is the charge matrix: the rows of $Q$ are the U(1) charges of
      the chiral fields under the gauge symmetries.  Mathematically,
      $Q$ provides explicit coordinates on the quotient
      $\mathbb{R}^N / \mathrm{rowspan}(A)$, which is where the secondary
      cone naturally lives.
    Text
      For $T = $ {\tt triangulation(A, tri)}, {\tt galeDual T} uses
      the stored configuration matrix {\tt matrix T} (which is $A$
      auto-homogenized to one extra row of $1$'s when $A$ was supplied
      as a point set).  It is computed once and stored with that matrix,
      so all triangulations made with the same matrix share the same $Q$
      (and @TO secondaryCone@ writes all their cones in the same
      coordinates).
    Text
      Users who want a reduced basis (for instance, an LLL-reduced one
      with smaller integer entries) can compute it themselves from
      {\tt syz A} and pass it to @TO secondaryCone@ via the
      {\tt GaleDual} option.
    Example
      A = transpose matrix {{0,0},{1,0},{0,1},{1,1}}
      T = triangulation(A, {{0,1,3},{0,2,3}})
      galeDual T
  SeeAlso
    secondaryCone
    "syz"
///

doc ///
  Key
    secondaryCone
    (secondaryCone, Triangulation)
    (secondaryCone, Matrix, List)
    [secondaryCone, GaleDual]
    GaleDual
  Headline
    secondary cone of a triangulation, in charge-lattice coordinates
  Usage
    M = secondaryCone T
    M = secondaryCone(A, tri)
  Inputs
    T:Triangulation
    A:Matrix
      whose columns are the points or vectors of the configuration
    tri:List
      a triangulation of the columns of $A$
    GaleDual => Matrix
      an integer matrix $Q$ whose rows are a basis of $\ker A$, giving the
      coordinates $t = Q w$ in which the cone is written.  {\tt null} means
      @TO galeDual@ {\tt T} (i.e., {\tt transpose syz A}), which is
      computed once per matrix and stored with it: all triangulations made
      with the same matrix (for example those returned by
      @TO triangulations@ or @TO flipGraph@) get the same $Q$, so their
      secondary cones are directly comparable.  Give your own $Q$ to write
      the cones in a basis of your choice (for instance charges used
      elsewhere)
  Outputs
    :Matrix
      an integer matrix $M$ of shape $m \times (N - d)$ where $m$ is the
      number of distinct codim-2 wall circuits and $N - d$ is the number
      of rows of the charge matrix; the secondary cone is
      $\{t \in \mathbb{Q}^{N-d} : M t \ge 0\}$
  Description
    Text
      The form {\tt secondaryCone(A, tri)} is the same as {\tt secondaryCone triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      Working modulo the lineality space.  In ambient $\mathbb{R}^N$, every
      weight vector $w$ inducing the triangulation $T$ yields the same
      regular subdivision when shifted by an element of $\mathrm{rowspan}(A)$
      (linear/affine functions of the configuration), so the secondary
      cone has lineality of dimension $\mathrm{rank}(A)$.  Quotienting by
      this lineality via $t = Q w$ -- where $Q$ is the charge matrix --
      produces a pointed cone in $\mathbb{R}^{N-d}$, the natural home of
      the secondary cone (and, in due course, the secondary fan).
    Text
      Each row of $M$ comes from one wall circuit $z$ of $T$ (see
      @TO wallCircuits@): $z$ lies in the row space of $Q$, and the unique
      $z'$ with $z = z' Q$ is the reduced inequality, since
      $z \cdot w = z' \cdot (Q w)$.  The rows of $M$ are these $z'$.  They
      are integers when the rows of $Q$ are a basis of the lattice of
      relations (as for @TO galeDual@); otherwise each row is scaled
      by a positive integer, which does not change the cone.
    Text
      The triangulation is regular iff this cone has nonempty interior in
      $\mathbb{R}^{N-d}$, which can be tested with
      {\tt interiorPoint coneLP secondaryCone T} (see @TO coneLP@ and
      @TO isRegularTriangulation@).
    Text
      To recover a weight vector $w \in \mathbb{R}^N$ from an interior
      point $t$ of the reduced cone, lift via any $w$ with $Q w = t$
      (for instance $w = \mathrm{solve}(Q, t)$).  Any such $w$ induces
      the triangulation; different lifts differ by an element of the
      lineality and produce the same triangulation.
    Example
      A = transpose matrix {{0,0},{1,0},{0,1},{1,1}}
      T1 = triangulation(A, {{0,1,3},{0,2,3}})
      T2 = triangulation(A, {{0,1,2},{1,2,3}})
      secondaryCone T1
      secondaryCone T2
    Text
      A vector configuration: 8 corners of a 3-cube, treated as a $4 \times 8$
      vector configuration (homogenized by hand with a row of $1$'s).  The
      reduced cone lives in $\mathbb{R}^{8-4} = \mathbb{R}^4$.
    Example
      V = transpose matrix {{1,1,1,1},{0,1,1,1},{1,0,1,1},{1,1,0,1},{0,0,1,1},{0,1,0,1},{1,0,0,1},{0,0,0,1}}
      Tv = triangulation(V, {{0,1,2,3},{1,2,3,4},{1,3,4,5},{2,3,4,6},{3,4,5,6},{4,5,6,7}})
      M = secondaryCone Tv
      Q = galeDual Tv
      M * Q * (transpose matrix {regularTriangulationWeights Tv})
  SeeAlso
    galeDual
    wallCircuits
    isRegularTriangulation
    regularTriangulationWeights
///

doc ///
  Key
    flipNeighbors
    (flipNeighbors, Triangulation)
    [flipNeighbors, Fine]
  Headline
    triangulations adjacent to a given one in the bistellar-flip graph
  Usage
    flipNeighbors T
  Inputs
    T:Triangulation
    Fine => Boolean
      if true, only flips that preserve the support of $T$ are
      considered; if false, support-changing flips are also returned
  Outputs
    :List
      of pairs $\{c, T'\}$, one per neighbor: $c$ is the affine circuit
      of the flip and $T'$ is the resulting @TO Triangulation@
  Description
    Text
      Two triangulations are neighbors if they differ by a single bistellar
      flip.  With the default {\tt Fine => true}, the support of $T$ is
      preserved: a fine triangulation has only fine neighbors.  With
      {\tt Fine => false}, flips that drop a vertex from the support
      (or, less commonly, add one) are also considered.
    Text
      This is the building block used by @TO flipGraph@ and
      @TO secondaryFan@ to walk the bistellar-flip graph.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      ns = flipNeighbors T
      #ns
      first ns
    Text
      With {\tt Fine => false}, support-changing flips are included:
    Example
      #flipNeighbors(T, Fine => false)
  SeeAlso
    bistellarFlip
    flipCandidates
    flipGraph
    triangulations
    randomTriangulation
///

doc ///
  Key
    flipGraph
    (flipGraph, Triangulation)
    (flipGraph, Matrix)
    (flipGraph, Matrix, List)
    [flipGraph, Limit]
    [flipGraph, RegularOnly]
    [flipGraph, Fine]
    [flipGraph, Homogenize]
    [flipGraph, Strategy]
  Headline
    bistellar-flip graph of a point or vector configuration
  Usage
    G = flipGraph T
    G = flipGraph A
    G = flipGraph(A, tri)
  Inputs
    T:Triangulation
    A:Matrix
      whose columns are the points (or vectors) to triangulate
    tri:List
      a triangulation of the columns of $A$
    Limit => ZZ
      stop after this many triangulations have been visited
    RegularOnly => Boolean
      restrict the graph to regular triangulations
    Fine => Boolean
      if true, restrict to support-preserving flips
    Homogenize => Boolean
      For {\tt flipGraph A}: whether the columns of $A$ are points
      ({\tt true}) or vectors ({\tt false}); {\tt null} means
      {\tt true}.  For {\tt flipGraph(A, tri)}: the size of the simplices in
      {\tt tri} decides, and an explicit value must agree with it, as in
      @TO triangulation@.  Not used by {\tt flipGraph T}.
    Strategy => Symbol
      the regularity test used with {\tt RegularOnly => true}: {\tt Engine}
      or {\tt Topcom}; see @TO isRegularTriangulation@
  Outputs
    G:HashTable
      with keys @TT "Triangulations"@ and @TT "Edges"@: @TT "G.Triangulations"@
      is the list of @TO Triangulation@'s reached, and @TT "G.Edges"@ is a
      list of triples $(i, j, c)$ with $i < j$, where $i$ and $j$ index into
      @TT "G.Triangulations"@ and $c$ is the affine circuit of the flip
      between them
  Description
    Text
      The form {\tt flipGraph(A, tri)} is the same as {\tt flipGraph triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      Performs a breadth-first search over the bistellar-flip graph starting
      at $T$ (or at a regular fine triangulation of $A$ if no triangulation
      is given), recording both the triangulations reached and the edges
      between them.  Each undirected edge is recorded once, when discovered
      from its lower-indexed endpoint.
    Text
      It walks the flip graph as @TO triangulations@ with a {\tt Limit}
      does, but also records the edges.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      G = flipGraph T
      #G.Triangulations
      #G.Edges
      first G.Edges
  Caveat
    This function is written in the Macaulay2 language, and is much slower
    than @TO triangulations@ without a {\tt Limit}, which uses topcom.  It
    does, however, give the edges of the flip graph, and it accepts a
    {\tt Limit} for incremental exploration.
  SeeAlso
    flipNeighbors
    bistellarFlip
    triangulations
    randomTriangulation
    secondaryFan
///

doc ///
  Key
    secondaryFan
    (secondaryFan, Triangulation)
    (secondaryFan, Matrix)
    [secondaryFan, Fine]
    [secondaryFan, Limit]
    [secondaryFan, GaleDual]
    [secondaryFan, Strategy]
    [secondaryFan, Homogenize]
    Cones
  Headline
    secondary fan of a point or vector configuration, as flip graph + cones
  Usage
    F = secondaryFan T
    F = secondaryFan A
  Inputs
    T:Triangulation
      a regular triangulation (fine, if {\tt Fine => true}); the search over
      bistellar flips starts here
    A:Matrix
      a configuration matrix; the search starts at
      {\tt oneTriangulation(A, Homogenize => h, Fine => f)}, where h and f are
      the values of the options {\tt Homogenize} and {\tt Fine}
    Fine => Boolean
      if false, all regular triangulations are enumerated,
      giving the whole secondary fan.  If true, only flips that keep the
      set of used points are taken, so if the starting triangulation is
      fine, the result consists
      of the fine regular triangulations: the part of the secondary fan
      where every point is used
    Limit => ZZ
      maximum number of triangulations to enumerate
    GaleDual => Matrix
      shared charge matrix $Q$ (rows a basis of $\ker A$); {\tt null} means
      {\tt galeDual T}.  Every cone in the result is expressed in
      this Q's coordinates, so cones are directly comparable.  Give your
      own $Q$ to write the cones in a basis of your choice.
    Strategy => Symbol
      the regularity test used for each triangulation found: {\tt Engine}
      or {\tt Topcom}; see @TO isRegularTriangulation@
    Homogenize => Boolean
      only for a matrix A: if true, the columns of A are points
      (a row of 1's is added to A); if false, they are vectors, and the result
      is the secondary fan of the vector configuration, e.g. of the simplicial
      fans with these rays
  Outputs
    F:HashTable
      with keys {\tt Triangulations}, {\tt Edges}, {\tt Cones},
      {\tt GaleDual}: see Description
  Description
    Text
      The secondary fan of a configuration $A$ (its columns are points, or
      vectors) has one maximal cone for each regular triangulation of $A$:
      the set of height vectors that induce it (see @TO secondaryCone@).  Two
      maximal cones share a facet exactly when their triangulations differ by
      one bistellar flip.  Regular subdivisions that are not triangulations
      give the lower-dimensional cones; they are not computed.

      This function walks over bistellar flips, starting at a regular
      triangulation and passing only through regular ones, and computes the
      cone of each triangulation found, all in the coordinates of one Gale
      dual $Q$ (see @TO galeDual@).  The cones cover the support of the secondary fan: the whole
      space for a point set, and the pointed cone spanned by the columns of
      $Q$ for a complete fan (vectors whose positive span is the whole space).
      With {\tt Fine => true}, only the cones of the fine regular
      triangulations are found; the closure of their union is a convex cone,
      in general smaller than the support.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      F = secondaryFan A
      # F.Triangulations
      # F.Edges
      F.GaleDual
      first F.Cones
      # (secondaryFan(A, Fine => true)).Triangulations
    Text
      For a vector configuration, such as the rays of a complete fan, use
      {\tt Homogenize => false}.  The 6 rays of this complete fan in the
      plane have 18 regular triangulations (simplicial fans whose rays are
      among them), and only one of them uses all 6 rays.
    Example
      H = transpose matrix {{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}}
      F = secondaryFan(H, Homogenize => false);
      # F.Triangulations
      # (secondaryFan(H, Homogenize => false, Fine => true)).Triangulations
    Text
      The returned hash table has four entries.

      $\bullet$ {\tt Triangulations}: the list of the regular triangulations
      found.

      $\bullet$ {\tt Edges}: a list of triples {\tt (i, j, circuit)}, one for
      each bistellar flip between them, as in @TO flipGraph@.

      $\bullet$ {\tt Cones}: a list of integer matrices, one for each
      triangulation.  The closed cone of the $i$-th triangulation is the set of
      $t$ with {\tt (F.Cones#i) * t} $\ge 0$, where $t = Q w$ for a height
      vector $w$ (one entry per column of $A$).

      $\bullet$ {\tt GaleDual}: the integer matrix $Q$ used for all the
      cones; {\tt solve(Q, t)} gives a height vector $w$ with $Q w = t$.
  Caveat
    The rows of each cone matrix may include redundant inequalities (see
    @TO secondaryCone@).  The number of regular triangulations grows
    quickly; pass {\tt Limit => N} to bound the search on large examples.
  SeeAlso
    flipGraph
    secondaryCone
    galeDual
    isRegularTriangulation
    "Topcom::topcomIsRegularTriangulation"
///

doc ///
  Key
    volumeVector
    (volumeVector, Triangulation)
    (volumeVector, Matrix, List)
    gkzVector
  Headline
    the GKZ vector (per-vertex/per-ray volume sum) of a triangulation
  Usage
    volumeVector T
    volumeVector(A, tri)
    gkzVector T
    gkzVector(A, tri)
  Inputs
    T:Triangulation
    A:Matrix
      whose columns are the points or vectors of the configuration
    tri:List
      a triangulation of the columns of $A$
  Outputs
    :List
      whose $i$-th entry is the sum of $|\det A_t| / d!$ over all
      maximal simplices $t$ of {\tt tri} containing column $i$
  Description
    Text
      The form {\tt volumeVector(A, tri)} is the same as {\tt volumeVector triangulation(A, tri)}:
      the size of the simplices in {\tt tri} decides whether $A$ is a point
      set or a vector configuration (see @TO triangulation@).
    Text
      For each maximal simplex $t$, the function computes
      $|\det A_t| / d!$.  The output's $i$-th entry is the sum of these
      values over all $t$ containing $i$.  This is the {\bf GKZ vector}
      (or {\it volume vector}) of the triangulation; the two names
      {\tt volumeVector} and {\tt gkzVector} are aliases for the same
      method.
    Text
      The geometric reading of $|\det A_t|/d!$ depends on whether $A$
      is a point or vector configuration:
    Text
      @UL {
          {BOLD "Point configuration", " (homogenized matrix, last
            row of $1$'s; e.g. a Triangulation built with the default
            ", TT "Homogenize => true", "): ", TT "|det A_t|/d!", " is
            the $d$-dimensional volume of the simplex with vertices
            the columns of ", TT "A_t", "; the result is the GKZ
            vector in the polytope / secondary-fan sense."},
          {BOLD "Vector configuration", " (e.g. a Triangulation built
            with ", TT "Homogenize => false", ", whose columns span
            the rays of a simplicial fan): ", TT "|det A_t|/d!", " is
            the normalized lattice volume of the cone, equivalently
            the index of the sublattice generated by the rays in ",
            TT "A_t", "; the result is the per-ray sum of cone
            indices."}
          }@
    Text
      If $A$ has fewer rows than $d{+}1$ where $d{+}1 =
      |t|$ for any simplex $t \in {\tt tri}$, $A$ is auto-homogenized
      with a final row of $1$'s before the determinant is taken.
    Text
      Example: a fine regular triangulation of a planar point set,
      regarded as a point configuration:
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      volumeVector T
    Text
      Example: the rays of the fan of $\mathbb{P}^1 \times \mathbb{P}^1$,
      as a vector configuration:
    Example
      B = matrix{{1,0,-1,0},{0,1,0,-1}}
      TB = triangulation(B, {{0,1},{1,2},{2,3},{0,3}}, Homogenize => false)
      gkzVector TB
  SeeAlso
    Triangulation
    triangulation
///

doc ///
  Key
    delaunayWeights
    (delaunayWeights, Matrix)
  Headline
    squared-norm weights inducing the Delaunay subdivision of a point set
  Usage
    w = delaunayWeights A
  Inputs
    A:Matrix
      whose columns are points in $\mathbb{R}^d$
  Outputs
    w:Matrix
      a $1 \times n$ matrix whose $i$-th entry is $\|v_i\|^2$, the
      squared Euclidean norm of the $i$-th column of $A$
  Description
    Text
      Returns the standard weight vector for the @TO delaunaySubdivision@
      of a point set: the $i$-th entry is $\|v_i\|^2$, the squared
      Euclidean norm of the $i$-th column of $A$.  Lifting each point
      $v_i$ to $(v_i, \|v_i\|^2) \in \mathbb{R}^{d+1}$ and projecting
      the lower faces of the resulting convex hull back to
      $\mathbb{R}^d$ yields the Delaunay subdivision
      (@TO delaunaySubdivision@).  Since every lifted point is a vertex of
      the lower hull, the regular triangulation given by these heights is
      fine: {\tt regularTriangulation(A, delaunayWeights A)} (see
      @TO "Triangulations :: regularTriangulation(Matrix,List)"@) is a fast
      way to get a fine regular triangulation.
    Example
      A = transpose matrix {{0,0},{1,0},{2,0},{0,1},{1,1},{2,1}}
      delaunayWeights A
  Caveat
    Delaunay is intrinsically a Euclidean concept on a point set, so
    this function is meaningful only for point configurations -- not
    for vector configurations.  No input-shape check is performed.
  SeeAlso
    delaunaySubdivision
    "Triangulations :: regularTriangulation(Matrix,List)"
    regularStarFan
///

doc ///
  Key
    delaunaySubdivision
    (delaunaySubdivision, Matrix)
  Headline
    the Delaunay subdivision of a point set
  Usage
    delaunaySubdivision A
  Inputs
    A:Matrix
      whose columns are points in $\mathbb{R}^d$
  Outputs
    :List
      of lists of column indices: the maximal cells of the Delaunay
      subdivision of the columns of $A$
  Description
    Text
      The {\bf Delaunay subdivision} of a finite point set
      $P \subset \mathbb{R}^d$ is the polyhedral subdivision of the
      convex hull of $P$ characterized by the {\it empty-sphere
      property}: a $d$-simplex with vertices in $P$ is a maximal cell
      iff the open ball circumscribed about it contains no point of
      $P$ in its interior.  Equivalently, it is the projection of the
      lower faces of the {\it lifted paraboloid} -- the convex hull of
      the points $(v_i, \|v_i\|^2) \in \mathbb{R}^{d+1}$.  When the
      points are in general position (no $d{+}2$ of them cospherical),
      the Delaunay subdivision is a triangulation; otherwise some
      cells may be non-simplicial.  It is dual to the Voronoi diagram
      of $P$ and is widely used in computational geometry, mesh
      generation, and interpolation.
    Text
      The cells are computed from the regular triangulation given by the
      heights @TO delaunayWeights@, which refines the Delaunay subdivision
      (see @TO "Triangulations :: regularTriangulation(Matrix,List)"@): the
      cell containing a simplex consists of the points whose lifts lie on
      the hyperplane through the lifts of its vertices.
    Example
      A = transpose matrix {{0,0},{1,0},{0,1},{1,1}}
      delaunaySubdivision A
  Caveat
    Like @TO delaunayWeights@, this function is meaningful only for
    point configurations, not vector configurations.  It returns
    @TO null@ if the points lie on a hyperplane.
  SeeAlso
    delaunayWeights
    "Triangulations :: regularTriangulation(Matrix,List)"
    "Polyhedra::regularSubdivision"
///

doc ///
  Key
    Chirotope
  Headline
    the chirotope (oriented matroid) of a point or vector configuration
  Description
    Text
      A {\tt Chirotope} packages the chirotope of a configuration: for
      each $d$-subset $S$ of the columns, the sign of $\det A_S$, stored
      as a topcom-format string.  Two configurations have the same
      chirotope iff they have the same oriented matroid -- in particular,
      the same set of triangulations.
    Text
      Construct one with @TO chirotope@ from a matrix (via topcom) or
      with @TO naiveChirotope@ (a slower pure-Macaulay2 alternative,
      useful for verification).  The {\tt String} form of @TO chirotope@
      wraps a precomputed topcom string.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      C = chirotope A
      C == naiveChirotope A
  SeeAlso
    chirotope
    naiveChirotope
    "Topcom::chirotopeString"
///

doc ///
  Key
    chirotope
    (chirotope, Matrix)
    (chirotope, String)
    [chirotope, Homogenize]
  Headline
    compute the chirotope of a point or vector configuration
  Usage
    C = chirotope A
    C = chirotope s
  Inputs
    A:Matrix
      whose columns are the points (or vectors) of the configuration
    s:String
      a precomputed topcom-format chirotope string
    Homogenize => Boolean
      if true, augment $A$ with a final row of $1$'s before
      computing (treating columns of $A$ as a point set); if false, treat
      the columns of $A$ as a vector configuration as-is
  Outputs
    C:Chirotope
  Description
    Text
      Computes the chirotope by calling
      @TO "Topcom::chirotopeString"@.  The {\tt String} form is a thin
      wrapper that lets you construct a {\tt Chirotope} from an
      already-computed topcom string -- useful when caching results.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      C = chirotope A
      toString C
  SeeAlso
    Chirotope
    naiveChirotope
    "Topcom::chirotopeString"
///

doc ///
  Key
    naiveChirotope
    (naiveChirotope, Matrix)
    [naiveChirotope, Homogenize]
  Headline
    compute the chirotope of a configuration via determinants in Macaulay2
  Usage
    C = naiveChirotope A
  Inputs
    A:Matrix
    Homogenize => Boolean
      if true, augment $A$ with a final row of $1$'s before
      computing (treating columns of $A$ as a point set); if false, treat
      the columns of $A$ as a vector configuration as-is
  Outputs
    C:Chirotope
  Description
    Text
      Computes the chirotope directly in Macaulay2 by enumerating all
      $d$-subsets of the columns and recording the sign of each
      $d \times d$ minor.  Useful for verifying the topcom-based
      @TO chirotope@.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      chirotope A == naiveChirotope A
  Caveat
    Slower than @TO chirotope@ for configurations with many points.
  SeeAlso
    chirotope
    Chirotope
///

-- Legacy functions (see the "Legacy functions" section of the doc node Triangulations)

doc ///
  Key
    (allTriangulations, Matrix)
    allTriangulations
    [allTriangulations, ConnectedToRegular]
    [allTriangulations, Fine]
    [allTriangulations, Homogenize]
    [allTriangulations, RegularOnly]
  Headline
    use topcom to generate all triangulations of a point or vector configuration
  Usage
    allTriangulations A
    allTriangulations(A, Homogenize => true, Fine => true, RegularOnly => true)
  Inputs
    A:Matrix
    Homogenize => Boolean
    ConnectedToRegular => Boolean
    Fine => Boolean
    RegularOnly => Boolean    
  Outputs
    :List
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use @TO triangulations@ (or @TO simplicialFans@, for a vector
      configuration).  It has the same options (and {\tt Limit}), but different
      defaults: {\tt Fine} is {\tt true} there ({\tt false} here), so
      {\tt allTriangulations(A, ...)} gives the same triangulations as
      {\tt triangulations(A, Fine => false, ...)}; and
      {\tt allTriangulations(A, RegularOnly => false)} the same as
      {\tt triangulations(A, Fine => false, RegularOnly => false, ConnectedToRegular => true)}.  For a vector
      configuration with {\tt RegularOnly => true}, {\tt triangulations} does not
      rely on topcom's search through regular triangulations, which is unreliable
      on non-acyclic input.  In @TO simplicialFans@, {\tt Fine} and
      {\tt RegularOnly} are {\tt true} by default.
    Text
      This function constructs all triangulations of the point set corresponding to $A$
      (or triangulation of the cone over $A$, if {\tt Homogenize => false} is given.
      With no optional arguments, the default is to construct all regular triangulations.
      
      This function is a wrapper for the topcom function @TO "Topcom::topcomAllTriangulations"@,
      and has the same optional arguments as that function.
      This function returns a list of @TO Triangulation@'s.
      
      A triangulation is a list of list of the indices of the maximal simplices in the triangulation.
      (the index of the point corresponding to the $i$-th column (starting at $0$) is simply $i$.
      
      For example, the following point set is the smallest which has a non-regular triangulation.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      Ts = allTriangulations A
      #Ts == 16
      netList Ts
      tri = Ts#0
      isWellDefined tri
      isRegularTriangulation tri
      Ts/isRegularTriangulation

      regularTriangulationWeights tri
    Text
      The following code determines the support of each triangulation, and tallies them.
      Thus for example, we see that there are 6 regular fine triangulations.
    Example
      tally for tri in Ts list sort unique flatten max tri
    Text
      The method that topcom uses depends on the optional arguments {\tt Fine}, {\tt ConnectedToRegular}
      and {\tt RegularOnly}. 
    Example 
      options allTriangulations
    Text
      If the optional argument {\tt Fine} is set to true, then only 
      {\it fine} triangulations (i.e.
          those that involve every column of $A$) will be generated.
    Example 
      Ts = allTriangulations(A, Fine => true);
      #Ts == 6
    Text
      If the optional argument {\tt RegularOnly} is set to false, but
      {\tt ConnectedToRegular} is true, it will generally take less time,
      as the program doesn't need to check each triangulation to see if it is regular.
    Example
      T1s = allTriangulations(A, RegularOnly => true)
      T2s = allTriangulations(A, RegularOnly => false)
      #T1s
      #T2s
    Text
      The following search would also yield all triangulations, even those not connected via
      bistellar flips to regular triangulations.
    Example
      T3s = allTriangulations(A, RegularOnly => false, ConnectedToRegular => false)
      #T3s
    Text
      Given the list of triangulations, we can query them using other topcom functions.
      See also @TO "Triangulations::Triangulations"@ for other functionality.
    Example
      netList Ts
      for tri in Ts list isWellDefined tri
      for tri in Ts list isRegularTriangulation tri
      for tri in Ts list regularTriangulationWeights tri
  SeeAlso
    (topcomNumTriangulations, Matrix)
    generateTriangulations
///

doc ///
  Key
    generateTriangulations
    (generateTriangulations, Matrix)
    [generateTriangulations, Limit]
    [generateTriangulations, RegularOnly]
    [generateTriangulations, Homogenize]
    [generateTriangulations, Fine]
    [generateTriangulations, Strategy]
  Headline
    generate all triangulations with certain properties
  Usage
    Ts = generateTriangulations A
    Ts = generateTriangulations(A, tri)
    Ts = generateTriangulations T
  Inputs
    A:Matrix
      over the integers (or rationals?), whose columns are the
      points to use
    tri:List
      A list of lists of indices representing a triangulation of 
      the columns of $A$
    T:Triangulation
      packages both $A$ and {\tt tri} in one object
    Limit => ZZ
      Stop after constructing this many triangulations
    RegularOnly => Boolean
      Only generate regular triangulations
    Homogenize => Boolean
      For {\tt generateTriangulations A}: whether the columns of $A$ are
      points ({\tt true}) or vectors ({\tt false}); {\tt null}
      means {\tt true}.  For {\tt generateTriangulations(A, tri)}: the size
      of the simplices in {\tt tri} decides, and an explicit value must agree
      with it, as in @TO triangulation@.  Not used by
      {\tt generateTriangulations T}.
    Strategy => Symbol
      the regularity test used with {\tt RegularOnly => true}: {\tt Engine}
      or {\tt Topcom}; see @TO isRegularTriangulation@
  Outputs
    Ts:List
        of lists of integers, each such list represents a triangulation
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use @TO triangulations@ with the option {\tt Limit}, or
      @TO flipGraph@.  {\tt generateTriangulations(A, Limit => n)} is the same
      list as {\tt triangulations(A, RegularOnly => false, Limit => n)}: note that
      {\tt RegularOnly} is {\tt true} by default in {\tt triangulations}.  For a Matrix
      or a Triangulation $X$, {\tt generateTriangulations X} is the list
      {\tt (flipGraph X).Triangulations}, with the same options and defaults;
      {\tt generateTriangulations(A, tri)} is
      {\tt (flipGraph(A, tri)).Triangulations/max}.
    Text
      This function can be used to generate a set of triangulations of a point set 
      or vector configuration $A$ (the points are the columns of $A$).
      
      It operates by starting with one triangulation (tri or T), if one is given, and if 
      not, it constructs a fine triangulation of the set of columns of $A$.
      
      After this, it uses bistellar flips to generate neighbors, and continues, until
      the limit is reached, or no new ones can be constructed.
      
      Important note! This function generally starts with a fine triangulation (i.e. one
      using all of the points in $A$), and only considers bistellar flips that give fine 
      triangulations.
    Example
      A = vertices hypercube 3
      T = topcomRegularFineTriangulation A
      tri = regularFineTriangulation A
      Ts1 = generateTriangulations A -- list of Triangulation's.
      Ts2 = generateTriangulations(A, T) -- list of list of subsets
      Ts3 = generateTriangulations triangulation(A, T) -- list of Triangulations
      Ts4 = generateTriangulations tri -- list of Triangulations
      all(Ts4, isFine)
      all(Ts4, isStar)
      all(Ts4, isRegularTriangulation)
      Ts4/isStar//tally
      Ts4/gkzVector
      volume convexHull A -- 8
      stars1 = select(Ts4, t -> (gkzVector t)#-1 == 8)
      stars2 = select(Ts4, isStar)
      stars1 == stars2
  Caveat
    This function is written in the top level Macaulay2 language, and so is much slower
    than @TO "allTriangulations"@, which calls the topcom code written in C++.  On the other hand,
    one can give this function a limit for the number of triangulations to generate,
    so can be used to generate triangulations in the case when the number is too large to 
    write down all of them.
  SeeAlso
    allTriangulations
    flipGraph
///

doc ///
  Key
    regularFineTriangulation
    (regularFineTriangulation, Matrix)
    (regularFineTriangulation, Triangulation)
    [regularFineTriangulation, Homogenize]
  Headline
    a regular fine triangulation of a point or vector configuration
  Usage
    T = regularFineTriangulation A
    T = regularFineTriangulation T0
  Inputs
    A:Matrix
      whose columns are the points of the configuration
    T0:Triangulation
      a starting triangulation, possibly neither fine nor regular
    Homogenize => Boolean
      if true, $A$ is augmented with a final row of $1$'s and
      treated as a point set; if false, the columns are treated as a
      vector configuration in their own right; ignored when the input
      is a @TO Triangulation@
  Outputs
    T:Triangulation
      a regular fine triangulation, or @TO null@ if no such triangulation
      exists (Matrix form)
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use {\tt oneTriangulation A} (see
      @TO oneTriangulation@), which is what the Matrix form does, with the same
      option {\tt Homogenize}.  For the Triangulation form: if $T_0$ is regular,
      the result is @TO makeFine@ $T_0$.
    Text
      With a Matrix input, this is
      {\tt oneTriangulation(A, Homogenize => ..., Fine => true)}: see
      @TO oneTriangulation@.  (It does not use topcom's fine triangulation,
      @TO "Topcom::topcomRegularFineTriangulation"@, which is wrong on some
      point sets and on non-acyclic vector configurations.)
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = regularFineTriangulation A
      isFine T
      isRegularTriangulation T
    Text
      Given a @TO Triangulation@ $T_0$ that is not (yet) fine or regular,
      this first makes it fine with @TO makeFine@ (which keeps it regular,
      if it is), then walks through fine flips until a regular one is
      encountered.  Errors if the second
      stage exhausts the fine-flip-connected component without finding a
      regular triangulation.
    Example
      A = transpose matrix {{-1,-1,1,1},{-1,-1,1,2},{-1,-1,2,1},{-1,3,-1,-1},{2,-1,-1,-1},{-1,1,0,0}}
      t0 = triangulation(A, {{0,1,2,3},{0,1,2,4},{0,1,3,4},{0,2,3,4},{1,2,3,4}})
      isFine t0
      T = regularFineTriangulation t0
      isFine T
      isRegularTriangulation T
  Caveat
    On the Matrix form, the function returns @TO null@ when no fine
    triangulation exists: when the columns do not span, a column is zero,
    or two columns are positive multiples of each other (for a point set:
    a repeated point).
  SeeAlso
    oneTriangulation
    triangulation
    isRegularTriangulation
    isFine
    someTriangulation
    regularFineFanTriangulation
    makeFine
///

doc ///
  Key
    someTriangulation
    (someTriangulation, Matrix)
  Headline
    a triangulation of a point or vector configuration, not necessarily fine or regular
  Usage
    T = someTriangulation A
  Inputs
    A:Matrix
      whose columns are the vectors of the configuration; the columns
      are interpreted as vectors (no homogenization), and $A$ is
      assumed to have full row rank
  Outputs
    T:Triangulation
      a regular triangulation of $A$ as a vector configuration, fine if a
      fine one exists
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use @TO oneSimplicialFan@: {\tt oneSimplicialFan A} (fine,
      by default) gives the same triangulation when a fine one exists.  If none
      exists, it returns @TO null@, where this function returns
      {\tt oneSimplicialFan(A, Fine => false)}; and if the columns do not span,
      both return @TO null@, where this function gives an error.
    Text
      Returns a triangulation of the vector configuration $A$, useful as a
      starting point for @TO flipGraph@ or @TO generateTriangulations@:
      {\tt oneTriangulation(A, Homogenize => false, Fine => true)} if a
      fine triangulation exists, and otherwise
      {\tt oneTriangulation(A, Homogenize => false, Fine => false)}.  This works for any
      vector configuration (acyclic, totally cyclic, or neither).
    Example
      A = transpose matrix {{-1,-1,1,1},{-1,-1,1,2},{-1,-1,2,1},{-1,3,-1,-1},{2,-1,-1,-1},{-1,1,0,0}}
      isPointed posHull A
      T = someTriangulation A
      isWellDefined T
      isFine T
      isRegularTriangulation T
  SeeAlso
    oneTriangulation
    regularFineTriangulation
    triangulation
    flipGraph
    generateTriangulations
///

doc ///
  Key
    regularFineFanTriangulation
    (regularFineFanTriangulation, Matrix)
  Headline
    a regular fine star fan triangulation of a vector configuration
  Usage
    T = regularFineFanTriangulation A
  Inputs
    A:Matrix
      whose columns are nonzero vectors in $\mathbb{Z}^d$ (or $\mathbb{Q}^d$);
      every column should lie on the boundary of $\mathrm{conv}(A)$ and the
      origin should be in the interior of $\mathrm{conv}(A)$
  Outputs
    T:Triangulation
      a vector-configuration triangulation of $A$, returned with the origin
      as the implicit (unstored) cone vertex
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use @TO oneStarFan@: {\tt oneStarFan A}
      gives the same triangulation (its defaults are {\tt Fine => true} and
      {\tt RegularOnly => true}).  Unlike this function, it is an error there if
      the origin is not in the interior of the convex hull of the columns, and
      the result is @TO null@ if a column lies in the interior (then
      {\tt oneStarFan(A, Fine => false)} gives what this function gives).
    Text
      Implements the classical "star fan" construction:
    Text
      $\bullet$ compute a regular fine triangulation of $\mathrm{conv}(A)$
      as a point configuration (@TO oneTriangulation@);
    Text
      $\bullet$ for each polytope simplex $f$ and each boundary facet $g$
      of $\mathrm{conv}(A)$, take $f \cap g$; the size-$d$ intersections
      are the $(d{-}1)$-faces of $f$ that lie on $\partial \mathrm{conv}(A)$;
    Text
      $\bullet$ return those size-$d$ index sets as a triangulation of
      $A$ as a vector configuration.
    Text
      Under the stated assumptions the cones over these boundary faces
      form a complete simplicial fan, and the resulting triangulation is
      regular, fine, and star at the origin.
    Example
      A = transpose matrix {{-1,-1,1,1},{-1,-1,1,2},{-1,-1,2,1},{-1,3,-1,-1},{2,-1,-1,-1},{-1,1,0,0}}
      isPointed posHull A
      T = regularFineFanTriangulation A
      isWellDefined T
      isFine T
      isRegularTriangulation T
  Caveat
    If some column of $A$ lies in the interior of $\mathrm{conv}(A)$, the
    construction still returns a valid triangulation (and is still
    regular and star-at-origin), but interior columns are silently
    omitted, so the result will not be fine.  @TO makeFine@ adds them
    (but the result no longer refines the face fan).
  SeeAlso
    someTriangulation
    regularFineTriangulation
    fineStarTriangulation
    regularFineStarTriangulation
///

doc ///
  Key
    regularFineStarTriangulation
    (regularFineStarTriangulation, Matrix)
    [regularFineStarTriangulation, ConeIndex]
  Headline
    a regular fine star triangulation of a polytope's boundary
  Usage
    star = regularFineStarTriangulation A
  Inputs
    A:Matrix
      whose columns are the boundary points of a polytope
    ConeIndex => ZZ
      the column index to use as the cone center; if {\tt null},
      the cone center is treated as a new point at index
      {\tt numColumns A}
  Outputs
    :List
      a list of simplices forming a star triangulation, equivalent to
      {\tt fineStarTriangulation(A, max oneTriangulation(A, Fine => true))}
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use @TO oneStarFan@, which gives the same
      triangulation as a Triangulation of $A$ as a vector configuration (the
      origin is left out), instead of a list; the option {\tt ConeIndex} has no
      counterpart.
    Text
      Convenience wrapper that computes a regular fine triangulation of
      the points (@TO oneTriangulation@) and then cones each of its
      boundary simplices to the chosen center.
    Example
      A = transpose matrix {{1,1},{-1,1},{-1,-1},{1,-1}}
      regularFineStarTriangulation A
      T = oneStarFan A
      sort apply(max T, s -> append(s, numcols A)) == regularFineStarTriangulation A
  Caveat
    Returns a {\tt List} of simplices, not a @TO Triangulation@.
  SeeAlso
    fineStarTriangulation
    regularFineTriangulation
    isStar
    triangulation
///

doc ///
  Key
    fineStarTriangulation
    (fineStarTriangulation, Matrix, List)
    [fineStarTriangulation, ConeIndex]
  Headline
    refine a triangulation to a fine star triangulation by coning over a center
  Usage
    star = fineStarTriangulation(A, tri)
  Inputs
    A:Matrix
      whose columns are the boundary points of a polytope (and possibly
      an interior cone center)
    tri:List
      a triangulation of the columns of $A$, typically a triangulation
      of the boundary
    ConeIndex => ZZ
      the column index to use as the cone center; if {\tt null},
      uses {\tt numColumns A}, treating the cone center as a new point
      to be appended
  Outputs
    :List
      a list of simplices forming a star triangulation centered at the
      chosen index: each maximal simplex of {\tt tri}, intersected with
      each facet of $\mathrm{conv}(A)$, is appended with the cone index
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use @TO oneStarFan@ or @TO starFans@ for
      star triangulations of a point set $A$ and the origin.  They return
      Triangulations of $A$ as a vector configuration (the origin is left out),
      not lists; the list this function returns, for a star triangulation $T$
      from them, is {\tt apply(max T, s -> append(s, numcols A))}.  There is no
      replacement for coning over a given triangulation {\tt tri}, or for the
      option {\tt ConeIndex}.
    Text
      Given a triangulation {\tt tri} of (the boundary of) a polytope
      and an interior cone center, this function refines {\tt tri} into
      a star triangulation by joining each boundary simplex to the
      center.  The center is identified by its column index in $A$ (or,
      by default, treated as a new point at index {\tt numColumns A}).
    Example
      A = transpose matrix {{1,1},{-1,1},{-1,-1},{1,-1}}
      tri = topcomRegularFineTriangulation A
      fineStarTriangulation(A, tri)
  Caveat
    Returns a {\tt List} of simplices, not a @TO Triangulation@; wrap
    with @TO triangulation@ to attach the configuration matrix.
  SeeAlso
    regularFineStarTriangulation
    isStar
    triangulation
///

doc ///
  Key
    ConeIndex
  Headline
    optional argument: index of the cone center for star triangulations
  Description
    Text
      This option is only used by legacy functions (see @TO fineStarTriangulation@).
    Text
      Used by @TO fineStarTriangulation@ and
      @TO regularFineStarTriangulation@ to specify which column of the
      input matrix should serve as the cone center.  If {\tt null}
      (the default), the functions treat the cone center as a new
      point at index {\tt numColumns A}; otherwise the value must be
      an integer in $0, \ldots, n$, where $n$ is the number of columns.
  SeeAlso
    fineStarTriangulation
    regularFineStarTriangulation
///

doc ///
  Key
    flips
    (flips, Triangulation)
    [flips, RegularOnly]
  Headline
    legal bistellar flips of a triangulation, computed via topcom
  Usage
    flips T
  Inputs
    T:Triangulation
    RegularOnly => Boolean
      restrict to flips between regular triangulations
  Outputs
    :List
      of circuit pairs $\{neg, pos\}$, one per legal bistellar flip of $T$
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use @TO flipNeighbors@: the circuits {\tt (flipNeighbors(T, Fine => false))/first}
      are those of {\tt flips(T, RegularOnly => false)} (the two sides can be in
      the other order), and {\tt flipNeighbors} also gives the triangulations after
      each flip.  Note that {\tt Fine} is {\tt true} by default in
      {\tt flipNeighbors}: then only the flips keeping the support are given.
    Text
      This is a thin wrapper around @TO "Topcom::topcomFlips"@.  Unlike
      @TO flipCandidates@, which returns every circuit on a codim-2 wall
      of $T$ (not all of which are flippable), this function returns only
      the circuits that correspond to a legal bistellar flip of $T$,
      including support-changing flips.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = regularFineTriangulation A
      flips T
  Caveat
    The option {\tt RegularOnly} (topcom's {\tt points2flips --regular}) does not
    seem to restrict the flips: in the example, {\tt flips T} and
    {\tt flips(T, RegularOnly => false)} are the same, and the flip along
    $\{\{1,5\},\{0,3\}\}$ gives a triangulation that is not regular.
  SeeAlso
    flipCandidates
    bistellarFlip
    flipNeighbors
    "Topcom::topcomFlips"
///

doc ///
  Key
    neighbors
    (neighbors, Triangulation)
    [neighbors, Fine]
  Headline
    the triangulations one flip away (legacy name of flipNeighbors)
  Usage
    neighbors T
  Inputs
    T:Triangulation
    Fine => Boolean
      if {\tt true}, only flips that keep the support of $T$
  Outputs
    :List
      the same as {\tt flipNeighbors T}
  Description
    Text
      This is a legacy function, kept so that existing code keeps working.
      New code should use @TO flipNeighbors@, which is the same function
      under a new name.  The packages {\tt Graphs} and {\tt EdgeIdeals}
      also export a function {\tt neighbors}; when one of them is loaded
      after this package, {\tt neighbors T} no longer refers to this
      function, while {\tt flipNeighbors T} still does.
    Example
      A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
      T = oneTriangulation A
      neighbors T == flipNeighbors T
  SeeAlso
    flipNeighbors
///

-*
  restart
  debug needsPackage "Triangulations"
*-
TEST ///
-- of homogenization and need for it.
  -- test of isRegularTriangulation
  A = transpose matrix {{-1,-1},{-1,1},{1,-1},{1,1},{0,0}}
  assert(oneTriangulation(A, Homogenize => false) === null) -- as vectors: (0,0) is a zero column, so no fine fan
  T = oneTriangulation A
  needsPackage "Polyhedra"
  assert(volume convexHull A == 4) -- actual volume
  assert(sum (for t in max T list volume convexHull A_t) == 4)

  A1 = transpose matrix {{-1,-1,1},{-1,1,1},{1,-1,1},{1,1,1},{0,0,1}}
  T1 = oneTriangulation(A1, Homogenize => false)
  assert(T1 === T)
  assert(max T === {{0, 1, 4}, {0, 2, 4}, {1, 3, 4}, {2, 3, 4}}) -- they are sorted, so it should be this.
  assert isRegularTriangulation T
  regularTriangulationWeights T == {1,1,0,0,0}
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
  A = transpose matrix {{-1,-1},{-1,1},{1,-1},{1,1},{0,0}}
  T = oneTriangulation A
  assert isWellDefined T
  orientedCircuits A
  orientedCocircuits A
  chirotope A
  assert(naiveChirotopeString A === chirotopeString A)
  topcomNumTriangulations(A, RegularOnly => false, ConnectedToRegular => false) -- this should really be the default?
  assert(oo === 3)
  assert(#triangulations(A, Fine => false, RegularOnly => false) == 3)
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
-- TODO: this is a test for Topcom, it seems?
  -- test of isRegularTriangulation
  A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
  tri = {{0,1,2}, {1,3,5}, {2,3,4},
         {0,1,5}, {0,2,4}, {3,4,5},
         {1,2,3}}
  assert not isRegularTriangulation(A,tri)
  assert(null === regularTriangulationWeights(A,tri))
  topcomNumTriangulations A
  allTriangulations A  
  allTriangulations(A, Fine=>true)
  allTriangulations(A, Fine=>true, RegularOnly=>false)
  A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{7,-2}}
  tri = {{0,1,2}, {1,3,5}, {2,3,4},
         {0,1,5}, {0,2,4}, {3,4,5},
         {1,2,3}}
  assert isRegularTriangulation(A,tri)
  regularTriangulationWeights(A,tri) -- Question: how to test that this is correct
    -- TODO: need a function which takes a point set, weights, and creates the lift (easy)
    --       compute the lower hull of this polytope.

  assert(toString chirotope A === naiveChirotopeString A)
  orientedCircuits A
  orientedCocircuits A
  A = transpose matrix {{1,0},{0,1}}
  tri = {{0,1}}
  assert isRegularTriangulation(A,tri)
  regularTriangulationWeights(A,tri) == {0,1} -- TODO: check that this is the correct answer
  
  -- one point in RR^0 (a 0 x 1 matrix); simplex size 1 = numRows A + 1, so a point set.
  -- (The 1 x 1 matrix {{0}} with tri {{0}} would be the zero vector, not a triangulation.)
  A = map(ZZ^0, ZZ^1, 0)
  tri = {{0}}
  assert isWellDefined triangulation(A, tri)
  assert isRegularTriangulation(A,tri)
  assert isRegularTriangulation(A, tri, Strategy => Engine)
///

-*
  restart
  needsPackage "Triangulations"
*-
"TEST" -- fix this test! i.e. check which things here are really not triangulations, or regular...
///
-- TODO: This test needs to be made to assert correct statements
-- How to test that triangulations are correct?  What I thought worked does not.
  A = transpose matrix{{-1,-1},{-1,1},{1,-1},{1,1},{0,0}}
  regularFineTriangulation A  
  tri = {{0, 2, 4}, {2, 3, 4}, {0, 1, 4}, {1, 3, 4}}

  tri = {{0, 2, 4}, {2, 3, 4}, {0, 1, 4}, {1, 2, 3}}
  topcomIsRegularTriangulation(A, tri) -- Wrong!!
  assert isWellDefined triangulation(A, tri) 
  
  badtri = {{0, 2, 4}, {2, 3, 4}, {0, 1, 4}, {1, 2, 3}}
  isRegularTriangulation(A,badtri) -- this should fail! But it doesn't seem to do so. BUG in something!!!
  -- hmmm, we can make non-sensical triangulations, without it noticing.
  -- this should be a bug?  
  A = transpose matrix {{0,0},{0,1},{1,0},{1,1}}
  tri = {{0,1,2},{0,2,3}}
  assert isRegularTriangulation(A,tri)  
  tri = {{0,1,2},{1,2,3}}
  assert isRegularTriangulation(A,tri) 
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///  
  needsPackage "Polyhedra"
  
  A = transpose matrix {{-1,-1,2},{-1,0,1},{-1,1,1},{0,-1,2},{0,1,1},{1,-1,3},{1,0,-1},{1,1,-2}}
  debugLevel = 0
  T = oneTriangulation A
  assert isRegularTriangulation T
  assert(regularTriangulationWeights T =!= null)

  A = transpose matrix {{-1, 0, -1, -1}, {-1, 0, 0, -1}, {-1, 1, 2, -1}, {-1, 1, 2, 0}, {1, -1, -1, -1}, {1, -1, -1, 1}, {1, 0, -1, 2}, {1, 0, 1, 2}}
  P2 = polar convexHull A
  C = matrix {latticePoints P2}
  tri = oneTriangulation C
  assert isRegularTriangulation(tri, Strategy => Engine)
  -- the next line takes 2.2 seconds on my machine.
  --elapsedTime topcomRegularTriangulationWeights tri -- is this correct?  Some weights have negative values??
///


-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
-- simple example of chirotope
  A = transpose matrix {{-1,-1},{-1,1},{1,-1},{1,1},{0,0}}
  tri = {{0, 2, 4}, {2, 3, 4}, {0, 1, 4}, {1, 3, 4}}
  ch1 = chirotope A
  ch2 = naiveChirotope A
  assert(ch1 === ch2)
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
-- Bad triangulations of the square
V = transpose matrix {{0,0},{1,0},{0,1},{1,1}}
T1 = {{0,1,2}}
T2 = {{0,1,2},{0,1,3}}
T3 = {{0,1,2,3}}
assert(not topcomIsTriangulation(V, T1))
assert(not topcomIsTriangulation(V, T2))
assert(not topcomIsTriangulation(V, T3))
assert(not topcomIsTriangulation(V, T3))
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
  pts =  {{-1,0,0,-1},{-1,0,1,-1},{-1,0,1,0},{-1,1,0,-1},{-1,1,0,0},{-1,1,1,2},{1,-1,0,-1},{1,0,-1,1},{1,-1,-1,-1},{0,0,0,-1}}
  A = transpose matrix pts 

  -- the times for these are SUBSTANTIALLY BETTER in May 2026 (only a fraction of a second for each one).
  -- NOTE: these are all from triangulations of the polytope, not the fan!
  -- elapsedTime n1 = topcomNumTriangulations(A, Fine=>true, ConnectedToRegular=>true) -- 6.9 sec, 408 of these CORRECT
  -- elapsedTime n2 = topcomNumTriangulations(A, Fine=>true, ConnectedToRegular=>false, RegularOnly => false) -- 116 sec, 448 of these
  -- elapsedTime n3 = topcomNumTriangulations(A, Fine=>false, ConnectedToRegular=>true)  -- 8 sec, 520 of these CORRECT
  -- elapsedTime n4 = topcomNumTriangulations(A, Fine=>false, ConnectedToRegular=>false, RegularOnly => false) -- 115 sec, 564 of these

  -- elapsedTime n5 = topcomNumTriangulations(A, Fine=>true, ConnectedToRegular=>true, RegularOnly=>false) -- .09 sec, 448 of these
  -- elapsedTime n6 = topcomNumTriangulations(A, Fine=>true, ConnectedToRegular=>false, RegularOnly=>false) -- 115.5 sec, 448 of these
  -- elapsedTime n7 = topcomNumTriangulations(A, Fine=>false, ConnectedToRegular=>true, RegularOnly=>false)  -- .11 sec, 564 of these
  -- elapsedTime n8 = topcomNumTriangulations(A, Fine=>false, ConnectedToRegular=>false, RegularOnly=>false) -- 116 sec, 564 of these

  -- the above are commented out for speed.  These are the number we expect.
  
  (n1, n2, n3, n4, n5, n6, n7, n8) = (408, 448, 520, 564, 448, 448, 564, 564)

  assert(n1 == 408)
  assert(n2 == 448)
  assert(n3 == 520)
  assert(n4 == 564)
  assert(n5 == 448)
  assert(n6 == 448)
  assert(n7 == 564)
  assert(n8 == 564)

  elapsedTime set1 = allTriangulations(A, Fine=>true, ConnectedToRegular=>true); -- 6.9 sec, 408  CORRECT
  elapsedTime set2 = allTriangulations(A, Fine=>true, ConnectedToRegular=>false, RegularOnly => false); -- 118 sec, 448
  elapsedTime set3 = allTriangulations(A, Fine=>false, ConnectedToRegular=>true); -- 8.1 sec, 520 CORRECT
  elapsedTime set4 = allTriangulations(A, Fine=>false, ConnectedToRegular=>false, RegularOnly => false); -- 116 sec.  564 of these.

  elapsedTime set5 = allTriangulations(A, Fine=>true, ConnectedToRegular=>true, RegularOnly=>false); -- .15 sec, 448 of these
--  elapsedTime set6 = allTriangulations(A, Fine=>true, ConnectedToRegular=>false, RegularOnly=>false); -- 116 sec, 448 of these
  elapsedTime set7 = allTriangulations(A, Fine=>false, ConnectedToRegular=>true, RegularOnly=>false); -- .22 sec, 564 of these
--  elapsedTime set8 = allTriangulations(A, Fine=>false, ConnectedToRegular=>false, RegularOnly=>false); -- 117 sec, 564 of these


  assert((n1,n2,n3,n4,n5,n7) == (#set1, #set2, #set3, #set4, #set5, #set7))
  fineTris = select(set4, x -> isFine x);
--  elapsedTime regularFineTris = select(fineTris, t -> isRegularTriangulation t); -- 9.5 sec (topcom calls)
--  elapsedTime regularTris = select(set4, t -> isRegularTriangulation t); -- 11.6 sec (topcom)

--  assert(#regularFineTris == 408)
  assert(#fineTris == 448)
--  assert(#regularTris == 520)  

  assert(set set5 === set set2) -- in general, this doesn't need to hold, but it is rare for this to be the case
  assert(set set7 === set set4) -- same: rare for this to not hold

--  elapsedTime assert(set select(set7, t -> isRegularTriangulation t) === set set3)
--  elapsedTime assert(set select(set5, t -> isRegularTriangulation t) === set set1)

-- The following takes too long for a test.
-- do these using the engine code for regular triangulations.
  -- elapsedTime regularFineTrisEngine = select(fineTris, t -> isRegularTriangulation(t, Strategy => Engine)); -- 1.3 sec (topcom calls)
  -- elapsedTime regularTrisEngine = select(set4, t -> isRegularTriangulation(t, Strategy => Engine)); -- 1.6 sec (topcom)
--  assert(regularFineTris === regularFineTrisEngine)
--  assert(regularTris === regularTrisEngine) -- OK, give same answers
  -- elapsedTime assert(set select(set7, t -> isRegularTriangulation(t, Strategy => Engine)) === set set3)
  -- elapsedTime assert(set select(set5, t -> isRegularTriangulation(t, Strategy => Engine)) === set set1)
-- thus, the two versions of isRegularTriangulation appear to give the same answers, for about 1/8 cost...
  
-- TODO: these take a long time.  Also, not sure how correct this routine is...!
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST /// -- test of the same points, but now as vector configurations.
  pts =  {{-1,0,0,-1},{-1,0,1,-1},{-1,0,1,0},{-1,1,0,-1},{-1,1,0,0},{-1,1,1,2},{1,-1,0,-1},{1,0,-1,1},{1,-1,-1,-1},{0,0,0,-1}}
  A = transpose matrix pts
  P = convexHull A
  isReflexive P

  elapsedTime alltrisReg = simplicialFans(A, Fine => false); -- 0.4 sec
  elapsedTime alltris = simplicialFans(A, Fine => false, RegularOnly => false); -- 0.2 sec
  assert(#alltrisReg == 630)
  assert(#alltris == 698)
  allnonreg = toList(set alltris - set alltrisReg);
  assert(#allnonreg == 68)

  -- one fan, without enumerating them all
  t = oneSimplicialFan A
  assert isWellDefined t
  assert isRegularTriangulation t
  assert isRegularTriangulation(t, Strategy => Engine)
  assert member(t, alltris)
  assert isFine t

///

-*
  restart
  needsPackage "Triangulations"  
*-
///
  needsPackage "ReflexivePolytopesDB"
  needsPackage "Topcom"  
  needsPackage "Polyhedra"
  debug needsPackage "Triangulations"
  
 str = "4 18  M:53 18 N:11 10 H:6,45 [-78]
        1   0   0  -2   0   2   1   3  -2   2  -2   2   3  -1   0  -2   0  -1
        0   1   0   2   0   0   1  -2   1  -2   0   0  -1   0  -2   0  -2  -1
        0   0   1   1   0  -1  -1  -2   2  -2   0  -2  -2   2  -1   2   1   2
        0   0   0   0   1  -1  -1   0  -1   1   1  -1  -1  -1   2  -1   0  -1"
 A = matrix first kreuzerSkarke str
 P = convexHull A
 P2 = polar P
 A1 = vertices P2
 LP = matrix{select(latticePoints P2, x -> x != 0)}

 -- Let's consider all FRST's first
 fans = simplicialFans LP;
 frst = select(fans, refinesFaceFan);
 assert(#fans == 59 and #frst == 16)

 t = oneSimplicialFan LP
 assert(isFine t and isRegularTriangulation t and refinesFaceFan t)
 assert member(t, fans)
 member(t, frst)

 stars = starFans LP;
 #stars == 16
 assert(set stars === set frst)

 ts = oneStarFan LP;
 assert(ts == t)
 refinesFaceFan ts
 
 tris = triangulations(LP, Fine => true, RegularOnly => true);
 assert(#tris == 731)
 assert(# select(tris, isStar) == 16)

 tris2 = triangulations(LP, Fine => true, RegularOnly => false);
 # select(tris2, isRegularTriangulation) == 731
 assert(#tris2 == 741)

 select(tris2, isStar)
 ts = oneStarFan LP
 ts == t

 fans = simplicialFans LP;
 T1 = starFans(LP);
 # select(tris, refinesFaceFan) -- FAILS?

 elapsedTime fans2 = simplicialFans(LP, Limit => 1000);
 assert(set fans === set fans2)

 for i from 1 to 10 list randomSimplicialFan LP

 oneTriangulation LP
 -- Remove below this line soon
 numTriangulations(LP, Fine => true) == 731
 elapsedTime tris = allTriangulations(LP, Fine=>true);
 numTriangulations(LP)
 allTriangulations(LP);
 
 T = regularFineTriangulation LP
 elapsedTime trisT = generateTriangulations T; -- much slower, and includes 10 non-regular triangulations.
 assert(#trisT == 741)
 assert((trisT/(T -> isRegularTriangulation T)//tally) === new Tally from {true => 731, false => 10})

 (24) * volume P2  == 29

///

-*
  restart
  needsPackage "Triangulations"  
*-
TEST ///
-- this is an example used in 
-- https://people.inf.ethz.ch/fukudak/lect/mssemi/reports/03_rep_ClemensPohle.pdf
-- (accessed 2 June 2022)
  debug needsPackage "Topcom"  

  -- this tests construction of the chirotope.
  A = transpose matrix"0,0;1,1;3,1;5,0;1,5"
  OM = chirotope A
  -- "foo-input.in" << topcomPoints A << endl << close;
  -- directString = get("!"|(topcompath|"points2chiro <foo-input.in "));
  -- assert(directString == toString chirotope A)
  assert(toString OM == "5,3:\n--+-++-+++\n")

  -- now get one triangulation
  elapsedTime T = oneTriangulation A
  assert((max T)/sort//sort == ({{0, 1, 2}, {0, 2, 3}, {1, 2, 4}, {0, 1, 4}, {2, 3, 4}})/sort//sort)

  -- the above T is the same here as the placing triangulation (not often the same, I think).
  -- elapsedTime tri = value get("!"|(topcompath|"points2placingtriang <foo-input.in "));
  -- assert(tri/sort//sort == ({{0, 1, 2}, {0, 2, 3}, {1, 2, 4}, {0, 1, 4}, {2, 3, 4}})/sort//sort)

///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
  -- test of bistellar flips code.
  
  -- example 1.
  debug needsPackage "Topcom"
  A = transpose matrix"0,0;1,1;3,1;5,0;1,5"
  tri = oneTriangulation A
  max tri
  assert(max tri == (max tri)/sort//sort)
  
  possibles = flipCandidates tri
  tri2 = bistellarFlip(tri, possibles#0)
  tri3 = bistellarFlip(tri, possibles#1)
  bistellarFlip(tri, possibles#2) -- null
  bistellarFlip(tri, possibles#3) -- null

  flipNeighbors tri
  nbors = possibles/(c -> c => bistellarFlip(tri, c))
  24 * gkzVector tri
  for t in nbors list if last t === null then continue else {t, gkzVector last t}
  gkzVector tri    
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST /// -- test of functions here on the square and the cube
  square = transpose matrix{{1,1},{-1,1},{-1,-1},{1,-1}}
  
  topcomRegularFineTriangulation square
  assert(#triangulations(square, Fine => false) == 2)
    
  -- Now consider all of the lattice points of the square
  sq9 = matrix {{-1, -1, 1, 1, -1, 0, 0, 1, 0}, {-1, 1, -1, 1, 0, -1, 1, 0, 0}}

  -- test function from Topcom.
  t1 = topcomRegularFineTriangulation sq9
  regularTriangulationWeights(sq9, t1)
  delaunaySubdivision sq9 -- not a triangulation (4 squares).
  orientedCircuits sq9 -- many of these are not useful when considering only fine triangulations.

  -- Polyhedra command, bug fix currently in StringTorics.
  t2 = regularSubdivision(sq9, matrix{{4,4,4,4,1,1,1,1,0}})
  assert(
    t2 
    == 
    {{0, 4, 5}, {1, 4, 6}, {2, 5, 7}, {3, 6, 7}, {4, 5, 8}, {4, 6, 8}, {5, 7, 8}, {6, 7, 8}}
    )

  t3 = regularSubdivision(sq9, matrix{{4,4,4,4,1,1,1,1,-4}})
  t4 = regularSubdivision(sq9, matrix{{1,1,1,1,1,1,1,1,-4}})
  
  flipCandidates(sq9, t3)
  elapsedTime flipCandidates(sq9, t1)
  
  elapsedTime tris = triangulations(sq9, Fine => false); -- the regular triangulations, fine or not
  assert(387 == #tris)
  elapsedTime tris1 = triangulations sq9;
  assert(64 == #tris1)

  -- via topcom: (too long for general test)
  ----elapsedTime assert(387 == # select(tris, t -> topcomIsRegularTriangulation(sq9, max t))) -- slow
  -- via Polyhedra/ (too long for a general test)
  ----elapsedTime assert(387 == # select(tris, t -> null =!= regularTriangulationWeights t)) -- slow, same as Polyhedra, I think (same code is being used)
  -- 64 fine triangulations
  assert(64 == # select(tris, isFine))
  assert(16 == # select(tris, isStar))
  assert(1 == # select(tris, t -> isStar t and isFine t))

  -- the fine ones are all regular, and all connected by flips to t1
  assert(set((triangulations(sq9, RegularOnly => false))/max) === set(tris1/max))
  assert(set((flipGraph triangulation(sq9, t1)).Triangulations/max) === set(tris1/max))
///

-*
  restart
  needsPackage "Triangulations"
*-  
TEST ///
  -- triangulation code, test 1.  
  -- some triangulation code is in Topcom, Polyhedra
  -- (comes from KS database, h11=3, #232.

  A0 = matrix {{1, 1, 1, 1, -11}, {0, 2, 2, 2, -10}, {0, 0, 4, 4, -8}, {0, 0, 0, 12, -12}}
  P2 = polar convexHull A0
  -- the following are the lattice points of P2 (from 'LP = latticePointList P2', but this uses StringTorics...)

  LP = {{-1, 0, 0, 0}, {-1, 0, 0, 1}, {-1, 0, 3, -1}, {-1, 2, -1, 0}, {1, -1, 0, 0}, {-1, 0, 1, 0}, {-1, 1, 0, 0}, {0, 0, 0, 0}}  
  A  = transpose matrix LP
  -- We want triangulations of the point configuration given by the columns of A.
  T = topcomRegularFineTriangulation A
  assert isFine(A, T)
  assert isStar(A, T)
  assert isRegularTriangulation(A, T)

  assert topcomIsTriangulation(A, T)      

  elapsedTime tris = allTriangulations A;
  FRST = first select(tris, t -> isFine t and isStar t and isRegularTriangulation t)
  volumeVector FRST
  elapsedTime tris = generateTriangulations(A, T);

  wts = regularTriangulationWeights(A, T)
  assert(regularSubdivision(A, matrix{wts}) == T//sort)
  assert isRegularTriangulation(A, T) -- from Topcom.
  assert topcomIsTriangulation(A, T)

  -- also check Topcom's code...
  flipNeighbors triangulation(A, T) -- not unpacked... TODO: need to understand and document what this gives

  --A1 = A || splice matrix{{numColumns A: 1}}
  --A1 = augment A
  A1 = A || matrix{{numcols A: 1}}
  --volumeVector(A, T) -- need to homogenize A? at bottom or at top?
  volumeVector(A1, T) -- need to homogenize A? at bottom or at top?
  flipNeighbors triangulation(A1, T)
  --regularFineStarTriangulation A1 -- this one fails
  regularFineStarTriangulation A -- this one works
  
  -- check that T is a triangulation?
  circs = flipCandidates(A, T)
  bistellarFlip(T, {{5}, {0, 1, 2}})
  for c in circs list bistellarFlip(T, c)
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
-- tests for generateTriangulations
  -- 5-pt configuration in 2D: 2 triangulations
  A = transpose matrix"0,0;1,1;3,1;5,0;1,5"
  T = regularFineTriangulation A
  tris = generateTriangulations T
  assert(#tris == 2)
  assert(member(T, tris))

  -- 9 lattice points of the square: 64 fine triangulations, all regular
  sq9 = matrix {{-1, -1, 1, 1, -1, 0, 0, 1, 0}, {-1, 1, -1, 1, 0, -1, 1, 0, 0}}
  T = regularFineTriangulation sq9
  tris = generateTriangulations T
  assert(#tris == 64)
  assert(set (tris/max) === set ((allTriangulations(sq9, Fine => true))/max))

  -- RegularOnly: same 64 in this case (all are regular) 
  -- elapsedTime trisR = generateTriangulations(T, RegularOnly => true) -- 1.5 sec
  -- assert(#trisR == 64)
  -- assert(set trisR === set tris)

  -- Limit is exact, including the boundary cases
  assert(#generateTriangulations(T, Limit => 1) == 1)
  assert(generateTriangulations(T, Limit => 1) == {T})
  assert(#generateTriangulations(T, Limit => 17) == 17)
  assert(#generateTriangulations(T, Limit => 1000) == 64) -- no overshoot when Limit > #available

  -- Matrix entry points produce the same set of triangulations
  trisA = generateTriangulations sq9
  assert(set (trisA/max) === set (tris/max))
  trisAL = generateTriangulations(sq9, max T)
  assert(set trisAL === set (tris/max))

  -- Vector configuration: 4 rays in R^3, ray 3 = e1+e2+e3 in interior of cone(e1,e2,e3).
  -- Only one support-preserving triangulation exists (any flip would remove ray 3).
  V = matrix"1,0,0,1; 0,1,0,1; 0,0,1,1"
  Tv = triangulation(V, {{0,1,3},{0,2,3},{1,2,3}}, Homogenize => false)
  assert(#generateTriangulations Tv == 1)
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
-- Fine => false: square with center.  The only fine triangulation has 4
-- simplices meeting at the center; both flips drop the center, so with the
-- default Fine => true we get just T0, but with Fine => false we should
-- reach the two non-fine triangulations of the square (split along each
-- diagonal), giving 3 in total.
  A = transpose matrix {{-1,-1},{-1,1},{1,-1},{1,1},{0,0}}
  T = regularFineTriangulation A
  assert(#generateTriangulations T == 1)
  assert(#generateTriangulations(T, Fine => false) == 3)

  -- The Fine => false count should match allTriangulations on the same
  -- configuration (all 3 are regular, all are connected to the regular
  -- fine triangulation).
  assert(#generateTriangulations(T, Fine => false) == # allTriangulations A)

  -- 9 lattice points of the square: with Fine => false, the count grows
  -- beyond the 64 fine triangulations.
  sq9 = matrix {{-1, -1, 1, 1, -1, 0, 0, 1, 0}, {-1, 1, -1, 1, 0, -1, 1, 0, 0}}
  Tsq = regularFineTriangulation sq9
  assert(#generateTriangulations Tsq == 64)
  -- trisAll = generateTriangulations(Tsq, Fine => false);
  -- assert(#trisAll === 387)
  -- Every triangulation found should be reachable from T via flips, and
  -- since all triangulations of sq9 are regular, this should match
  -- allTriangulations restricted to those connected to a regular fine.
  -- assert(#trisAll == # allTriangulations sq9)
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST ///
-- flipGraph: smoke test.
  -- 5-pt configuration: 2 fine triangulations connected by a single flip.
  A = transpose matrix"0,0;1,1;3,1;5,0;1,5"
  T = oneTriangulation A
  G = flipGraph T
  assert(#G.Triangulations == 2)
  assert(#G.Edges == 1)
  e = first G.Edges
  assert(e#0 == 0 and e#1 == 1)
  -- The triangulations are the fine ones (here all connected by flips).
  assert(set(G.Triangulations/max) === set((triangulations(A, RegularOnly => false))/max))

  -- All edges should respect i < j.
  sq9 = matrix {{-1, -1, 1, 1, -1, 0, 0, 1, 0}, {-1, 1, -1, 1, 0, -1, 1, 0, 0}}
  Tsq = oneTriangulation sq9
  Gsq = flipGraph Tsq
  assert(#Gsq.Triangulations == 64)
  assert(all(Gsq.Edges, e -> e#0 < e#1))
  assert(all(Gsq.Edges, e -> 0 <= e#0 and e#1 < 64))

  -- Square with center: Fine => false gives 3 triangulations.  T0 (fine)
  -- connects to each of the two diagonal triangulations T1, T2 by a
  -- size-1 flip that drops the center; and T1 <-> T2 are connected by a
  -- support-preserving 2-2 flip among {0,1,2,3} (not involving vertex 4),
  -- so we expect 3 edges.
  Asq = transpose matrix {{-1,-1},{-1,1},{1,-1},{1,1},{0,0}}
  Tsq2 = oneTriangulation Asq
  Gsq2 = flipGraph(Tsq2, Fine => false)
  assert(#Gsq2.Triangulations == 3)
  assert(#Gsq2.Edges == 3)
  assert(all(Gsq2.Edges, e -> e#0 < e#1))
///

-- The following is too long for a test.
///
  -- how many triangulations at h11=8? (roughly?)
  needsPackage "ReflexivePolytopesDB"  
  topes = kreuzerSkarke 8;
  A = matrix topes_500
  P = convexHull A
  P2 = polar P
  LP = matrix{latticePoints P2}
  T = regularFineTriangulation LP

  T = {T}
  T1 = T/flipNeighbors/(t -> t/last)//flatten
  T1/gkzVector

  #T1
  T2 = T1/(t -> flipNeighbors t)//flatten/last//unique;
  T2/gkzVector//matrix
  T1 = T2;
  


    
  methods allTriangulations
  options allTriangulations
  debugLevel = 1
  elapsedTime trisLP = allTriangulations(LP, Fine => true, RegularOnly => true);  
  frsts = for t in trisLP list if all(t, t1 -> member(numcols LP - 1, t1)) then t else continue;
  #frsts == 108
  isStar(t, numcols LP - 1) then t else continue;
  T = regularFineTriangulation LP
  debug Triangulations
  debugLevel = 0
  elapsedTime generateTriangulations(T, Limit => 20000);
///

-*
restart
needsPackage "Triangulations"
*-
TEST ///
-- secondaryCone / wallCircuits

-- Square: 4 points, one circuit, two regular triangulations.
-- The configuration matrix A is 2x4, augmented to 3x4 (rank 3),
-- so the reduced secondary cone lives in R^(4-3) = R^1.
-- The two triangulations give opposite half-lines.
A = transpose matrix {{0,0},{1,0},{0,1},{1,1}};
T1 = triangulation(A, {{0,1,3},{0,2,3}});
T2 = triangulation(A, {{0,1,2},{1,2,3}});
M1 = secondaryCone T1;
M2 = secondaryCone T2;
assert(numrows M1 == 1 and numcols M1 == 1);
assert(M1 == -M2);

-- Sign canary: regularTriangulationWeights, projected to charge-lattice
-- coordinates t = Q*w, lands in the closed reduced cone.
Q1 = galeDual T1;
t1 = Q1 * (transpose matrix {regularTriangulationWeights T1});
t2 = Q1 * (transpose matrix {regularTriangulationWeights T2});
assert all(flatten entries (M1 * t1), x -> x >= 0);
assert all(flatten entries (M2 * t2), x -> x >= 0);

-- Single-simplex triangulation: no walls, empty matrix, full quotient cone.
-- A is 2x3, augmented to 3x3 of rank 3, so N-d = 0 and the reduced cone
-- lives in R^0 (a 0x0 inequality matrix).
T3 = triangulation(matrix {{0,1,0},{0,0,1}}, {{0,1,2}});
assert(numrows secondaryCone T3 == 0);
assert(numcols secondaryCone T3 == 0);

-- wallCircuits: orientation, sign convention.
wcs = wallCircuits T1;
assert(#wcs == 1);
(inTri, notInTri, z) = toSequence first wcs;
-- For balanced circuits, every present simplex c\{v} has v in inTri.
c = sort flatten {inTri, notInTri};
trisetT1 = set (max T1)/sort;
present = select(c, v -> member(sort toList(set c - set {v}), trisetT1));
assert(isSubset(set present, set inTri));
assert(#z == #c);
assert all(inTri, v -> z#(position(c, x -> x == v)) > 0);
assert all(notInTri, v -> z#(position(c, x -> x == v)) < 0);
///

-*
restart
needsPackage "Triangulations"
*-
TEST ///
-- wallCircuits must include an insertion-circuit inequality for each column a
-- non-fine triangulation leaves unused; without them the (engine) secondary
-- cone is too large and regularTriangulationWeights can return weights that
-- induce a strict refinement of the triangulation.
  needsPackage "Polyhedra"
  sq9 = matrix {{-1,-1,1,1,-1,0,0,1,0},{-1,1,-1,1,0,-1,1,0,0}}

  -- non-fine triangulation (only the 4 corners); the exact case that failed.
  T = triangulation(sq9, {{0,1,2},{1,2,3}})
  assert(not isFine T)
  w = regularTriangulationWeights(T, Strategy => Engine)
  assert(w =!= null)
  -- (a) weights reproduce the triangulation, and
  assert(sort(regularSubdivision(matrix T, matrix{w})/sort) === sort((max T)/sort))
  -- (b) weights land strictly inside the secondary cone.
  M = secondaryCone T; Q = galeDual T;
  assert all(flatten entries (M * (Q * transpose matrix{w})), x -> x > 0)
  -- (c) the fix adds inequalities beyond the single codim-2 wall.
  assert(#wallCircuits T > 1)
///

-*
restart
needsPackage "Triangulations"
*-
TEST ///
-- secondaryCone on a complete simplicial fan with totally cyclic circuits.
-- A reflexive polytope's polar lattice points (excluding 0) span R^4
-- with positive linear dependences, producing one-sided kernel relations
-- on some codim-2 walls.  The resulting secondary cone must still
-- contain regularTriangulationWeights componentwise.
needsPackage "ReflexivePolytopesDB";
tope = KSEntry "4 10  M:73 10 N:9 7 H:4,58 [-108] id:100
   1   1   1   0   1   1  -3   1   1  -9
   0   2   0   0   3  -1  -3  -1   4  -6
   0   0   2   0  -1   3  -3   4  -1  -6
   0   0   0   1  -1  -1   1  -1  -1   4
   ";
P = polar convexHull matrix tope;
A = matrix {select(latticePoints P, x -> x != 0)};
t0 = oneSimplicialFan A;
M = secondaryCone t0;
Q = galeDual t0;
w = transpose matrix {regularTriangulationWeights t0};
assert all(flatten entries (M * (Q * w)), x -> x >= 0);
-- At least one totally cyclic wall exists in this example.
wcs = wallCircuits t0;
assert any(wcs, t -> #(t#0) == 0 or #(t#1) == 0);
///

-*
restart
needsPackage "Triangulations"
*-
TEST ///
-- secondaryCone of a non-regular triangulation has no interior point.
-- Verified via the engine LP rawConeInteriorPoint: the fullDim flag is 0
-- iff the secondary cone has empty interior iff the triangulation is
-- not regular.  Cross-checked against isRegularTriangulation (Topcom).
debug Core
A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}};
tri = {{0,1,2}, {1,3,5}, {2,3,4}, {0,1,5}, {0,2,4}, {3,4,5}, {1,2,3}};
Ta = triangulation(A, tri);
Ma = secondaryCone Ta;
assert(not isRegularTriangulation Ta);
ra = map(RR_53, rawConeInteriorPoint raw(-Ma));
assert((entries ra)#0#0 == 0.0);

-- Same combinatorics on a perturbed point set gives a regular
-- triangulation, whose secondary cone has full-dimensional interior.
Ab = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{7,-2}};
Tb = triangulation(Ab, tri);
Mb = secondaryCone Tb;
assert(isRegularTriangulation Tb);
rb = map(RR_53, rawConeInteriorPoint raw(-Mb));
assert((entries rb)#0#0 == 1.0);
///

-*
restart
needsPackage "Triangulations"
*-
TEST ///
-- triangulation constructor: auto-detect Homogenize from max-simplex sizes,
-- (List, List) form, and rejection of inconsistent inputs.
A = transpose matrix {{0,0},{1,0},{0,1},{1,1}}
T1 = triangulation(A, {{0,1,2},{1,2,3}})
assert(numRows matrix T1 == 3)             -- point set: augmented

V = transpose matrix {{1,1,1,1},{0,1,1,1},{1,0,1,1},{1,1,0,1},{0,0,1,1},{0,1,0,1},{1,0,0,1},{0,0,0,1}}
triV = {{0,1,2,3},{1,2,3,4},{1,3,4,5},{2,3,4,6},{3,4,5,6},{4,5,6,7}}
Tv = triangulation(V, triV)
assert(numRows matrix Tv == 4)             -- vector config: stored as-is

T3 = triangulation({{0,0},{1,0},{0,1},{1,1}}, {{0,1,2},{1,2,3}})  -- (List, List)
assert(max T3 == max T1)
assert(matrix T3 == matrix T1)

-- Explicit Homogenize matching the inferred value still works.
assert(max triangulation(A, {{0,1,2},{1,2,3}}, Homogenize => true) == max T1)
assert(max triangulation(V, triV, Homogenize => false) == max Tv)

-- Inconsistent explicit option errors.
assert try (triangulation(V, triV, Homogenize => true); false) else true
assert try (triangulation(A, {{0,1,2},{1,2,3}}, Homogenize => false); false) else true

-- Empty triangulation errors.
assert try (triangulation(A, {}); false) else true

-- Mixed simplex sizes error.
assert try (triangulation(A, {{0,1,2},{0,1}}); false) else true

-- Indices out of range error.
assert try (triangulation(A, {{-1,0,1}}); false) else true
assert try (triangulation(A, {{0,1,4}}); false) else true

-- max is sorted, so equality does not depend on the input order.
F = transpose matrix {{1,0},{0,1},{-1,-1},{1,1}}
assert(max triangulation(F, {{3,0},{1,2}}) == {{0,3},{1,2}})
assert(triangulation(F, {{3,0},{1,2}}) == triangulation(F, {{0,3},{1,2}}))
///

-*
restart
needsPackage "Triangulations"
*-
TEST ///
-- engine-LP isRegularTriangulation / regularTriangulationWeights agree
-- with the topcom path on a few canonical examples; engine weights are
-- integer and induce the right triangulation via Polyhedra.
A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
T = oneTriangulation A
assert(isRegularTriangulation(T, Strategy => Topcom) == isRegularTriangulation(T, Strategy => Engine))
assert(isRegularTriangulation T)
wEngine = regularTriangulationWeights(T, Strategy => Engine)
wTopcom = regularTriangulationWeights(T, Strategy => Topcom) -- much better. TODO: fix this.
-- assert(class first wEngine === ZZ)
assert(regularSubdivision(matrix T, matrix {wEngine}) == sort \ sort max T)

-- Non-regular: both paths return false / null.
triNR = {{0,1,2}, {1,3,5}, {2,3,4}, {0,1,5}, {0,2,4}, {3,4,5}, {1,2,3}}
Tnr = triangulation(A, triNR)
assert(isRegularTriangulation Tnr == topcomIsRegularTriangulation Tnr)
assert(not isRegularTriangulation Tnr)
assert(regularTriangulationWeights Tnr === null)

-- Engine weights for a vector configuration land strictly inside the secondary cone.
V = transpose matrix {{1,1,1,1},{0,1,1,1},{1,0,1,1},{1,1,0,1},{0,0,1,1},{0,1,0,1},{1,0,0,1},{0,0,0,1}}
Tv = triangulation(V, {{0,1,2,3},{1,2,3,4},{1,3,4,5},{2,3,4,6},{3,4,5,6},{4,5,6,7}})
wv = regularTriangulationWeights(Tv, Strategy => Engine)
assert all(wv, x -> instance(x, ZZ))
assert all(flatten entries (secondaryCone Tv * (galeDual Tv * transpose matrix {wv})), x -> x > 0)

-- A single simplex has no walls: regular, with zero weights.
T1 = triangulation(transpose matrix {{0,0},{1,0},{0,1}}, {{0,1,2}})
assert isRegularTriangulation(T1, Strategy => Engine)
assert(regularTriangulationWeights(T1, Strategy => Engine) == {0,0,0})
///

-*
restart
needsPackage "Triangulations"
*-
TEST ///
-- secondaryFan and the engine/topcom Strategy switch produce identical
-- flipGraph data on a small example.  Cones are full-dim (we asked for
-- regular triangulations only) and live in the same Q-coords.
debug Triangulations -- coneInteriorLatticePoint is not exported
A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
Feng = secondaryFan(A, Strategy => Engine)
Ftc  = secondaryFan(A, Strategy => Topcom)
assert(set Feng.Triangulations === set Ftc.Triangulations)
assert(# Feng.Edges == # Ftc.Edges)
assert(Feng.GaleDual == Ftc.GaleDual)
-- Each cone has the same column count (= numrows Q), since Q is shared.
nQ = numrows Feng.GaleDual
assert all(Feng.Cones, M -> numcols M == nQ)
-- Every cone is full-dim (interior point exists).
assert all(Feng.Cones, M -> (coneInteriorLatticePoint(-M))#0 === true)
-- Each edge connects two adjacent (different) triangulations.
assert all(Feng.Edges, e -> e#0 != e#1 and e#0 < # Feng.Triangulations and e#1 < # Feng.Triangulations)

-- Fine => false (default): all regular triangulations, as topcom finds them.
-- Fine => true: only the fine ones.
regularTris = fine -> set((triangulations(A, Fine => fine))/max)
assert(set(Ftc.Triangulations/max) === regularTris false)
Ffine = secondaryFan(A, Fine => true)
assert(set(Ffine.Triangulations/max) === regularTris true)
assert(#Ffine.Triangulations < #Ftc.Triangulations)

-- The full fan is complete with no overlaps: each weight vector lies in some
-- closed cone, and in at most one open cone.  (Points are in Q-coordinates.)
Q = Ftc.GaleDual
inClosed = (M, t) -> all(flatten entries (M * t), x -> x >= 0)
inOpen = (M, t) -> all(flatten entries (M * t), x -> x > 0)
setRandomSeed 0
weights = for k from 1 to 50 list transpose matrix {for i from 1 to numcols A list random(-100, 100)}
assert all(weights, w -> any(Ftc.Cones, M -> inClosed(M, Q * w)))
assert all(weights, w -> number(Ftc.Cones, M -> inOpen(M, Q * w)) <= 1)
///

TEST /// -- secondaryFan of a complete fan (Homogenize => false), and starts that are errors.
  -- F7: the 7 rays of a complete simplicial fan in R^4.
  F7 = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
  -- the same regular triangulations as topcom (with the regularity test)
  F = secondaryFan(F7, Homogenize => false)
  assert(#F.Triangulations == 17)
  assert(set(F.Triangulations/max) === set((simplicialFans(F7, Fine => false))/max))
  Ff = secondaryFan(F7, Homogenize => false, Fine => true)
  assert(#Ff.Triangulations == 10)
  assert(set(Ff.Triangulations/max) === set((simplicialFans F7)/max))
  -- The support is the cone spanned by the columns of Q: a point Q * lambda
  -- (lambda > 0, random, so not on a wall) is in exactly one open cone, and a
  -- point -Q * lambda is in no closed cone.
  Q = F.GaleDual
  setRandomSeed 1
  inside = for k to 49 list Q * transpose matrix {for i to 6 list random(1, 10^9)}
  outside = for k to 19 list -(Q * transpose matrix {for i to 6 list random(1, 10^9)})
  assert all(inside, t -> number(F.Cones, Z -> all(flatten entries(Z * t), x -> x > 0)) == 1)
  assert all(outside, t -> not any(F.Cones, Z -> all(flatten entries(Z * t), x -> x >= 0)))
  -- A non-regular start is an error (the "mother" triangulation).
  M = transpose matrix {{4,0},{0,4},{0,0},{2,1},{1,2},{1,1}}
  Tm = triangulation(M, {{0,1,4},{1,2,5},{0,2,3},{0,3,4},{1,4,5},{2,3,5},{3,4,5}})
  assert not isRegularTriangulation Tm
  assert(try (secondaryFan Tm; false) else true)
  -- With Fine => true, a non-fine start is an error; with Fine => false it is fine.
  T0 = first select(simplicialFans(F7, Fine => false), T -> not isFine T)
  assert(try (secondaryFan(T0, Fine => true); false) else true)
  assert(#(secondaryFan T0).Triangulations == 17)
///

-*
restart
needsPackage "Triangulations"
*-
///
  -- testing generateTriangulations, and flipGraph (not written yet!)
  -- Let's start with a reflexive polytope of dim 4, with h11=4.
  needsPackage "ReflexivePolytopesDB"
  --tope = (kreuzerSkarke 4)#100
  tope = KSEntry "4 10  M:73 10 N:9 7 H:4,58 [-108] id:100
     1   1   1   0   1   1  -3   1   1  -9
     0   2   0   0   3  -1  -3  -1   4  -6
     0   0   2   0  -1   3  -3   4  -1  -6
     0   0   0   1  -1  -1   1  -1  -1   4
     "
  P = polar convexHull matrix tope
  A = matrix {select(latticePoints P, x -> x != 0)}
  -- Ts = allTriangulations(A, Homogenize => false) -- 24 total here.
  -- for T in Ts list # sort unique flatten max T

  t0 = regularFineTriangulation(A, Homogenize => false) -- calls topcom
  secondaryCone t0
  
  -- assert isWellDefined t0 -- calls topcom
  -- assert isRegularTriangulation t0 -- calls topcom
  -- regularTriangulationWeights t0 
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- wallCircuits with degenerate codim-2 walls (circuit < d+1).
  -- 8 corners of a unit 3-cube as a vector configuration (homogenized to 4
  -- rows by appending 1's).  Each codim-2 face of the triangulation has a
  -- 4-element circuit (a face of the cube), but the (d+1) = 5-element wall
  -- obtained from a pair of adjacent simplices includes one extra
  -- "extension" point whose kernel coordinate is zero.  That extension is
  -- what used to make distinct walls produce the same circuit twice.
  vecs = {{1,1,1,1},{0,1,1,1},{1,0,1,1},{1,1,0,1},{0,0,1,1},{0,1,0,1},{1,0,0,1},{0,0,0,1}}
  maxsimps = {{0,1,2,3},{1,2,3,4},{1,3,4,5},{2,3,4,6},{3,4,5,6},{4,5,6,7}}
  tri = triangulation(vecs, maxsimps)
  assert isWellDefined tri
  assert(transpose matrix vecs == transpose matrix vectors tri)
  assert(#flipCandidates tri == 4)
  assert(#wallCircuits tri == 4)
  -- Each circuit has support of size 4 (one face of the cube).
  assert all(wallCircuits tri, w -> #(w#0) + #(w#1) == 4 and #(w#2) == 8)
  -- secondaryCone returns the reduced inequality matrix in Q-coordinates:
  -- one row per distinct circuit, one column per charge basis vector.
  -- Here d=4, N=8, so the cone lives in R^(8-4) = R^4.
  M = secondaryCone tri
  Q = galeDual tri
  assert(numrows M == 4 and numcols M == 4)
  assert(numrows Q == 4 and numcols Q == 8)
  -- Sign canary: project the regularity weights to charge-lattice coordinates,
  -- then check every facet inequality.
  w = transpose matrix {regularTriangulationWeights tri}
  t = Q * w
  assert all(flatten entries (M * t), x -> x >= 0)
///

-*
  restart
  needsPackage "Triangulations"
*-
TEST /// -- all functions, on a non-acyclic vector configuration.
         -- note: this example corresponds to the rays generated by the lattice points
         --   of a reflexive polytope.
         -- We will need tests of more general fans too.

  -- h11=2, id=2 from KS database.
  vecs = {{-1, -1, 1, 1}, {-1, -1, 1, 2}, {-1, -1, 2, 1}, {-1, 3, -1, -1}, {2, -1, -1, -1}, {-1, 1, 0, 0}}
  A = transpose matrix vecs
  assert(not isPointed posHull A) -- this is not pointed.
  -- This defines a non-acyclic vector configuration.  Let's check that functions work with it.
  t0 = triangulation(A, {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}})
  t1 = triangulation(A, {
          {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 4, 5}, {0, 2, 4, 5},
          {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}})
  t2 = triangulation(A, {{1, 2, 3, 4}, {1, 2, 3, 5}, {1, 2, 4, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}})
  assert all apply({t0, t1, t2}, isWellDefined)
  assert all({t0, t1, t2}, t -> numRows matrix t == numRows A) -- all are vector configurations
  assert(isFine t1)
  assert(not isFine t0 and not isFine t2)
  assert all apply({t0,t1,t2},isRegularTriangulation)

  -- computing all triangulations of the vector configuration from topcom
  Ts = simplicialFans(A, Fine => false)
  assert(set Ts === set{t0, t1, t2})

  -- check basic bistellar operations
  flipCandidates t1
  netList for f in flipCandidates t1 list f => bistellarFlip(t1, f)
  assert(flipNeighbors t1 == {}) -- t1 is fine, but every fine flip would change support
  adj = flipNeighbors(t1, Fine => false)
  assert(set apply(adj, x -> x#1) === set {t0, t2})

  -- non-fine flips from t0 and t2 must find t1 (insertion-flip enumeration in
  -- flipCandidates: sigma ∪ {v} for unused v; here v = 5 from t0, v = 0 from t2).
  adj0 = flipNeighbors(t0, Fine => false)
  assert(member(t1, apply(adj0, x -> x#1)))
  adj2 = flipNeighbors(t2, Fine => false)
  assert(member(t1, apply(adj2, x -> x#1)))

  -- flipGraph(_, Fine => false) reaches all three triangulations from any seed.
  G0 = flipGraph(t0, Fine => false)
  G1 = flipGraph(t1, Fine => false)
  G2 = flipGraph(t2, Fine => false)
  assert(set G0.Triangulations === set {t0, t1, t2})
  assert(set G1.Triangulations === set {t0, t1, t2})
  assert(set G2.Triangulations === set {t0, t1, t2})

  -- oneSimplicialFan handles non-acyclic A; t1 is the only fine
  -- triangulation here, and it is a star fan.
  T = oneSimplicialFan A
  assert isWellDefined T
  assert(T === t1)
  assert(oneStarFan A === t1)

  -- makeFine: starting from t0 (which omits column 5), greedy
  -- support-increasing flips reach t1.
  assert(makeFine t0 === t1)


  -- volumeVector work here? What would this refer to?
  volumeVector t1
  volumeVector t0
  volumeVector t2

  wallCircuits t1
  wallCircuits t0
  secondaryCone t1
  secondaryCone t0
  secondaryCone t2
  -- secondaryFan t1 -- not yet exported/debugged.
///

-*
restart
needsPackage "Triangulations"
*-
BENCHMARK ///
  -- testing generateTriangulations, and flipGraph (not written yet!)
  -- Let's start with a reflexive polytope of dim 4, with h11=4.
  needsPackage "ReflexivePolytopesDB"
  --tope = (kreuzerSkarke 6)#3
  tope = KSEntry "4 15  M:32 15 N:11 10 H:6,27 [-42] id:3
   1   0   1  -1   0   1   0   0  -1   2   3  -2   1  -3  -1
   0   1  -1   1   0   1   0   0   2  -1  -3   1  -2   3  -1
   0   0   0   0   1  -1   0   1   0  -1  -2   2  -1   1   0
   0   0   0   0   0   0   1  -1  -1   1   3  -3   3  -3   0
   "
  P = polar convexHull matrix tope
  A = matrix {select(latticePoints P, x -> x != 0)}
  elapsedTime Ts = allTriangulations(A, Homogenize => false); -- 4900 triangulations, 5.4 sec


  debugLevel = 1
  t0 = Ts_1
  isFine t0
  elapsedTime G = flipGraph(t0, Fine => true); -- 29.1 sec
  assert(#G.Triangulations == 2968)
  assert(#G.Edges == 11844) -- the number produced.  Need to somehow check correctness.

  elapsedTime Ts' = generateTriangulations(t0, Homogenize => false, Fine => false, RegularOnly => true); -- 103 sec

  elapsedTime Gall = flipGraph(t0, Fine => false); -- 71 sec, now 112 sec?
  #Gall.Triangulations == 8387
  #Gall.Edges

  elapsedTime Greg = flipGraph(t0, Fine => false, RegularOnly => true); -- 184 sec
  #Greg.Triangulations == 4900 -- this is great!  Matches topcom
  #Greg.Edges == 17512 -- hmm, used to be 15040 ?  How to check correctness here?

  -- this check uses topcom. 119 sec
  elapsedTime for t in Gall.Triangulations list isRegularTriangulation(t, Strategy => Topcom); -- 151 sec
  elapsedTime for t in Gall.Triangulations list isRegularTriangulation(t, Strategy => Engine); -- 38 sec
  assert(oo === ooo) -- yes, they give the same answer!
  tally ooo -- 4900 regular, 3487 not.

  -- The following two topcom calls crash.  Probably the same problem.
  -- regularFineTriangulation(A, Homogenize => false) -- crashes in topcom
  -- elapsedTime Tsfine = allTriangulations(A, Fine => true, Homogenize => false);
  
  -- TODO: secondary cones
  --       
///

-*
-- raysQ was generated as follows
  needsPackage "StringTorics" -- not allowed to use this here though!!
  tope = KSEntry "4 9  M:13 9 N:23 10 H:20,11 [18] id:6
    1    0    0    0    0   -1   -1    0    2
    0    1    0    0   -1    2    1   -2    0
    0    0    1    0    1    0    1   -1   -1
    0    0    0    1    1   -1   -1    1   -1
    "
  Q = reflexivePolytope tope
  raysQ = rays Q

  restart
  needsPackage "Triangulations"
*-
TEST /// -- methods to find one FRST of a reflexive polytope.
  raysQ = {{-1, -1, -1, -1}, {-1, -1, -1, 0}, {-1, -1, 0, -1}, {-1, 0, -1, 0},
      {-1, 0, 0, -1}, {0, -1, -1, -1}, {0, -1, 2, -1}, {0, 2, -1, 2},
      {1, 1, 1, 2}, {2, 0, 0, -1}, {0, -1, 0, -1}, {0, -1, 1, -1},
      {0, 0, -1, 0}, {0, 0, 0, -1}, {0, 0, 0, 1}, {0, 1, -1, 1},
      {1, 0, 0, -1}, {0, 0, 1, 0}, {0, 1, 0, 1}, {1, 0, 0, 0},
      {1, 0, 1, 0}, {1, 1, 0, 1}}
  A = transpose matrix raysQ
  t = regularFineFanTriangulation A -- should work whenever all columns of A lie on convHull A, and origin is in the interior.
  assert isWellDefined t
  assert isFine t
  assert isRegularTriangulation t
  t1 = someTriangulation A
  t1 == t -- same one...  This is not necessarily true.
  debugLevel = 1
  --elapsedTime allTriangulations(A, Homogenize => false); -- takes a long time!  Not sure how long, or how many there are...
  tris = generateTriangulations(t, Limit => 10);
  #tris == 10
  assert all(tris/isFine)
  -- elapsedTime assert all(tris/isRegularTriangulation) -- 0.6 sec
  -- elapsedTime assert all(tris/isWellDefined) -- 0.6 sec

  -- elapsedTime tris = generateTriangulations(t, Limit => 10000);  -- 256 seconds
  -- #tris == 10000
  -- tris/isFine//tally
  -- tris/isRegularTriangulation//tally -- this is using Topcom by default.
  ///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- isWellDefined: topcom-free, uniform over all configuration types.
  -- Totally cyclic (complete fan) -- the case topcom mishandles.
  -- Fan of P^2: rays e1, e2, -e1-e2; the three 2-cones.
  P2 = transpose matrix {{1,0},{0,1},{-1,-1}}
  assert(not isPointed posHull P2)
  assert isWellDefined triangulation(P2, {{0,1},{1,2},{0,2}})
  assert(not isWellDefined triangulation(P2, {{0,1},{1,2}}))              -- drop a cone: gap
  assert(not isWellDefined triangulation(P2, {{0,1},{1,2},{0,2},{0,1}}))  -- repeated cone

  -- Complete fan in R^3: faces of the octahedron (rays +-e_i).
  Oct = transpose matrix {{1,0,0},{-1,0,0},{0,1,0},{0,-1,0},{0,0,1},{0,0,-1}}
  octTri = {{0,2,4},{0,2,5},{0,3,4},{0,3,5},{1,2,4},{1,2,5},{1,3,4},{1,3,5}}
  assert(not isPointed posHull Oct)
  assert isWellDefined triangulation(Oct, octTri)
  assert(not isWellDefined triangulation(Oct, drop(octTri, 1)))          -- missing a cone: gap

  -- Acyclic (pointed) vector configuration: cone over a square cross-section.
  Pt = transpose matrix {{1,0,0},{1,1,0},{1,0,1},{1,1,1}}
  assert isPointed posHull Pt
  assert isWellDefined triangulation(Pt, {{0,1,2},{1,2,3}})
  assert(not isWellDefined triangulation(Pt, {{0,1,2}}))                 -- gap

  -- Point configuration (homogenized): the unit square.
  V = transpose matrix {{0,0},{1,0},{0,1},{1,1}}
  assert isWellDefined triangulation(V, {{0,1,2},{1,2,3}})
  assert(not isWellDefined triangulation(V, {{0,1,2}}))                  -- half the square: gap
  assert(not isWellDefined triangulation(V, {{0,1,2},{0,1,3}}))          -- overlap
  assert try (triangulation(V, {{0,1,2,3}}); false) else true  -- wrong simplex size: error

  -- The vertex order within a simplex is irrelevant.
  assert isWellDefined triangulation(V, {{0,1,2},{2,1,3}})
  assert isWellDefined triangulation(P2, {{1,0},{2,1},{0,2}})

  -- (A) is needed for point sets too: two triangulations of the square with
  -- edge midpoints that share no walls; their union covers the square twice.
  Sq = transpose matrix {{0,0},{2,0},{0,2},{2,2},{1,0},{0,1},{2,1},{1,2}}
  T1 = {{0,4,5},{1,4,6},{3,6,7},{2,5,7},{4,6,7},{4,5,7}}
  T2 = {{0,1,3},{0,2,3}}
  assert(isWellDefined triangulation(Sq, T1) and isWellDefined triangulation(Sq, T2))
  assert(not isWellDefined triangulation(Sq, T1 | T2))

  -- Cross-check topcom where topcom is reliable (point set).
  assert(isWellDefined triangulation(V, {{0,1,2},{1,2,3}}) == topcomIsTriangulation(V, {{0,1,2},{1,2,3}}))
  assert(isWellDefined triangulation(V, {{0,1,2}}) == topcomIsTriangulation(V, {{0,1,2}}))

  -- Balanced multi-cover: two complete fans of R^2 on six distinct rays
  -- (three each) share no ray, hence no wall, so every wall is locally
  -- balanced.  Each fan is well defined; their union double-covers R^2 and
  -- must be rejected by the cover anchor (step 3).
  M6 = transpose matrix {{1,0},{-1,2},{-1,-2},{0,1},{-2,-1},{2,-1}}
  assert(not isPointed posHull M6)
  assert isWellDefined triangulation(M6, {{0,1},{1,2},{0,2}})
  assert isWellDefined triangulation(M6, {{3,4},{4,5},{3,5}})
  assert(not isWellDefined triangulation(M6, {{0,1},{1,2},{0,2},{3,4},{4,5},{3,5}}))
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- Strategy => Engine (coneInteriorLatticePoint) agrees with topcom.
  debug Triangulations
  -- One variable: gcd {-1} is -1 in Macaulay2, which used to flip the sign.
  assert(coneInteriorLatticePoint matrix {{1}} == {true, {-1}})
  assert(coneInteriorLatticePoint matrix {{-2}} == {true, {1}})
  -- inducesT(T, w): w is strictly inside the secondary cone of T.
  inducesT = (T, w) -> all(flatten entries (secondaryCone T * (galeDual T * transpose matrix {w})), x -> x > 0)
  -- Complete fan: all 19 triangulations of 7 rays in RR^4 (17 regular).
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
  fans = simplicialFans(F, Fine => false, RegularOnly => false)
  regE = fans/(T -> isRegularTriangulation(T, Strategy => Engine))
  assert(regE == fans/(T -> isRegularTriangulation(T, Strategy => Topcom)))
  assert(17 == number(regE, identity))
  wts = fans/(T -> regularTriangulationWeights(T, Strategy => Engine))
  assert all(#fans, i -> if regE#i then inducesT(fans#i, wts#i) else wts#i === null)
  -- Point set: a non-regular triangulation (the "mother of all examples").
  A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
  Tnr = triangulation(A, {{0,1,2},{1,3,5},{2,3,4},{0,1,5},{0,2,4},{3,4,5},{1,2,3}})
  assert(not isRegularTriangulation(Tnr, Strategy => Engine))
  assert(regularTriangulationWeights(Tnr, Strategy => Engine) === null)
  assert(regularTriangulationWeights(Tnr, Strategy => Topcom) === null)
///

TEST /// -- Strategy => Engine agrees with topcom on triangulations that are not fine.
  -- The "mother of all examples" plus an interior point: 56 triangulations,
  -- 18 fine; the secondary cones of the others have an inequality for the
  -- unused point.  46 are regular, 4 are neither fine nor regular.
  A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2},{0,0}}
  Ts = triangulations(A, Fine => false, RegularOnly => false)
  assert(#Ts == 56 and number(Ts, isFine) == 18)
  regE = Ts/(T -> isRegularTriangulation(T, Strategy => Engine))
  assert(regE == Ts/(T -> isRegularTriangulation(T, Strategy => Topcom)))
  assert(number(regE, identity) == 46)
  assert(number(#Ts, i -> not regE#i and not isFine Ts#i) == 4)
  -- secondaryCone with a GaleDual that is not a basis of the lattice of
  -- relations: 2Q gives the same answers (this used to be wrong)
  debug Triangulations  -- for coneInteriorLatticePoint
  Q2 = 2 * galeDual matrix first Ts
  assert(regE == Ts/(T -> (coneInteriorLatticePoint(- secondaryCone(T, GaleDual => Q2)))#0))
  -- regularTriangulationWeights: integer heights orthogonal to the row space
  -- of the configuration, inducing T (strictly inside its secondary cone)
  M = matrix first Ts; Q = galeDual M;
  for i from 0 to #Ts - 1 do if regE#i then (
      w := transpose matrix {regularTriangulationWeights Ts#i};
      assert(M * w == 0);
      assert all(flatten entries (secondaryCone Ts#i * (Q * w)), x -> x > 0))
///

TEST /// -- randomTriangulation: the walk is (nearly) uniform, and respects Fine, RegularOnly, star.
  setRandomSeed 1
  -- the 18 triangulations of the "mother of all examples"; the number C(T)
  -- of candidate circuits varies from 3 to 9, so without the Metropolis test
  -- the walk would visit some triangulations 3 times as often as others
  A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
  allA = triangulations(A, Fine => false, RegularOnly => false)
  assert(#allA == 18)
  counts = new MutableHashTable
  T = first allA
  for i from 1 to 9000 do (
      T = randomTriangulation(T, Steps => 1, Fine => false, RegularOnly => false);
      counts#(max T) = (if counts#?(max T) then counts#(max T) else 0) + 1)
  vals = apply(allA, T -> if counts#?(max T) then counts#(max T) else 0)
  assert(#keys counts == 18)
  assert(min vals > 0.7 * 9000/18 and max vals < 1.3 * 9000/18)
  -- RegularOnly, Fine
  T = randomTriangulation(A, RegularOnly => true, Steps => 200)
  assert(isWellDefined T and isRegularTriangulation T)
  A2 = transpose matrix {{0,0},{1,0},{0,1},{2,0},{0,2},{1,1},{2,1},{1,2}}
  T = randomTriangulation(A2, RegularOnly => false, Steps => 200)
  assert(isWellDefined T and isFine T)
  -- reproducible
  setRandomSeed 7; a = randomTriangulation(A2, Steps => 30)
  setRandomSeed 7; b = randomTriangulation(A2, Steps => 30)
  assert(max a == max b)
  -- fans and star triangulations: the vertices of a cube (46 fine regular
  -- star triangulations, which are also its fine regular fans)
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
  Ss = apply(40, i -> randomStarFan(C, Steps => 30))
  assert all(Ss, S -> isWellDefined S and isFine S and refinesFaceFan S and isRegularTriangulation S)
  assert(#unique(Ss/max) > 15)
  Fs = apply(10, i -> randomSimplicialFan(C, Steps => 30))
  assert all(Fs, F -> isWellDefined F and isFine F and isRegularTriangulation F)
  -- no fine star triangulation: the column (1,0) is inside the convex hull
  assert(randomStarFan(transpose matrix {{2,0},{0,2},{-2,-2},{1,0}}) === null)
///

TEST /// -- randomStarFan T, randomSimplicialFan T: continuing one walk
  setRandomSeed 1
  -- 32 fine regular fans on these 10 vectors, 8 of them star fans
  P = transpose matrix {{1,0,0},{0,1,0},{0,0,1},{-1,-1,-1},{1,1,0},{0,1,1},{1,0,1},{-1,0,0},{0,-1,0},{0,0,-1}}
  starP = set((starFans P)/max)
  assert(#starP == 8)
  -- walk(f, T, n): n steps of T = f T, the triangulations visited
  walk = (f, T, n) -> for i from 1 to n list (T = f(T, Steps => 5))
  Ss = walk(randomStarFan, randomStarFan P, 60)
  assert(set(Ss/max) === starP)  -- stays among the star fans, and visits all
  -- randomTriangulation does not keep to the star fans
  Ts = walk(randomTriangulation, first Ss, 60)
  assert(#select(Ts, T -> not refinesFaceFan T) > 0)
  assert all(Ts, T -> isFine T and isRegularTriangulation T)
  Fs = walk(randomSimplicialFan, randomSimplicialFan P, 60)
  assert(isSubset(set(Fs/max), set((simplicialFans P)/max)) and #unique(Fs/max) > 16)
  -- Fine => false: from a star fan not using the center of a face of the
  -- cube, the walk visits both fine and non-fine star fans.  (Fine must be
  -- given each time: by default it is isFine T, so after reaching a fine
  -- fan the walk would stay among the fine ones.)
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
  C9 = C | matrix {{1},{0},{0}}
  F0 = triangulation(C9, max oneStarFan C, Homogenize => false)
  assert(refinesFaceFan F0 and not isFine F0)
  T = F0
  Gs = for i from 1 to 60 list (T = randomStarFan(T, Steps => 5, Fine => false))
  assert isSubset(set(Gs/max), set((starFans(C9, Fine => false))/max))
  assert(any(Gs, isFine) and any(Gs, T -> not isFine T))
  -- a fan that is not a star fan
  F1 = first select(simplicialFans P, T -> not refinesFaceFan T)
  assert(try (randomStarFan F1; false) else true)
///

TEST /// -- flip data after a flip: updated from the parent's data, the same as from scratch
  debug Triangulations
  -- sameAsFromScratch T: the flip data of T (built from its parent's data, if
  -- T was made by a flip) equals the flip data built from scratch (the apexes
  -- of a facet can be listed in another order)
  sameAsFromScratch = T -> (
      D := flipData T;
      E := newFlipData(matrix T, max T);
      applyValues(hashTable pairs D#"facets", sort) === applyValues(hashTable pairs E#"facets", sort) and
      hashTable pairs D#"candidates" === hashTable pairs E#"candidates" and
      D#"unused" === E#"unused");
  -- walk(T, n, fine): n random flips from T (fine: only those keeping the
  -- support), checking sameAsFromScratch at each step.  Returns, for each step
  -- whose flip data was built by the update (not from scratch), the number of
  -- unused columns (if > 0, the insertion walls were updated too).
  walk = (T, n, fine) -> (
      for i to n - 1 list (
          cs := flipCircuits(T, fine);
          T1 := bistellarFlip(T, cs#(random(#cs)));
          if T1 === null then continue;
          updated := T1.cache#?"flipChange";
          assert sameAsFromScratch T1;
          T = T1;
          if updated then #((flipData T)#"unused") else continue));
  setRandomSeed 1;
  G = transpose matrix flatten for i to 3 list for j to 3 list {i,j};  -- 4 x 4 grid
  assert(#walk(oneTriangulation(G, Fine => true), 30, true) > 0)
  -- not fine: some flips change the support (flip data from scratch), and
  -- some updates have unused columns
  assert any(walk(oneTriangulation(G, Fine => false), 30, false), k -> k > 0)
  A6 = transpose matrix {{-1,-1,-1,-1},{-1,-1,-1,0},{-1,0,-1,0},{-1,0,0,1},{0,-1,-1,-1},
      {0,-1,0,-1},{0,1,-1,0},{0,1,2,2},{1,0,-1,-1},{1,0,2,0}};  -- 10 rays, h11 = 6
  assert(#walk(oneSimplicialFan(A6, Fine => false), 40, false) > 0)
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- refinesFaceFan: the fans of star triangulations of the vectors and the origin.
  -- Square with two edge midpoints: fans that do and do not refine the face fan.
  S = transpose matrix {{1,1},{-1,1},{-1,-1},{1,-1},{1,0},{0,1}}
  assert refinesFaceFan triangulation(S, {{0,4},{0,5},{1,5},{1,2},{2,3},{3,4}})  -- fine
  assert refinesFaceFan triangulation(S, {{0,4},{0,1},{1,2},{2,3},{3,4}})        -- skips (0,1)
  assert(not refinesFaceFan triangulation(S, {{4,5},{1,5},{1,2},{2,3},{3,4}}))   -- cone {(1,0),(0,1)}
  assert refinesFaceFan oneStarFan S
  -- Cube vertices: the star triangulations of the points and the origin, with
  -- the origin dropped, are exactly the fans that refine the face fan (2^6 of them).
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
  fans = simplicialFans(C, Fine => false, RegularOnly => false)
  -- the origin is column 8
  pts = triangulations(C | map(ZZ^3, ZZ^1, 0), Fine => false, RegularOnly => false)
  viaPoints = set for T in pts list (
      if all(max T, s -> member(8, s)) then sort apply(max T, s -> delete(8, s)) else continue)
  viaFans = set for T in fans list if refinesFaceFan T then max T else continue
  assert(#viaFans == 64 and viaPoints === viaFans)
  -- The origin must be in the interior of the convex hull of the vectors.
  assert try (refinesFaceFan triangulation(transpose matrix {{0,0},{1,0},{0,1}}, {{0,1,2}}); false) else true
  assert try (refinesFaceFan triangulation(transpose matrix {{1,0},{0,1}}, {{0,1}}); false) else true
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- triangulations: all triangulations with the requested properties.
  -- sameAsFiltered(X, h): for each choice of Fine and RegularOnly, triangulations
  -- gives exactly the triangulations in the full list with those properties.
  sameAsFiltered = (X, h) -> (
      everything := triangulations(X, Homogenize => h, Fine => false, RegularOnly => false);
      all({false, true}, f -> all({false, true}, r -> (
          got := set((triangulations(X, Homogenize => h, Fine => f, RegularOnly => r))/max);
          want := set((select(everything, T -> (not f or isFine T) and (not r or isRegularTriangulation T)))/max);
          got === want))))
  -- Point set (the default includes the non-regular triangulations).
  A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
  assert(#triangulations(A, Fine => false, RegularOnly => false) == 18)
  assert(set((triangulations(A, Fine => false, RegularOnly => false))/max) === set((allTriangulations(A, RegularOnly => false, ConnectedToRegular => false))/max))
  assert sameAsFiltered(A, true)
  -- Complete fan: 19 fans, 17 regular, 12 fine, 10 fine and regular.
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
  assert({19,17,12,10} == apply({(false,false),(false,true),(true,false),(true,true)},
          fr -> #triangulations(F, Homogenize => false, Fine => fr#0, RegularOnly => fr#1)))
  assert sameAsFiltered(F, false)
  -- ConnectedToRegular overrides the method, not the answer (here).
  regA = set((triangulations(A, Fine => false))/max)
  assert(regA === set((triangulations(A, Fine => false, ConnectedToRegular => false))/max))
  regF = set((triangulations(F, Homogenize => false, Fine => false))/max)
  assert(regF === set((triangulations(F, Homogenize => false, Fine => false, ConnectedToRegular => true))/max))
  -- No triangulations: the columns do not span; or no fine one (parallel vectors).
  assert(triangulations(transpose matrix {{1,0,0},{0,1,0}}, Homogenize => false) == {})
  P = transpose matrix {{1,0},{2,0},{0,1},{-1,-1}}
  assert(triangulations(P, Homogenize => false, Fine => true) == {})
  assert(#triangulations(P, Homogenize => false, Fine => false, RegularOnly => false) == 2)
  -- All the triangulations found share one matrix: a marker put in the
  -- (mutable) cache of the first one's matrix is seen by all the others.
  -- (=== would not do: equal matrices are === even if they are distinct.)
  sharesData = Ts -> (
      marker := symbol marker;
      (matrix first Ts).cache#marker = Ts;
      all(Ts, T -> (matrix T).cache#?marker and (matrix T).cache#marker === Ts))
  assert sharesData triangulations(A, Fine => false, RegularOnly => false)
  assert sharesData triangulations(F, Homogenize => false, Fine => false)
  -- A repeated point: no fine triangulation either (topcom's regular search
  -- returns a non-fine one here, so this is checked before calling topcom).
  Rep = transpose matrix {{0,0},{1,0},{0,1},{1,0}}
  assert(triangulations Rep == {} and triangulations(Rep, RegularOnly => false) == {})
  -- When must a fine triangulation exist (used only if topcom returns nothing)?
  debug Triangulations
  assert(not mustHaveTriangulation(P, true))   -- (1,0) and (2,0)
  assert mustHaveTriangulation(P, false)
  assert(not mustHaveTriangulation(transpose matrix {{1,0},{0,0},{0,1},{-1,-1}}, true))  -- zero column
  assert mustHaveTriangulation(F, true)
  assert mustHaveTriangulation(transpose matrix {{1,0},{-2,0},{0,1},{0,-1}}, true)  -- opposite is fine
  assert mustHaveTriangulation(transpose matrix {{1/2,0},{0,1},{-1,-1}}, true)      -- over QQ
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- oneTriangulation: one regular (and fine, if asked) triangulation.
  debug Triangulations
  -- good(T, fine): T is a regular triangulation, and fine if asked.
  good = (T, fine) -> T =!= null and isWellDefined T and isRegularTriangulation T and (not fine or isFine T)
  -- Point set, and the cube with the center of a face, where topcom's
  -- fine triangulation (points2finetriang) returns invalid output.
  A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
  assert(good(oneTriangulation(A, Fine => false), false) and good(oneTriangulation A, true))
  C9 = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0}}
  assert good(oneTriangulation(C9, Fine => true), true)
  -- As vectors: a fine fan, refining the face fan.
  T = oneTriangulation(C9, Homogenize => false, Fine => true)
  assert(good(T, true) and refinesFaceFan T)
  -- Pointed vector configuration; 7 rays in RR^4 (complete fan).
  Pt = transpose matrix {{1,0,0},{1,1,0},{1,0,1},{1,1,1},{2,1,1}}
  assert good(oneTriangulation(Pt, Homogenize => false, Fine => true), true)
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
  assert good(oneTriangulation(F, Homogenize => false, Fine => true), true)
  -- Totally cyclic with a column inside the convex hull: it must be pulled in.
  TC = transpose matrix {{2,2},{-2,2},{-2,-2},{2,-2},{1,0}}
  assert good(oneTriangulation(TC, Homogenize => false, Fine => true), true)
  -- A half plane: neither pointed nor totally cyclic.
  HP = transpose matrix {{1,0},{-1,0},{0,1}}
  assert good(oneTriangulation(HP, Homogenize => false, Fine => true), true)
  -- No fine triangulation: parallel vectors, a zero vector, a repeated point.
  P = transpose matrix {{1,0},{2,0},{0,1},{-1,-1}}
  Z = transpose matrix {{1,0},{0,0},{0,1},{-1,-1}}
  Rep = transpose matrix {{0,0},{1,0},{0,1},{1,0},{1,1}}
  assert(oneTriangulation(P, Homogenize => false, Fine => true) === null)
  assert(oneTriangulation(Z, Homogenize => false, Fine => true) === null)
  assert(oneTriangulation(Rep, Fine => true) === null)
  assert(good(oneTriangulation(P, Homogenize => false, Fine => false), false) and good(oneTriangulation(Rep, Fine => false), false))
  -- The columns do not span.
  assert(oneTriangulation(transpose matrix {{1,0,0},{0,1,0}}, Homogenize => false) === null)
  -- Pulling a vector on a face shared by two cones subdivides both: the fan of
  -- P^3 (rays e1, e2, e3, -e1-e2-e3), and v = e1+e2 on the face {e1, e2}.
  P3 = matrix {{1,0,0,-1,1},{0,1,0,-1,1},{0,0,1,-1,0}}
  pulled = pullVector(P3, {{0,1,2},{0,1,3},{0,2,3},{1,2,3}}, 4)
  assert(set pulled === set {{1,2,4},{0,2,4},{1,3,4},{0,3,4},{0,2,3},{1,2,3}})
  assert isWellDefined triangulation(P3, pulled)
  -- Random point sets and vector configurations.
  setRandomSeed 11
  for k to 12 do (
      R := random(ZZ^3, ZZ^9, Height => 4);
      h := odd k;
      M := if h then augment R else R;
      if rank M < numRows M then continue;
      assert good(oneTriangulation(R, Homogenize => h, Fine => false), false);
      if mustHaveTriangulation(M, true) then assert good(oneTriangulation(R, Homogenize => h, Fine => true), true)
      else assert(oneTriangulation(R, Homogenize => h, Fine => true) === null))
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- constructors no longer use topcom's fine triangulation; makeFine.
  -- good(T, fine): T is a regular triangulation, and fine if asked.
  good = (T, fine) -> T =!= null and isWellDefined T and isRegularTriangulation T and (not fine or isFine T)
  -- The cube with the center of a face: topcom's fine triangulation is invalid here.
  C9 = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0}}
  assert good(regularFineTriangulation C9, true)
  assert good(regularFineTriangulation(C9, Homogenize => false), true)
  T = regularFineFanTriangulation C9
  assert(good(T, true) and refinesFaceFan T)
  assert good(someTriangulation C9, true)
  star = regularFineStarTriangulation C9  -- the origin is the new column 9
  assert good(triangulation(C9 | map(ZZ^3, ZZ^1, 0), star), true)
  -- makeFine adds the missing columns by stellar subdivisions, keeping regularity:
  -- the 5 x 5 grid, starting from a triangulation of its 4 corners.
  sq = transpose matrix flatten for i from 0 to 4 list for j from 0 to 4 list {i,j}
  T0 = triangulation(sq, {{0,4,24},{0,20,24}})
  assert(good(T0, false) and not isFine T0)
  assert good(makeFine T0, true)
  -- No fine triangulation: makeFine is an error.
  P = transpose matrix {{1,0},{2,0},{0,1},{-1,-1}}
  assert try (makeFine triangulation(P, {{0,2},{2,3},{0,3}}); false) else true
  -- pullColumns (used by makeFine, fast for many columns) gives the same
  -- triangulation as pulling the columns one at a time with pullVector.
  debug Triangulations
  samePulls = (M, tri) -> (
      vs := toList(0 .. numColumns M - 1) - set flatten tri;
      oneByOne := tri; scan(vs, v -> oneByOne = pullVector(M, oneByOne, v));
      sortTriangulation pullColumns(M, tri, vs) === sortTriangulation oneByOne)
  assert samePulls(augment sq, max T0)
  setRandomSeed 5
  for k to 5 do (
      R := random(ZZ^3, ZZ^14, Height => 3);  -- small entries: points on common faces
      h := even k;
      T := oneTriangulation(R, Homogenize => h, Fine => false);
      if T =!= null and mustHaveTriangulation(matrix T, true) then assert samePulls(matrix T, max T))
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- regularities, wallRows, coneInteriorLatticePoints: regularity of many triangulations at once.
  debug Triangulations
  -- the same answers as isRegularTriangulation, one at a time
  agree = Ts -> regularities Ts === apply(Ts, T -> isRegularTriangulation T)
  M6 = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}  -- 18 triangulations, 16 regular
  Ts = triangulations(M6, Fine => false, RegularOnly => false)
  assert(#Ts == 18 and #select(regularities Ts, identity) == 16 and agree Ts)
  assert agree triangulations(promote(M6, QQ) * (1/3), Fine => false, RegularOnly => false)
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}  -- a complete fan
  assert agree triangulations(F, Homogenize => false, Fine => false, RegularOnly => false)
  -- points in the interior (unused points: insertion walls)
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{0,0,0},{1,0,0}}
  assert agree triangulations(C, Fine => false, RegularOnly => false)
  assert(regularities {} == {})
  -- the answers of coneInteriorLatticePoints are certified, also those from a shared certificate
  (G, rowLists) = wallRows(matrix first Ts, Ts/max)
  rs = coneInteriorLatticePoints(- G, rowLists)
  assert all(#rs, i -> (
          S := rowLists#i; r := rs#i; A := (- G)^S;
          if r#0 then all(flatten entries(A * transpose matrix {r#1}), a -> a < 0)
          else all(r#1, y -> y >= 0) and any(r#1, y -> y > 0) and matrix {r#1} * A == 0))
///

TEST /// -- simplicialFans, oneSimplicialFan, starFans, oneStarFan.
  -- good(T, fine): T is a regular triangulation, and fine if asked.
  good = (T, fine) -> T =!= null and isWellDefined T and isRegularTriangulation T and (not fine or isFine T)
  -- simplicialFans is triangulations on the vector configuration (fine, regular by default).
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
  assert(#simplicialFans F == 10 and #simplicialFans(F, Fine => false, RegularOnly => false) == 19)
  assert good(oneSimplicialFan F, true)
  -- Star triangulations of the cube vertices and the origin, as fans: the same
  -- as the fans refining the face fan.  46 are regular (64 in all).
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
  stars = starFans C
  assert(#stars == 46)
  assert(set(stars/max) === set((select(simplicialFans C, refinesFaceFan))/max))
  assert all(stars, T -> refinesFaceFan T and isRegularTriangulation T and isFine T)
  T = oneStarFan C
  assert(good(T, true) and refinesFaceFan T)
  -- With RegularOnly (the default), starFans is a flip walk.
  -- Compare with topcom's regular triangulations of A + origin that are star.
  starViaTopcom = (A, fine) -> (
      n := numColumns A;
      A0 := A | matrix(ring A, toList(numRows A : {0}));
      set for T in triangulations(A0, Fine => fine, RegularOnly => true) list (
          if all(max T, s -> member(n, s)) then sort apply(max T, s -> delete(n, s)) else continue))
  sameAsTopcom = (A, fine) -> set((starFans(A, Fine => fine))/max) === starViaTopcom(A, fine)
  assert(sameAsTopcom(C, true) and sameAsTopcom(C, false))
  -- The 8 vertices of a reflexive 4-polytope (the first one at h11 = 6 in the
  -- Kreuzer-Skarke list; it has more lattice points): 22 fine ones.
  P = transpose matrix {{-1,-1,0,0},{-1,-1,1,0},{-1,1,-1,-1},{-1,1,-1,0},{0,-1,0,0},{1,-1,0,1},{1,0,1,1},{1,1,0,-1}}
  assert(#starFans P == 22 and sameAsTopcom(P, true) and sameAsTopcom(P, false))
  -- The boundary of the 3 x 3 square: 16 star triangulations, 1 of them fine.
  S8 = transpose matrix {{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}}
  assert(#starFans(S8, Fine => false, RegularOnly => false) == 16)
  assert(#starFans S8 == 1)
  -- A column in the interior of the convex hull is in no star triangulation.
  TC = transpose matrix {{2,2},{-2,2},{-2,-2},{2,-2},{1,0}}
  assert(starFans TC == {} and oneStarFan TC === null)
  assert good(oneStarFan(TC, Fine => false), false)
  -- The origin must be in the interior of the convex hull, and not a column.
  assert try (starFans transpose matrix {{1,0},{0,1},{1,1}}; false) else true
  assert try (oneStarFan transpose matrix {{1,0},{0,0},{0,1},{-1,-1}}; false) else true
///

TEST /// -- starFanToTriangulation, starTriangulationToFan.
  -- isSameObject(X, Y): X and Y are the same object, not just equal (a mark
  -- put in the cache of X is seen in the cache of Y)
  isSameObject = (X, Y) -> (
      X.cache#"test mark" = true;
      r := Y.cache#?"test mark";
      remove(X.cache, "test mark");
      r)
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
  -- all the star fans of the cube, and their star triangulations
  Fs = starFans(C, RegularOnly => false);
  Ts = apply(Fs, starFanToTriangulation);
  assert(#Fs == 64)
  assert all(Ts, T -> isWellDefined T and isStar T)
  assert all(Ts, T -> isSameObject(matrix T, matrix first Ts))
  assert all(#Fs, i -> isSameObject(starTriangulationToFan Ts#i, Fs#i))
  assert all(#Fs, i -> isRegularTriangulation Fs#i == isRegularTriangulation Ts#i)
  -- the star triangulations of the cube and its center, from topcom
  C0 = C | matrix {{0},{0},{0}}
  starTs = select(triangulations(C0, RegularOnly => false), isStar);
  assert(set(starTs/max) === set(Ts/max))
  Gs = apply(starTs, starTriangulationToFan);
  assert all(Gs, F -> refinesFaceFan F and isSameObject(matrix F, matrix first Gs))
  assert all(#Gs, i -> isSameObject(starFanToTriangulation Gs#i, starTs#i))
  -- after a flip of the triangulation, the fan is on the original matrix
  F = oneStarFan C
  T = starFanToTriangulation F
  F1 = starTriangulationToFan bistellarFlip(T, first flipCandidates T)
  assert(isSameObject(matrix F1, C) and refinesFaceFan F1 and max F1 =!= max F)
  -- errors
  S = transpose matrix {{1,1},{-1,1},{-1,-1},{1,-1},{1,0},{0,1}}
  notStarFan = triangulation(S, {{4,5},{1,5},{1,2},{2,3},{3,4}})  -- cone {(1,0),(0,1)}
  assert try (starFanToTriangulation notStarFan; false) else true
  assert try (starFanToTriangulation T; false) else true    -- not a fan
  assert try (starTriangulationToFan F; false) else true    -- not a point set
  assert try (starTriangulationToFan first select(triangulations(C0, RegularOnly => false), T -> not isStar T); false) else true
  originOnBoundary = triangulation(transpose matrix {{1,0},{0,1},{-1,1},{0,0}}, {{0,1,3},{1,2,3}})
  assert try (starTriangulationToFan originOnBoundary; false) else true
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- Limit: a flip walk instead of topcom's enumeration.
  -- sameAsTopcom(f, X): with a large Limit, the walk gives the same answer as
  -- without Limit, for each choice of Fine and RegularOnly.
  sameAsTopcom = (f, X) -> all({false, true}, fine -> all({false, true}, reg -> (
      walk := set((f(X, Fine => fine, RegularOnly => reg, Limit => 100000))/max);
      walk === set((f(X, Fine => fine, RegularOnly => reg))/max))))
  A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1}}
  assert sameAsTopcom(triangulations, A)
  assert sameAsTopcom(simplicialFans, F)
  S8 = transpose matrix {{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1},{1,-1}}
  assert sameAsTopcom(starFans, S8)
  -- A small Limit: that many, with the requested properties.
  Ts = triangulations(A, Fine => true, RegularOnly => true, Limit => 4)
  assert(#Ts == 4 and all(Ts, T -> isWellDefined T and isFine T and isRegularTriangulation T))
  Ts = simplicialFans(F, Limit => 3)
  assert(#Ts == 3 and all(Ts, T -> isWellDefined T and isFine T and isRegularTriangulation T))
  Ts = starFans(C, Limit => 5)
  assert(#Ts == 5 and all(Ts, T -> refinesFaceFan T and isFine T and isRegularTriangulation T))
  assert(triangulations(A, Limit => 0) == {})
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- (A, tri) forms are the same as the Triangulation forms of triangulation(A, tri).
  -- Point set: the unit square.
  V = transpose matrix {{0,0},{1,0},{0,1},{1,1}}
  triV = {{0,1,2},{1,2,3}}
  TV = triangulation(V, triV)
  -- Complete fan: 7 rays in RR^4 (12 fine fans, 10 of them regular).
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
  fans = simplicialFans(F, RegularOnly => false)
  assert(#fans == 12)
  -- sameAnswers(A, tri): each (A, tri) form agrees with the form on triangulation(A, tri).
  sameAnswers = (A, tri) -> (
      T := triangulation(A, tri);
      isFine(A, tri) == isFine T
      and isStar(A, tri) == isStar T
      and flipCandidates(A, tri) == flipCandidates T
      and wallCircuits(A, tri) == wallCircuits T
      and secondaryCone(A, tri) == secondaryCone T
      and volumeVector(A, tri) == volumeVector T
      and isRegularTriangulation(A, tri) == isRegularTriangulation T
      and isRegularTriangulation(A, tri, Strategy => Engine) == isRegularTriangulation(T, Strategy => Engine)
      )
  assert sameAnswers(V, triV)
  assert all(fans/max, tri -> sameAnswers(F, tri))
  -- With topcom, the (A, tri) form used to homogenize fans, giving wrong answers.
  assert(10 == #select(fans/max, tri -> isRegularTriangulation(F, tri)))
  assert(10 == #select(fans/max, tri -> isRegularTriangulation(F, tri, Strategy => Engine)))
  -- flipGraph on (A, tri) needs no Homogenize option for fans.
  tri0 = max first fans
  G = flipGraph(F, tri0)
  assert(#G.Triangulations == 12)
  GV = flipGraph(V, triV, Fine => false)
  assert(#GV.Triangulations == 2)
  -- An explicit Homogenize must agree with the simplex size.
  assert try (flipGraph(F, tri0, Homogenize => true); false) else true
  -- Malformed input is an error, e.g. an index out of range.
  assert try (isFine(V, {{0,1,2},{0,1,7}}); false) else true
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- triangulationProblem: the reason a list of simplices is not a triangulation.
  debug Triangulations
  -- reason(A, tri): the message for tri, at the (Matrix, List) level
  -- (point set if each simplex has numRows A + 1 elements).
  reason = (A, tri) -> (
      d := numRows A;
      M := if #tri > 0 and all(tri, t -> #t == d+1) then augment A else A;
      triangulationProblem(M, tri))
  -- hasReason(A, tri, s): the message for tri exists and contains s.
  hasReason = (A, tri, s) -> (p := reason(A, tri); p =!= null and match(s, p))

  V = transpose matrix {{0,0},{1,0},{0,1},{1,1}}  -- unit square
  P2 = transpose matrix {{1,0},{0,1},{-1,-1}}      -- fan of P^2
  Sq = transpose matrix {{0,0},{2,0},{0,2},{2,2},{1,0},{0,1},{2,1},{1,2}}
  T1 = {{0,4,5},{1,4,6},{3,6,7},{2,5,7},{4,6,7},{4,5,7}}
  T2 = {{0,1,3},{0,2,3}}

  -- triangulations: no message
  assert(reason(V, {{0,1,2},{1,2,3}}) === null)
  assert(reason(P2, {{0,1},{1,2},{0,2}}) === null)
  assert(reason(Sq, T1) === null and reason(Sq, T2) === null)

  -- one test per kind of failure
  assert hasReason(V, {}, "empty")
  assert hasReason(V, {{0,1,2},{1,2}}, "should have")              -- mixed sizes
  assert hasReason(V, {{-1,0,1}}, "outside the range")              -- used to pass
  assert hasReason(V, {{0,1,4}}, "outside the range")
  assert hasReason(P2, {{0,1},{1,2},{0,2},{1,0}}, "more than once")
  assert hasReason(transpose matrix {{0,0},{1,0},{2,0},{0,1}}, {{0,1,2},{1,2,3}}, "dependent")
  assert hasReason(V, {{0,1,2}}, "gap")
  assert hasReason(P2, {{0,1},{1,2}}, "gap")
  assert hasReason(V, {{0,1,2},{0,1,3}}, "overlap")
  assert hasReason(Sq, T1 | T2, "more than once")                   -- (A)

  -- the messages name the simplices and the facet involved
  assert(reason(V, {{0,1,2},{0,1,3}}) ==
      "simplices {0, 1, 2} and {0, 1, 3} lie on the same side of their common facet {0, 1} (they overlap)")

  -- isWellDefined prints the reason when debugLevel > 0, and still returns false
  debugLevel = 1
  assert(not isWellDefined triangulation(V, {{0,1,2}}))
  debugLevel = 0
///

-*
restart
needsPackage "Triangulations"
*-
TEST /// -- bad triangulations of the square: topcom and isWellDefined agree.
  -- T3 (a 4-vertex "simplex") is rejected by topcom; triangulation gives an error.
  debug needsPackage "Triangulations"
  V = transpose matrix {{0,0},{1,0},{0,1},{1,1}}
  T1 = {{0,1,2}}          -- half the square: gap
  T2 = {{0,1,2},{0,1,3}}  -- overlap
  T3 = {{0,1,2,3}}        -- wrong simplex size
  for T in {T1, T2, T3} do assert(not topcomIsTriangulation(V, T))
  for T in {T1, T2} do assert(not isWellDefined triangulation(V, T))
  assert try (triangulation(V, T3); false) else true
///

-*
restart
needsPackage "Triangulations"
*-
TEST ///
  myrays = {{-1, 0, -1, 1}, {-1, 0, -1, 2}, {-1, 1, -1, 1}, {-1, 1, 1, 0}, {2, -1, -1, -1}, {2, -1, 3, -3}, {2, -1, 1, -2}}
  tri = {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 5}, {0, 1, 4, 6}, {0, 1, 5, 6}, {0, 2, 3, 4}, {0, 3, 4, 6}, {0, 3, 5, 6}, {1, 2, 3, 4}, {1, 3, 4, 6}, {1, 3, 5, 6}}
  t = triangulation(myrays, tri)
  assert isWellDefined t
  assert isFine t
  assert isRegularTriangulation t
  wallAns = set {
    {{0, 1, 3, 4}, {2}, {1, 1, -1, 3, 2, 0, 0}},
    {{0, 1, 2, 5}, {3}, {1, 1, 3, -1, 0, 2, 0}},
    {{0, 1, 2, 6}, {4}, {1, 1, 2, 0, -1, 0, 3}},
    {{0, 1, 3, 6}, {5}, {1, 1, 0, 2, 0, -1, 3}},
    {{4, 5}, {6}, {0, 0, 0, 0, 1, 1, -2}},
    {{0, 1, 3, 4, 6}, {}, {1, 1, 0, 2, 1, 0, 1}},
    {{2, 6}, {3, 4}, {0, 0, 1, -1, -1, 0, 1}}
    }
  assert(set wallCircuits t === wallAns)
  -- The 7 wall inequalities include redundant ones: the secondary cone
  -- {t : Mc*t >= 0} has 4 facets, one for each regular flip of t.
  Mc = secondaryCone t
  assert(numrows Mc == 7)
  assert(numrows halfspaces coneFromHData(-Mc) == 4)
  assert(#select(flipNeighbors(t, Fine => false), n -> isRegularTriangulation n#1) == 4)
-*
  secC = coneFromHData M
  peek secC.cache
  rays secC
  debug Core
  rawLatticePoints(M, zerovec, bound, ...
  
  matrix map(ZZ, rawLatticePoints(raw(-M), raw map(ZZ^7, ZZ^1, splice{7:{1}}), 1, 1000, 100000))
  entries transpose (M * oo)
  select(oo, x -> all(x, a -> a >= 1))

  secC1 = secondaryCone t
  --
  drop(flatten entries matrix map(RR_53, rawConeInteriorPoint(raw (-secC1))), 2)
  lift(matrix{2 * oo}, QQ)
  

  -- let's check on weights for this secondary cone.
  regularTriangulationWeights
  topcomRegularTriangulationWeights
  topcomRegularTriangulationWeights t
  w = {1, 0, 2, 0, 1, 0, 0} -- value from topcom
  regularSubdivision(transpose matrix myrays, matrix{w}) -- totally wrong for fans...
  (transpose matrix myrays) || matrix {w}
  convexHull oo
  topcomRegularTriangulation
*-
///
TEST /// -- shareCells: triangulations of one configuration share their cells
debug Triangulations -- for shareCells etc. (outside the block: there it has no effect)
-- skipped if the engine does not have rawRegularTriangulation
if Core#"private dictionary"#?"rawRegularTriangulation" then (
  -- each cell of the triangulations Ts is the one stored in M.cache#"cells"
  shared = (M, Ts) -> all(Ts, T -> all(max T, c -> M.cache#"cells"#c === c));
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0},{0,1,0},{1,1,0}};
  setRandomSeed 1;
  hs = apply(20, i -> apply(numcols C, j -> random 20));
  Fs = apply(hs, h -> regularStarFan(C, h));
  assert shared(C, Fs);
  -- the cells are those computed without sharing
  assert all(#hs, i -> max Fs#i == sort apply(regularCells(C, matrix(ZZ, {toList(numcols C : 1), hs#i}), 0), sort));
  -- regularSimplicialFan, the star triangulations, flips
  assert shared(C, apply(hs, h -> regularSimplicialFan(C, h)));
  Ts = apply(Fs, starFanToTriangulationUnchecked);
  assert shared(matrix first Ts, Ts);
  F = first Fs;
  F1s = select(apply(flipCircuits(F, true), c -> flipTriangulation(F, simplicesContaining max F, c)), T -> T =!= null);
  assert(#F1s > 0 and shared(C, F1s));
  -- regularTriangulation: one matrix for all the calls on A
  A = matrix{{0,4,0,1,2,1},{0,0,4,1,1,2}};
  T1 = regularTriangulation(A, {0,0,0,-1,-1,-1});
  T2 = regularTriangulation(A, {0,0,0,-3,-1,-2});
  assert(matrix T1 === matrix T2 and vectors T1 === vectors T2 and shared(matrix T1, {T1, T2}));
  assert(#max T1 == 7 and #max T2 == 5);
  -- a flip walk (triangulations with Limit)
  Ts = triangulations(A, Limit => 10, RegularOnly => false);
  assert shared(matrix first Ts, Ts);
  -- beyond sharedCellsLimit cells, new cells are not added
  B = transpose matrix flatten apply(3, i -> apply(3, j -> {i,j}));
  T = regularTriangulation(B, {0,0,0,0,-1,0,0,0,0});
  cells = (matrix T).cache#"cells";
  n = #cells;
  for i from n to sharedCellsLimit - 1 do cells#i = i;
  T' = regularTriangulation(B, {0,-1,0,-1,0,-1,0,-1,0});
  assert(#cells == sharedCellsLimit and any(max T', c -> not cells#?c));
  assert all(max T', c -> not cells#?c or cells#c === c);
)
///
TEST /// -- wallTable: updated incrementally along flips, equal to the table from scratch
debug Triangulations -- for wallTable etc. (outside the block: there it has no effect)
-- skipped if the engine does not have rawRegularTriangulation (oneTriangulation uses it)
if Core#"private dictionary"#?"rawRegularTriangulation" then (
  -- sameTable(W, T): W agrees with the table from scratch, and with wallCircuits T
  sameTable = (W, T) -> (
      V := newWallTable(matrix T, max T);
      assert(set wallTableKeys W === set wallTableKeys V);
      assert all(wallTableKeys W, k -> W#k === V#k);
      assert(set apply(wallTableKeys W, k -> W#k#1) === set apply(wallCircuits T, last));
      -- each unused column v is in the cone of the simplex ins#v of T (when v is
      -- on a face of several simplices, any of them gives the same circuit)
      ins := W#"insertion";
      assert(sort keys ins === sort keys V#"insertion");
      assert all(keys ins, v -> member(ins#v, max T) and (
              c := sort append(ins#v, v);
              z := circuitOf(matrix T, c);
              p := position(c, i -> i == v);
              all(#c, k -> k == p or z#k * z#p <= 0))));
  counts = new MutableHashTable from {true => 0, false => 0};
  -- a random flip sequence from T0, checking the wall table at each step
  walk = (T0, steps, fine) -> (
      T := T0;
      wallTable T;
      for i from 1 to steps do (
          cs := flipCircuits(T, fine);
          if #cs == 0 then break;
          T1 := flipTriangulation(T, simplicesContaining max T, cs#(random(#cs)));
          if T1 === null then continue;
          counts#(T1.cache#?"wallChange") = counts#(T1.cache#?"wallChange") + 1;
          sameTable(wallTable T1, T1);
          T = T1));
  setRandomSeed 5;
  A = transpose matrix flatten apply(3, i -> apply(3, j -> {i,j}));
  walk(oneTriangulation A, 40, true);
  walk(oneTriangulation(A, Fine => false), 40, false);  -- with unused columns
  A3 = transpose matrix flatten flatten apply(3, i -> apply(3, j -> apply(2, k -> {i,j,k})));
  walk(oneTriangulation A3, 40, true);
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}};
  for T in simplicialFans(F, Fine => false, RegularOnly => false) do walk(T, 10, false);
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0},{0,1,0},{1,1,0}};
  walk(oneStarFan C, 40, true);
  walk(oneSimplicialFan(C, Fine => false), 40, false);
  -- both the incremental update and the computation from scratch were used
  assert(counts#true > 100 and counts#false > 10);
)
///

TEST /// -- regularityTracker: the live LP along flip walks agrees with isRegularTriangulation
debug Triangulations -- for regularityTracker etc. (outside the block: there it has no effect)
-- skipped if the engine does not have rawConeLP and rawRegularTriangulation
if Core#"private dictionary"#?"rawConeLP" and Core#"private dictionary"#?"rawRegularTriangulation" then (
  counts = new MutableHashTable from {true => 0, false => 0};
  -- checkOne(R, T, A): trackedRegularity(R, T), checked exactly, and against
  -- isRegularTriangulation; A: the point set (to check the witness), or null
  checkOne = (R, T, A) -> (
      r := trackedRegularity(R, T);
      assert(r#0 === isRegularTriangulation T);
      W := wallTable T;
      if r#0 then (
          w := r#1;
          assert all(wallCircuits T, c -> sum(#w, i -> c#2#i * w#i) > 0);
          if A =!= null then assert(max regularTriangulation(A, w) == max T))
      else (
          y := r#1;
          assert all(keys y, k -> W#?k and y#k > 0);
          assert all(numcols matrix T, j -> sum(keys y, k -> y#k * W#k#1#j) == 0));
      counts#(r#0) = counts#(r#0) + 1);
  -- a random flip walk from T0 (through non-regular triangulations too)
  walk = (T0, steps, fine, A) -> (
      R := regularityTracker matrix T0;
      T := T0;
      checkOne(R, T, A);
      for i from 1 to steps do (
          cs := flipCircuits(T, fine);
          if #cs == 0 then break;
          T1 := flipTriangulation(T, simplicesContaining max T, cs#(random(#cs)));
          if T1 === null then continue;
          checkOne(R, T1, A);
          T = T1));
  -- all the triangulations Ts, in a random order (jumps), with one tracker
  jumps = (Ts, A) -> (
      R := regularityTracker matrix first Ts;
      scan(shuffle Ts, T -> (remove(T.cache, "trackedRegularity"); checkOne(R, T, A))));
  setRandomSeed 7;
  -- two nested triangles: the smallest point set with non-regular triangulations
  A = matrix{{0,4,0,1,2,1},{0,0,4,1,1,2}};
  walk(oneTriangulation A, 100, true, A);
  walk(oneTriangulation(A, Fine => false), 100, false, A);  -- with unused columns
  jumps(triangulations(A, Fine => false, Limit => 100, RegularOnly => false), A);
  A = matrix{{0,12,0,3,6,3,4,5,4},{0,0,12,3,3,6,4,4,5}};
  walk(oneTriangulation A, 100, true, A);
  -- over QQ
  Aq = (1/3) * promote(matrix{{0,4,0,1,2,1},{0,0,4,1,1,2}}, QQ);
  jumps(triangulations(Aq, Limit => 100, RegularOnly => false), Aq);
  -- simplicial fans of a vector configuration
  C = transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0},{0,1,0},{1,1,0},{0,0,1},{-1,0,1}};
  walk(oneSimplicialFan C, 100, true, null);
  walk(oneSimplicialFan(C, Fine => false), 100, false, null);
  assert(counts#true > 300 and counts#false > 30);
)
///

TEST /// -- cone LPs: examples, errors, and random add/delete sequences
debug Triangulations -- for coneInteriorLatticePoint (outside the block: there it has no effect)
-- skipped if the engine does not have rawConeLP
if Core#"private dictionary"#?"rawConeLP" then (
  -- checks an answer of interiorPoint C, exactly, against the rows of C
  checkAnswer = (C, a) -> (
      A := matrix C;
      assert(a#0 =!= null);
      if a#0 then (
          assert(#a#1 == numColumns A);
          if numRows A > 0 then
              assert all(flatten entries(A * transpose matrix {a#1}), x -> x > 0))
      else (
          y := a#1;
          assert(#y > 0 and all(values y, c -> c > 0));
          ids := rowIds C;
          assert(sum(#ids, i -> (y#(ids#i) ?? 0) * A^{i}) == 0)));
  -- examples
  C = coneLP 2;
  assert(toString C == "ConeLPComputation(2 variables, 0 rows)");
  assert(interiorPoint C == {true, {0,0}});
  assert(addRows(C, matrix {{1,0},{0,1},{1,1}}) == {0,1,2});
  assert(interiorPoint C == {true, {1,1}});
  deleteRows(C, {1});
  assert(addRows(C, matrix {{-1,0}}) == {3});
  assert(interiorPoint C === {false, hashTable {0 => 1, 3 => 1}});
  assert(rowIds C == {0,2,3});
  assert(matrix C == matrix {{1,0},{1,1},{-1,0}});
  -- rows over QQ are scaled
  C = coneLP matrix {{1/2, -1/3}, {-1/5, 1/7}};
  assert(matrix C == matrix {{3,-2},{-7,5}});
  checkAnswer(C, interiorPoint C);
  -- n = 0
  C = coneLP 0;
  assert(interiorPoint C == {true, {}});
  addRows(C, map(ZZ^2, ZZ^0, 0));
  assert(interiorPoint C === {false, hashTable {0 => 1}});
  -- errors
  C = coneLP 2;
  assert(try (coneLP(-1); false) else true);
  assert(try (addRows(C, matrix {{1,2,3}}); false) else true);
  assert(try (addRows(C, matrix {{1.5, 2}}); false) else true);
  ids = addRows(C, matrix {{1,0},{0,1}});
  assert(try (deleteRows(C, {17}); false) else true);
  assert(try (deleteRows(C, {ids#0, ids#0}); false) else true);
  assert(rowIds C == ids);
  -- coneInteriorLatticePoint (A x < 0): its edge cases
  assert(coneInteriorLatticePoint map(ZZ^0, ZZ^3, 0) == {true, {0,0,0}});
  assert(coneInteriorLatticePoint map(ZZ^2, ZZ^0, 0) == {false, {1,0}});
  assert(coneInteriorLatticePoint matrix {{1,0},{-1,0},{0,1}} == {false, {1,1,0}});
  -- random add/delete sequences: each answer is checked exactly, and
  -- agrees with coneInteriorLatticePoint on the same rows
  setRandomSeed 3;
  randomRow = (n, h) -> (
      z := apply(n, j -> random(-4, 4));
      if sum(n, j -> z#j * h#j) < 0 and random 1.0 < 0.7 then - z else z);
  counts = new MutableHashTable from {true => 0, false => 0};
  for s from 1 to 8 do (
      n := random(2, 6);
      h := apply(n, j -> random(-3, 3));
      C := coneLP n;
      for iter from 1 to 25 do (
          ids := rowIds C;
          if #ids < n or random 3 > 0 then
              addRows(C, matrix apply(random(1, 3), i -> randomRow(n, h)))
          else
              deleteRows(C, take(shuffle ids, random(1, min(3, #ids))));
          a := interiorPoint C;
          checkAnswer(C, a);
          assert(a#0 === (coneInteriorLatticePoint(- matrix C))#0);
          counts#(a#0) = counts#(a#0) + 1));
  assert(counts#true > 20 and counts#false > 20);
)
///

TEST /// -- regularTriangulation, regularSimplicialFan, regularStarFan (from heights, by the engine)
-- skipped if the engine does not have rawRegularTriangulation
if Core#"private dictionary"#?"rawRegularTriangulation" then (
    -- the square: the index tie-break, heights, two levels, rational heights
    A := transpose matrix {{0,0},{1,0},{0,1},{1,1}};
    assert(max regularTriangulation A == {{0,1,2},{1,2,3}});
    assert(max regularTriangulation(A, {0,1,0,0}) == {{0,1,3},{0,2,3}});
    assert(max regularTriangulation(A, matrix {{0,0,0,0},{0,1,0,0}}) == {{0,1,3},{0,2,3}});
    assert(max regularTriangulation(A, {0,1/2,0,0}) == {{0,1,3},{0,2,3}});
    assert(max regularTriangulation(A, {0,0,0,0}) == max regularTriangulation A);
    -- rational points: the same as the integer points scaled
    assert(max regularTriangulation((1/3) * (A ** QQ), {0,1,0,0}) == {{0,1,3},{0,2,3}});
    -- not fine: the center of the doubled square lifted up
    A2 := transpose matrix {{0,0},{2,0},{0,2},{2,2},{1,1}};
    assert(max regularTriangulation(A2, {0,0,0,0,5}) == {{0,1,2},{1,2,3}});
    assert(isFine regularTriangulation(A2, delaunayWeights A2));
    -- points on a line: no triangulation
    assert(regularTriangulation transpose matrix {{0,0},{1,1},{2,2}} === null);
    -- a complete fan, and invalid heights
    W := transpose matrix {{1,0},{1,1},{0,1},{-1,-1}};
    assert(max regularSimplicialFan(W, {1,1,1,1}) == {{0,1},{0,3},{1,2},{2,3}});
    assert(regularSimplicialFan(W, {-1,-1,-1,-1}) === null);
    -- star fans and star triangulations
    F := regularStarFan W;
    assert(max F == {{0,1},{0,3},{1,2},{2,3}});
    T := regularStarTriangulation W;
    assert(max T == {{0,1,4},{0,3,4},{1,2,4},{2,3,4}});
    assert(isStar T and starTriangulationToFan T === F and starFanToTriangulation F === T);
    -- errors
    assert(try (regularTriangulation(A, {0,1,0}); false) else true);
    assert(try (regularTriangulation(A, {0,1,0,"a"}); false) else true);
    assert(try (regularStarFan transpose matrix {{1,0},{0,1},{1,1}}; false) else true);  -- origin outside
    assert(try (regularStarFan transpose matrix {{1,0},{0,1},{-1,-1},{0,0}}; false) else true);  -- a zero column
    )
///

TEST /// -- regular triangulations from heights: each regular triangulation, fan, star fan comes from its heights
if Core#"private dictionary"#?"rawRegularTriangulation" then (
    -- point sets: all fine regular triangulations (topcom)
    A := transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}};
    for T in triangulations A do
        assert(regularTriangulation(A, regularTriangulationWeights T) == T);
    -- vector configurations: all fine regular simplicial fans
    W := transpose matrix {{1,0},{1,1},{0,1},{-1,1},{-1,0},{-1,-1},{0,-1}};
    for F in simplicialFans W do
        assert(regularSimplicialFan(W, regularTriangulationWeights F) == F);
    -- star fans of the cube with the center of a face
    C := transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0}};
    for F in starFans C do
        assert(regularStarFan(C, regularTriangulationWeights F) == F);
    )
///

TEST /// -- oneTriangulation, oneSimplicialFan: each case of the first step (heights, by the engine)
if Core#"private dictionary"#?"rawRegularTriangulation" then (
    -- good T: a fine regular triangulation
    good := T -> T =!= null and isWellDefined T and isFine T and isRegularTriangulation T;
    -- a point set, with a point inside and one on an edge
    assert good oneTriangulation transpose matrix {{0,0},{2,0},{0,2},{2,2},{1,1},{1,0}};
    -- a pointed vector configuration, not on a hyperplane
    assert good oneSimplicialFan transpose matrix {{1,0,0},{0,1,0},{0,0,1},{1,1,1},{2,1,1},{1,3,2}};
    -- totally cyclic, with a column inside the convex hull (added by makeFine)
    assert good oneSimplicialFan transpose matrix {{3,0},{0,3},{-3,-3},{1,1}};
    -- the cube with the center of a face
    assert good oneSimplicialFan transpose matrix {{1,1,1},{1,1,-1},{1,-1,1},{1,-1,-1},{-1,1,1},{-1,1,-1},{-1,-1,1},{-1,-1,-1},{1,0,0}};
    -- a cone containing a line, but not everything
    assert good oneSimplicialFan transpose matrix {{1,0},{-1,0},{0,1},{1,1}};
    -- two columns on the same ray: no fine one
    D := transpose matrix {{1,0},{0,1},{2,0},{-1,-1}};
    assert(oneSimplicialFan D === null);
    T := oneSimplicialFan(D, Fine => false);
    assert(isWellDefined T and isRegularTriangulation T);
    )
///

TEST /// -- delaunaySubdivision: the same cells as Polyhedra's regularSubdivision
debug Triangulations  -- for regularSubdivisionCells, augment
if Core#"private dictionary"#?"rawRegularTriangulation" then (
    sq := transpose matrix flatten for i to 4 list for j to 4 list {i,j};
    cube := transpose matrix flatten flatten for i to 2 list for j to 2 list for k to 2 list {i,j,k};
    for A in {sq, cube} do
        assert(delaunaySubdivision A == sort(regularSubdivision(A, delaunayWeights A) / sort));
    B := transpose matrix {{0,0},{2,0},{1,0},{0,1},{2,1}};
    assert(delaunaySubdivision B == sort(regularSubdivision(B, delaunayWeights B) / sort));
    -- for other heights, a cell also contains the points on it that are not
    -- vertices (Polyhedra's regularSubdivision gives only the vertices):
    -- the point 2 is in the middle of an edge
    assert(regularSubdivisionCells(augment B, matrix {{0,0,0,0,0}}) == {{0,1,2,3,4}});
    assert(delaunaySubdivision transpose matrix {{0,0},{1,1},{2,2}} === null);
    )
///

TEST /// -- regular triangulations from heights: the incremental and subset algorithms agree
debug Triangulations  -- for regularCells, augment
if Core#"private dictionary"#?"rawRegularTriangulation" then (
    setRandomSeed 7;
    for trial from 1 to 40 do (
        d := 2 + trial % 2;
        A := random(ZZ^d, ZZ^8, Height => 3);
        if # unique entries transpose A < 8 then continue;
        h := random(ZZ^1, ZZ^8, Height => 3);
        for M in {augment A, A} do
            assert(regularCells(M, h, 0) === regularCells(M, h, 1)));
    )
///

TEST /// -- legacy functions (kept for existing code): they still work and agree with the new ones.
  -- flips (topcom) gives exactly the flippable circuits.
  A = transpose matrix {{-1,-1},{-1,1},{1,-1},{1,1},{0,0}}
  T = oneTriangulation A
  assert(set flips T === set{{{0, 3}, {4}}, {{1, 2}, {4}}})
  assert isSubset(flips T, orientedCircuits A)
  A5 = transpose matrix"0,0;1,1;3,1;5,0;1,5"
  T5 = oneTriangulation A5
  assert(set flips T5 === set {{{0, 2, 4}, {1}}, {{1, 3}, {0, 2}}})
  assert(isSubset((flips T5)/sort, (orientedCircuits A5)/sort))
  -- neighbors is flipNeighbors.
  assert(neighbors T5 == flipNeighbors T5)
  assert(neighbors(T, Fine => false) == flipNeighbors(T, Fine => false))
  -- Square with its lattice points: generateTriangulations finds the fine ones.
  sq9 = matrix {{-1, -1, 1, 1, -1, 0, 0, 1, 0}, {-1, 1, -1, 1, 0, -1, 1, 0, 0}}
  tsq = topcomRegularFineTriangulation sq9
  fineStarTriangulation(sq9, tsq)
  assert(set((generateTriangulations triangulation(sq9, tsq))/max) === set((triangulations sq9)/max))
  -- A non-acyclic vector configuration (h11=2, id=2): the legacy
  -- constructors give its only fine fan t1.
  V = transpose matrix {{-1, -1, 1, 1}, {-1, -1, 1, 2}, {-1, -1, 2, 1}, {-1, 3, -1, -1}, {2, -1, -1, -1}, {-1, 1, 0, 0}}
  t0 = triangulation(V, {{0, 1, 2, 3}, {0, 1, 2, 4}, {0, 1, 3, 4}, {0, 2, 3, 4}, {1, 2, 3, 4}})
  t1 = triangulation(V, {
          {0, 1, 2, 4}, {0, 1, 2, 5}, {0, 1, 4, 5}, {0, 2, 4, 5},
          {1, 2, 3, 4}, {1, 2, 3, 5}, {1, 3, 4, 5}, {2, 3, 4, 5}})
  assert(someTriangulation V === t1)
  assert(regularFineFanTriangulation V === t1)
  assert(regularFineTriangulation(V, Homogenize => false) === t1)
  assert(regularFineTriangulation t0 === t1)  -- makeFine, then fine flips to a regular one
  -- The (A, tri) form of generateTriangulations needs no Homogenize option for fans.
  F = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
  tri0 = max first simplicialFans(F, RegularOnly => false)
  assert(#generateTriangulations(F, tri0) == 12)
  -- All the triangulations found share one matrix (see the triangulations test).
  sharesData = Ts -> (
      marker := symbol marker;
      (matrix first Ts).cache#marker = Ts;
      all(Ts, T -> (matrix T).cache#?marker and (matrix T).cache#marker === Ts))
  A6 = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
  assert sharesData allTriangulations A6
  assert sharesData generateTriangulations(oneTriangulation A6, Fine => false)
///

BENCHMARK /// -- mike test of first set of functions, in progress.
restart
  needsPackage "Triangulations"
  needsPackage "ReflexivePolytopesDB"
  needsPackage "StringTorics"

  tope = KSEntry "4 10  M:33 10 N:12 8 H:7,29 [-44] id:30
   1   0   0   1  -1   1  -1  -1  -2   0
   0   1   1   0  -2   0  -2   2  -1   1
   0   0   2   0  -4   2  -2   2  -2   2
   0   0   0   2  -2   2  -2   0  -2   2"
  Q = reflexive tope
  netList annotatedFaces Q
  A = transpose matrix rays Q
  A1 = A | transpose matrix{{0,0,0,0}}
  t1 = oneTriangulation(A, Homogenize => true, Fine => true);
    assert isWellDefined t1
    assert isFine t1
    assert isRegularTriangulation t1
  t2 = oneTriangulation(A, Homogenize => true, Fine => false);
    assert isWellDefined t2
    isFine t2 -- can be true or false

  t3 = oneStarFan A -- an FRST
    isRegularTriangulation t3

  t4 = oneTriangulation A1
    isRegularTriangulation t4
    isFine t4
  oneStarFan A === oneSimplicialFan A -- these are the same.  Not sure they need to be...

   -- this should be all fan triangulations
  T1 = elapsedTime triangulations(A, Homogenize => false, Fine => false, RegularOnly => false); -- 2.6 sec
  assert(#T1 == 7943)
  elapsedTime T1part = partition(isRegularTriangulation, T1); -- expensive still: 26.6 sec, now 7.5 sec
  T1reg = T1part#true;
  T1irreg = T1part#false;
  assert(#T1reg == 5539)
  assert(#T1irreg == 2404)
  elapsedTime T1regfine = partition(isFine, T1reg); -- short
  T1rf = T1regfine#true;
  assert(#T1rf == 1496)
  T1rnf = T1regfine#false;
  assert(#T1rnf == 4043)

  elapsedTime T1frst = select(T1rf, refinesFaceFan); -- 7.0 sec, now .095 sec.
  assert(#T1frst == 188)
  
  T2 = elapsedTime triangulations(A, Homogenize => false, Fine => false, RegularOnly => true); -- 49.9 sec, now 15.3 sec, now 4.4 sec
  assert(#T2 == 5539)
  assert(#T2 == #T1reg)
  elapsedTime T3 = select(T2, refinesFaceFan); -- 21.3 sec, now .18 sec
  assert(#T3 == 435)

  T4 = elapsedTime triangulations(A, Homogenize => false, Fine => true, RegularOnly => true); -- 6.4 sec, now 3.6 sec, now 1.4 sec
  assert(#T4 === 1496)
  elapsedTime T5 = select(T4, refinesFaceFan); -- 5.5 sec, now .07 sec
  assert(#T5 === 188)

  T6 = elapsedTime triangulations(A, Homogenize => false, Fine => true, RegularOnly => false); -- 1.2 sec, now .42 sec
  assert(#T6 == 2776)
  elapsedTime T6r = select(T6, isRegularTriangulation); -- 5.5 sec, now 2.6 sec
  assert(#T6r == 1496)
  assert(T6r/max//sort === T1rf/max//sort)
  elapsedTime T6frst = select(T6r, refinesFaceFan); -- 6.6 sec, now .06
  assert(#T6frst === 188)
  assert(T6frst/max//sort === T5/max//sort)

  -- FRST's
  elapsedTime T7 = starFans(A); -- 7.2 sec, now .78 sec
  assert(#T7 == 188)
  elapsedTime T8 = starFans(A, Fine => false); -- 11.2 sec, now 1.9 sec
  assert(#T8 == 435)

  -- FRVT's
  elapsedTime T9 = simplicialFans A;-- 5.4 sec -- probably the exact computation as T4., now 3.6, now 1.6 sec
  assert(#T9 == 1496)
  elapsedTime # select(T9, refinesFaceFan) -- 5.2 sec, now 0.08 sec
  assert(oo == 188)
  
  elapsedTime T10 = simplicialFans(A, Limit => 1500); -- 9.2 sec, now 7.8 sec, now 6.1 sec
  assert(#T10 == 1496)

  elapsedTime T11 = simplicialFans(A, Fine => false, Limit => 6000); -- 46.0 sec, now 38.0 sec
  assert(#T11 == 5539)
  
  elapsedTime T12 = starFans(A, Limit => 200); -- 1.2 sec
  assert(#T12 == 188)
  assert(T4/max//sort === T9/max//sort)

  elapsedTime t = first starFans(A, Limit => 1);
  t//max//sort === (oneStarFan A)//max//sort -- these don't need to be the same.

  -- functions from StringTorics which call stuff here.
  s1 = findOneFRST Q
  isWellDefined s1
  elapsedTime S1 = findAllFRSTs Q; -- 7.1 sec, now .93 sec
  assert(#S1 == 188)

  elapsedTime S2 = findAllFRVTs Q; -- 19.6 sec, now 1.8 sec
  assert(#S2 == 1496 - 188)

  elapsedTime S1/isWellDefined -- 16.6 sec, now 2.9 sec

  -- problem: findAllSimplicialFans calls on NormalToricVarieties for isProjective, which is quite slow (but measure that).
  elapsedTime S3 = findAllSimplicialFans(transpose matrix rays Q, RegularOnly => false); --.7 sec
  elapsedTime S4 = findAllSimplicialFans(transpose matrix rays Q); --.7 sec
  assert(#S3 === 2776) -- not sure if this is correct, but if it changes, we should know!
  assert(#S4 == 1496)
  elapsedTime S3reg = for s in S3 list if isRegularTriangulation triangulation(rays Q, s) then s else continue; -- 17.9 sec
  elapsedTime S3regtopcom = for s in S3 list if isRegularTriangulation(triangulation(rays Q, s), Strategy => Topcom) then s else continue; -- 64.4 sec

  U1 = elapsedTime triangulations(A1, Fine => false, RegularOnly => false); -- 1.7 sec
  U2 = elapsedTime triangulations(A1, Fine => false, RegularOnly => true); -- 9.5 sec
  U3 = elapsedTime triangulations(A1, Fine => true, RegularOnly => false); -- 1.2 sec
  U4 = elapsedTime triangulations(A1, Fine => true, RegularOnly => true); -- 6.3 sec
  U3b = elapsedTime triangulations(A1, Fine => true, RegularOnly => false, Limit => 10000); -- 27.3 sec
  assert(#U1 == 11071)
  assert(#U2 == 8529)
  assert(#U3 == 6106)
  assert(#U4 == 4226)
  # select(U1, isStar) == 535
  # select(U2, isStar) == 435
  # select(U3, isStar) == 250
  # select(U4, isStar) == 188 -- FRST's of Q
  elapsedTime # select(U3, t -> isStar t and isRegularTriangulation t) == 188 -- .5 sec to get all FRST's this way
  elapsedTime starFans A; -- 1.3 sec
  elapsedTime starFans(A, Limit => 5000); -- .87 sec

  elapsedTime simplicialFans A; -- 2.2 sec
  assert(#oo == 1496)

  elapsedTime simplicialFans(A, Fine => true, RegularOnly => false); -- .5 sec
  elapsedTime # select(oo, t -> refinesFaceFan t and isRegularTriangulation t)

  -- Check: are these correct, which do we want?
  A = matrix entries A
  elapsedTime G = flipGraph A; -- 1.7 sec
  assert((#G.Triangulations, #G.Edges) == (796, 2283)) -- no idea if this is correct...

  A = matrix entries A
  elapsedTime G1 = flipGraph(A, Fine => false, RegularOnly => true); -- 4.7 sec
  assert((#G1.Triangulations, #G1.Edges) == (1545, 4873))

  A = matrix entries A
  elapsedTime G2 = flipGraph(A, Fine => true, RegularOnly => true); -- 2.9 sec
  assert((#G2.Triangulations, #G2.Edges) == (762, 2137))

  -- random ones
  A = matrix entries A
  T = randomSimplicialFan A
  elapsedTime for i from 1 to 100 list (T = randomSimplicialFan T; T); -- 11.1 sec
  # unique oo == 96
  elapsedTime # simplicialFans A == 1496 -- 1.9 sec
  elapsedTime # simplicialFans(A, RegularOnly => true, Fine => true) -- 1.9 sec

  A = matrix entries A
  T = randomSimplicialFan(A, RegularOnly => true, Fine => true)
  elapsedTime ts = for i from 1 to 100 list (T = randomSimplicialFan(T, RegularOnly => true, Fine => true); T); -- 11.1 sec
  tally(ts/isFine) -- all true
  elapsedTime tally(ts/isWellDefined) -- 2.2 sec, all true
  tally(ts/isRegularTriangulation) -- all true

  -- TODO: test the secondary cone/fan/regularity of this example...
  options secondaryCone
  secondaryCone T
  regularTriangulationWeights T
  coneInteriorLatticePoint secondaryCone T
///

"TEST"
/// -- this is an example done by hand for the path between regular triangulations.
restart
  needsPackage "Triangulations"
  -- needsPackage "ReflexivePolytopesDB"
  -- needsPackage "StringTorics"
  -- tope = (kreuzerSkarke 3)_15
  -- tope = KSEntry "4 7  M:74 7 N:8 7 H:3,63 [-120] id:15
  --    1   0   0   0  -3  -3   3
  --    0   1   1   1   1  -2  -2
  --    0   0   3   0   3   0  -6
  --    0   0   0   3  -3  -6   6"
  -- Q = reflexive tope
  raysQ = {
      {-1, -1, 0, 0},
      {-1, -1, 0, 1},
      {-1, -1, 1, 1},
      {-1, 2, -1, 0},
      {0, -1, 0, 0},
      {1, -1, 1, 0},
      {1, 2, -1, -1}}
  A = transpose matrix raysQ
  A1 = A | transpose matrix{{0,0,0,0}}

  Ts = simplicialFans A -- 8 regular fine fan triangulations, 2 don't refine face fan.
  Ts/refinesFaceFan//tally
  Ts = starFans A -- 6 of these (FRST's)
  Ts/refinesFaceFan
  T2 = simplicialFans(A, Fine => true, RegularOnly => false) -- 10 here...
  T2/ isRegularTriangulation
  
///
end----------------------------------------------------

-- in use for other M2: fix/issue-6404, run this on top of that
restart
uninstallPackage "Triangulations"
uninstallPackage "Topcom"
restart
needsPackage "Triangulations"
restart
installPackage("Topcom", FileName => "~/src/M2-worktree/triangulations-iswelldefined/M2/Macaulay2/packages/Topcom.m2")
installPackage("Triangulations", FileName => "~/src/M2-worktree/triangulations-iswelldefined/M2/Macaulay2/packages/Triangulations.m2")
viewHelp oo
installPackage "Triangulations"
restart
check "Triangulations"



///  
  -- now let's see about the naive way of getting regular star triangulations 
  -- i.e. we add in the origin
  
  pts1 =  {{-1,0,0,-1},{-1,0,1,-1},{-1,0,1,0},{-1,1,0,-1},{-1,1,0,0},{-1,1,1,2},{1,-1,0,-1},{1,0,-1,1},{1,-1,-1,-1},{0,0,0,-1},{0,0,0,0}}
  A1 = transpose matrix pts1
  elapsedTime tris1 = allTriangulations(A1, Fine=>false, ConnectedToRegular=>true, RegularOnly=>false); -- 
  fineTris1 = select(tris1, x -> # unique flatten x == numColumns A1);
  regTris1 = select(tris1, x -> isRegularTriangulation(A1, x));  
  fineRegTris1 = select(regTris1, x -> # unique flatten x == numColumns A1);
  stars1 = select(tris1, x -> all(x, x1 -> member(10, x1))); -- 100 here
  starsFine1 = select(stars1, x -> # unique flatten x == numColumns A1);
  RST = select(stars1, x -> isRegularTriangulation(A1,x)); -- 80 here...
  FSRT = select(starsFine1, x -> isRegularTriangulation(A1,x)); -- 48 here...!
  #tris1 == 2254
  #RST == 80
  #FRST = 48

  unique for tri in set5 list (
      tri1 := fineStarTriangulation(A, tri);
      newtri := for t in tri1 list append(t, 10);
      newtri
      );
  select(oo, tri -> isRegularTriangulation(A1, tri))  

  -- let's test this one for being a triangulation:
  oA = orientedCircuits A
  tri = set5_3
  tally flatten for t in tri list subsets(t,4)
  for z in oA list (
      # select(tri, t -> isSubset(z_0, t)),
      # select(tri, t -> isSubset(z_1, t))
      )
///


end--


-- TODO: remove this or clean it up to a test.
-*
restart
needsPackage "Triangulations"
*-
///
  -- testing generateTriangulations, and flipGraph (not written yet!)
  -- Let's start with a reflexive polytope of dim 4, with h11=4.
  needsPackage "ReflexivePolytopesDB"
  --tope = (kreuzerSkarke 4)#100
  tope = KSEntry "4 10  M:73 10 N:9 7 H:4,58 [-108] id:100
     1   1   1   0   1   1  -3   1   1  -9
     0   2   0   0   3  -1  -3  -1   4  -6
     0   0   2   0  -1   3  -3   4  -1  -6
     0   0   0   1  -1  -1   1  -1  -1   4
     "
  P = polar convexHull matrix tope
  A = matrix {select(latticePoints P, x -> x != 0)}
  Ts = allTriangulations(A, Homogenize => false) -- 24 total here.
  for T in Ts list # sort unique flatten max T

  t0 = regularFineTriangulation(A, Homogenize => false) -- calls topcom
  assert isWellDefined t0 -- calls topcom
  assert isRegularTriangulation t0 -- calls topcom
  regularTriangulationWeights t0 

  -- secondary cone?
  secondaryCone(transpose matrix vectors t0, max t0)
  
  -- now let's find flip graph...
  flipGraph t0
  G = flipGraph(t0, Fine => false)
  assert(#G.Triangulations == #allTriangulations(A, Homogenize => false))

  
  flips t0
  flipNeighbors t0
  flipCandidates(A, max t0)
  orientedCircuits A
  N0 = flipNeighbors t0 -- only the subgraph of fine triangulations
  t1 = last N0#0
  t2 = last N0#1
  flipNeighbors t1

  -- now using neighbor's that include non-fines.
  Nall0 = flipNeighbors t0 -- 5: t1, t2, t3, t4, t5
  t3 = Nall0_0_1
  t3 == t0
  t3 == t1
  t3 == t2
  t4 = Nall0_3_1
  t5 = Nall0_4_1
  assert(Nall0_2_1 === t2)
  assert(Nall0_1_1 === t1)
  flipNeighbors t3

  Ts = generateTriangulations t0
  Ts_0 == t0
  Ts_1 == t1
  Ts_2 == t2
///

-*
      needsPackage "StringTorics"
      topes = kreuzerSkarke(5, Limit => 10)
      Q = reflexivePolytope topes_7
      isFavorable Q
      rays Q
      A = matrix topes_7
      P2 = polar convexHull A
      Amat = latticePointList P2

      -- one from h11=7
      --LP = {{-1, -1, -1, 1}, {-1, -1, -1, 2}, {-1, -1, 0, 1}, {-1, 0, -1, 1}, {-1, 0, 1, 0}, {-1, 0, 2, 0}, {-1, 1, 0, 0}, {-1, 2, 0, -1}, {0, -1, -1, 1}, {0, 1, 1, -1}, {2, 0, 0, -1}, {0,0,0,0}}      
*-

