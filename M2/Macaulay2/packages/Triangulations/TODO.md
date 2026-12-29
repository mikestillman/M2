# Triangulations package: TODO

**QQ input: convert once (2026-12-22, decided: keep QQ input).**  Configurations
over QQ stay supported (released on stable).  Later refactor: one cached
integer version per configuration (point set: scaled as a whole; vector
configuration: each column by its own positive integer; cones: each row),
made once at the boundary like A.cache#"augmented"; all internal code
(circuits, walls, LPs, engine calls) over ZZ only; matrix T still the user's
matrix.  Replaces the scattered conversions: integerRows, integralConfiguration,
the row scaling in wallMatrixN, the denominators in wallRows, x * 1_QQ in
circuitOf.

**StringTorics follow-ups (2026-12-22), after Triangulations uses EnginePolyhedra.**
Triangulations now exports EnginePolyhedra and no longer has its own cone LP;
cones everywhere are {x : Z x >= 0}, with interior {x : Z x > 0}.
In ~/src/stringtorics:
(1) `twoFaceSearch` (StringTorics/TwoFaceEquivalence.m2): coneLP, addRows,
deleteRows, interiorPoint -> engineConeLP, engineAddRows, engineDeleteRows,
engineConeInteriorLatticePoint (same answers, certificates keyed by row id); also its
comments ("Triangulations' coneLP").  This is broken until done.
(2) MyPolyhedra's `coneInteriorLatticePoint` (exported by StringTorics;
A x < 0, heft vectors; uses the old rawConeInteriorPoint and its own
cilpExactCertificate): replace by engineConeInteriorLatticePoint(-A), or
switch its callers (findHeft etc.) to the Z x >= 0 convention; decide
whether StringTorics should keep exporting it.
(3) Check other uses of rawConeInteriorPoint in StringTorics (imported in
StringTorics.m2) and of Triangulations internals that were removed or renamed
(coneInteriorLatticePoint -> engineConeInteriorLatticePoint;
coneInteriorLatticePoints -> conesInteriorLatticePoints).

**Legacy functions (2026-12-08).**  Released on `stable` and kept for
compatibility (StringTorics uses some), but not for new code:
allTriangulations -> triangulations / simplicialFans;
generateTriangulations -> triangulations(..., Limit => n), or flipGraph;
regularFineTriangulation A -> oneTriangulation(A, Fine => true);
regularFineStarTriangulation, fineStarTriangulation (return Lists) ->
oneStarFan / starFans; flips (topcom) -> neighbors, or
flipCandidates + bistellarFlip.  Added on this branch and already redundant
(not released, could be dropped; Mike's decision): someTriangulation
(~ oneSimplicialFan), regularFineFanTriangulation (~ oneStarFan).
Done (2026-12-08, committed): legacy code moved to a block just before
beginDocumentation, legacy doc nodes to the end of the doc section, each with
a "legacy" paragraph (what to use, which defaults differ); front page:
"Creating triangulations" filled, flips moved to "Legacy", makeFine and the
secondary fan functions listed.  Each replacement was checked to give the same
result on examples.  Done 2026-12-09 (uncommitted): no non-legacy doc node
uses or links to a legacy function any more (13 examples
regularFineTriangulation -> oneTriangulation, same triangulations, so the
outputs are unchanged; isFine, refinesFaceFan, flipCandidates, flipNeighbors,
flipGraph texts; Triangulation, triangulation, isRegularTriangulation
SeeAlso).  Renamed: neighbors -> flipNeighbors (neighbors now legacy; Graphs
and EdgeIdeals export neighbors), degreeMatrix -> galeDual (option GaleDual;
Graphs and SpaceCurves export degreeMatrix).  TESTs done too (2026-12-09,
uncommitted): those using legacy functions only for setup now use the new
ones; legacy assertions from mixed tests moved to a new TEST "legacy
functions"; tests that are about legacy functions (allTriangulations options,
generateTriangulations, the legacy constructors, legacy vs new) unchanged.  Front page: headlines of oneSimplicialFan,
oneStarFan, random* come from the shared node.
Renamed (2026-12-08, uncommitted; never released, so no aliases):
starTriangulations / oneStarTriangulation / randomStarTriangulation ->
starFans / oneStarFan / randomStarFan (they return fans, not star
triangulations).  Maybe later: synonyms faceFanRefinements etc.  Next:
starTriangulationToFan T and starFanToTriangulation F (origin = last column,
shared cached matrices A <-> augment(A | 0), no sorting, results cached in
each other's cache; require the origin interior for now).
Defaults unified (2026-12-09, uncommitted): all nine creation functions
default to Fine => true, RegularOnly => true (triangulations, oneTriangulation,
randomTriangulation changed; oneTriangulation lost its ignored RegularOnly;
randomTriangulation T0 defaults to the properties of T0).  Stated in bold on
the front page.  Tests/examples needing all triangulations now say
Fine => false, RegularOnly => false.  Found on the way: topcom's regular
search with --fine returns a NON-fine triangulation for a repeated point
(triangulations(Rep, Fine => true, RegularOnly => true)); triangulations now
returns {} first when no fine triangulation can exist (mustHaveTriangulation).
Add to topcom-bugs/.  Not changed (not creation functions): flipGraph
(Fine => true, RegularOnly => false), neighbors, secondaryFan (Fine => false).
Found: flips(T, RegularOnly => true) (topcom points2flips --regular) does not
restrict to flips giving regular triangulations (same output as
RegularOnly => false on the 6-point example); documented as a Caveat in flips.
Look at what --regular means for points2flips; fix or drop the option in
Topcom's topcomFlips doc.
Doc nodes split (2026-12-09, uncommitted): simplicialFans / oneSimplicialFan,
starFans / oneStarFan, and randomTriangulation / randomSimplicialFan /
randomStarFan now have their own nodes (each lists only its own options).
Front page: the creation functions in 4 lists separated by @DIV{HR{}}@ (a
bare @HR{}@ in a Text block fails validation: PARA may not contain HR).
New: randomStarFan T and randomSimplicialFan T continue a walk, so the idiom
is T = randomStarFan A, then T = randomStarFan T repeatedly (repeated calls
of randomStarFan A all restart at oneStarFan A); shown in the docs; new TEST
"continuing one walk".  Open (Mike thinking about it): the defaults of the
Triangulation forms come from T (isFine T, isRegularTriangulation T), so
chaining is sticky: once a walk with Fine => false reaches a fine fan, the
next call defaults to Fine => true and it stays fine.  Docs say to give the
options at each call.  Alternative: default true, error on impossible
combinations (Fine => true from a non-fine T0).  Also open: Caveat or
bulleted list of errors in the starFanToTriangulation node; whether
flipGraph should default to RegularOnly => true; doc wording for random*
("the end of a walk of Steps flips; nearly uniform only if Steps is large
enough"), names kept.

**Update (2026-12-08).  START HERE.**  Increment 2 of incremental flip
candidates done, checked, and applied to Triangulations.m2 (uncommitted, for
Mike's review; on top of his front-page/export edits): 42 tests pass, doc
install clean.  Details,
checks and before/after table: incremental-flips-design.md, "Status".
KS#0: flipCandidates of a new triangulation 61 -> 4.3 ms; 100-step random
walk 3.97 -> 0.55 s.  Next
candidates: keep candidates sorted (or order (a)) to drop the 4 ms sort;
incremental simplicesContaining; wallCircuits from flipData; C++ warm-LP
regularity.

**Update (2026-12-07, evening).  START HERE.**
M2 binary for this work (and for the StringTorics session): Mike's sort fix,
branch fix/issue-4604 (merge sort, `sort(L, Stable => true)`, PR soon):
`~/src/m2-prs/issue-4604/src/M2/BUILD/mike/builds.tmp/cmake-appleclang/M2`
(autotools build: `.../arm64-appleclang/M2`).  It preloads Topcom, so loading a
Topcom.m2 by FileName needs `Reload => true`.
Committed today: f01c9e6e46 (sortedList removed; plain sort), 698e35cc02
(newTriangulationSorted comment), 79fe5028ac (newTriangulation and
newTriangulationSorted typed methods; dispatch cost unmeasurable),
2782542cc4 (Topcom.m2: topcomAllTriangulations parses 1000 lines per `value`,
~1.7x faster than per line; one `value` for everything crashes M2 with a bus
error for a list of ~90000+ elements -- an M2 bug, old and new binaries, not
reported; Topcom tests no longer use Triangulations), c5bffe698f (secondaryFan:
Homogenize option, start from oneTriangulation, errors on a non-regular start
and on a non-fine start with Fine => true), 21b5e6c973 (notes files added),
462d9e3f48 (secondaryFan and Cones exported, doc enabled and fixed,
complete-fan TEST).  insertSorted kept (1.7 ms vs 6.5 ms stable sort vs 55 ms
sort after a flip of a 20000-simplex triangulation).
Installed in ~/Library (user dir) with the issue-4604 binary: Topcom =
2782542cc4, Triangulations = 79fe5028ac (older, on purpose).  Reinstall ONLY
when Mike asks (the StringTorics session uses the installed copies).
UNCOMMITTED, for Mike's review: increment 1 of incremental flip candidates
(design: incremental-flips-design.md, untracked): flipData T (cached:
"facets" => apexes, "candidates" => wall counts), newFlipData, wallCandidate;
flipCandidates T = sort keys (flipData T)#"candidates" (order (b), Mike's
choice).  Checked: same candidates as the old code on 4940 triangulations
(3532 non-fine); KS#0 0.065 s (old 0.088 s), cached 0.004 s; 41 tests pass
(HEAD 20.5 s, change 20.3 s back to back); doc install clean.
Next: increment 2 = lazy incremental update in flipTriangulation (store
(parent flipData, outgoing, incoming) in T1.cache; build on first
flipCandidates T1), TEST vs from-scratch along a random walk; expect a walk
step on KS#0 (h11=404, 1444 simplices) ~1 ms instead of ~65 ms.  Then:
wallCircuits from flipData; Mike's Stanley-Reisner-across-a-flip function
(see the design file); C++ warm-LP regularity (biggest gap to regfans:
simplicialFans ~7x).  Also still on the list: isWellDefined speed;
secondaryFan speed (topcom + bulk regularity instead of the walk).
Baseline for increment 2, measured again 2026-12-08 at 13b2b20630 (increment 1
committed) with Triangulations/benchmark-flipwalks.m2 (untracked): flipCandidates of
a newly flipped KS#0 triangulation 58 ms; randomTriangulation(T, Steps => 100) 3.76 s;
generateTriangulations / flipGraph (T, Limit => 3000) 4.35 / 4.92 s; RegularOnly walk
20 steps 4.34 s; small cases: simplicialFans(A6, Limit => 300) 0.24 s (all) / 0.78 s
(regular), 6x6 grid 0.063 / 0.246 s, starTriangulations h11=6 #2 0.84 s.
Earlier baseline (KS#0, fine, setRandomSeed 2, warm cache): randomTriangulation(T, Steps => 20)
0.97 s HEAD / 0.88 s increment 1; Steps => 100: 5.3 s / 5.15 s.  Step profile: benchmark-flipstep.m2
(untracked).  Other scratch scripts of today are in /tmp/sortbench (not kept).

**Update (2026-12-06, evening).**  Committed since the update below:
0fae78e7a5 (cheap flips, sortedList), 1c8929e15e (flipParts/flipTriangulation
typed methods), 95e770f195 (randomTriangulation, randomSimplicialFan,
randomStarTriangulation: Metropolis random flip walk, Steps => 100),
fff9c2f1f4 (starTriangulations with RegularOnly: flip walk among the star
fans instead of topcom + filter; h11=6: 1 s instead of 20 s, = CYTools),
23cf4c440b (sortedList exported + doc), f8eb85c10f (bulk regularity:
wallRows -> (G, row lists) on a fixed basis B0; coneInteriorLatticePoints
shares exact non-regularity certificates; regularities; used by triangulations
when topcom enumerates all and we keep the regular ones, i.e. simplicialFans).
UNCOMMITTED: Topcom.m2 topcomAllTriangulations parses the whole output with one
`value` (0.39 s instead of 0.86 s for 5196) and skips sort if sorted.
Comparison with CYTools/regfans: ~/src/stringtorics/benchmarks/cytools-compare/
(README.md).  h11=6 #2 (10 rays): simplicialFans fine 5.55 -> 2.37 s, all
12.1 -> 5.8 s; regfans 0.35 s.  Remaining time: wallsAndApexes per
triangulation (~0.8 s), exact interior certification (~0.4 s), bookkeeping.
Tried and rejected: the flip walk for triangulations/simplicialFans with
RegularOnly (2-3x SLOWER than topcom + filter when most are regular; diff in
rejected-triangulations-walk.diff).  Benchmark: benchmark-h6.m2; bulk
regularity prototype (with timing breakdown): prototype-bulkreg.m2.
Possible C++ (Mike: fine if generally useful, not yet): the feasibility of
many row subsets of one matrix (coneInteriorLatticePoints) with one warm glpk
LP (row bounds GLP_FR/GLP_LO, re-run glp_simplex) and certificate cache; maybe
the wall finding.  M2 versions stay as reference implementations.
Outside the package: StringTorics sortTriangulations (ReflexivePolytopes.m2:607)
should use sortedList (9 s of findAllFRVTs on #2); Topcom TEST #2 fails
(calls isTriangulation, no longer in Triangulations) -- pre-existing.
Start here next session: Mike to commit (or not) Topcom.m2; ask whether the
StringTorics session has applied the sortTriangulations fix.
Next (agreed earlier): incremental flipCandidates/wallCircuits after a flip;
isWellDefined speed; secondaryFan fixes (secondaryFan-review.md).

**Update (2026-12-06, later).**  Committed since ad5f82d41e: pullColumns
(1197a4ec5e, f27b6e5868), regularity via Z_N without DegreeMatrix (option
removed from isRegularTriangulation/regularTriangulationWeights; e36da3fe0d),
qCoordinates via Q_N^-1 instead of id // Q (c6dac1a954), flipWalk makes flips
one at a time and stops at Limit + flipCircuits helper (f6ec075069).
UNCOMMITTED, for Mike's review: increment (2), cheap flips: flipParts (core of
flipSimplices), insertSorted (binary-search insertion), newTriangulationSorted,
flipTriangulation without sorting; sortedList (skip sort if sorted, else fixed
LCG shuffle then sort) in newTriangulation and sortTriangulation.  Reason: M2
sort is quadratic on nearly sorted lists (randomint() always 0; issue #4604,
PR #4768 open -- Mike may review it).  Checked: walks/flipGraph identical to
HEAD, 38 tests pass; one flip 0.15 s -> 0.001 s at h11=404.
Benchmark: benchmark-ks.m2 (5 KS polytopes h11 404-491, tables at its end).
Open question to Mike: make flipParts/flipTriangulation typed methods now or
in the audit.  Next: randomTriangulation (random flip walk, optional
Metropolis); then incremental flipCandidates / wallCircuits after a flip
(helps random walks, Limit walks, secondaryFan); then isWellDefined speed.

**Where we are (2026-12-06).**  Last package commit: ad5f82d41e.  Fixing the
large-h11 regression (StringTorics: ~/src/stringtorics/benchmarks/
triangulations-regression.m2) before isWellDefined speed and secondaryFan.

- Increment 1 (DONE, uncommitted): `pullColumns(M, tri, vs)` (incremental
  pulling: each unused column keeps the simplices containing it; one solve per
  new simplex) used by `makeFine`; `pullVector` kept as the simple reference;
  test compares the two.  38 tests pass, doc install clean.
  `benchmark-fine.m2` (new): regularFineTriangulation 276 points 14.6 s -> 0.51 s
  (0.6: 1.66 s), 204 points 6.9 -> 0.32 s, oneStarTriangulation 7.2 -> 0.54 s;
  output identical to 0.6 (topcom points2finetriang).  Mike would rather not
  use topcom even for the placing step, if we can avoid it.
- The StringTorics report "isWellDefined > 10 min on 858 simplices" does not
  reproduce: 1.1 s with the worktree code (ask them for the exact command).
- Kreuzer-Skarke h11 = 404..491 (StringTorics `topes400to491`, 15 entries,
  406-495 rays; h11=404 gives 406, 407 or 408 rays): rays extracted to
  /tmp/tri-c/ks-rays.m2 (scratch; regenerate with `rays reflexive L#i`).  For the
  benchmark copy #0 (404), #6 (416), #8 (433), #12 (462), #14 (491).
  At h11=404: oneTriangulation(Fine) 1.0 s (1444 simplices), oneStarTriangulation
  1.7 s (1820 cones), isWellDefined 2.1 s, refinesFaceFan 0.003 s,
  isRegularTriangulation DOES NOT FINISH.
- Cause: `qCoordinates` (added in speed step (c)) does `id_(target Q) // Q` over
  ZZ: a Groebner basis of the 402 x 406 Q, > 1.5 min.  wallCircuits itself is
  0.58 s (1922 rows).
- Increment 2 (proposed, not yet tested): for the regularity test, no change of
  coordinates at all.  Take a basis B of columns (e.g. the first simplex), N the
  rest.  Heights mod linear functions can be taken with w_B = 0, and then
  z . w = z_N . w_N; so T is regular iff {t : Z_N t > 0} is nonempty (Z = wall
  circuit rows).  Exact, integer; an interior point t gives heights directly
  (t on N, 0 on B).  Still to measure: the LP and exact certificate on a cone
  of ~1900 rows in dimension 402.  secondaryCone with a DegreeMatrix (and
  regularTriangulationWeights, secondaryFan) still need a cheap change of
  coordinates (later; maybe QQ inverse of a square submatrix of Q).
  Then: KS benchmark script with the five polytopes.

- **Name of `triangulationProblem`** (private; returns `null` if a list of
  simplices triangulates the configuration, else a `String` saying why not).
  "Problem" doesn't sound right; find a better name.  Candidates so far:
  `whyNotTriangulation`, `triangulationDefect`, `nonTriangulationReason`,
  `checkTriangulation`.  The same question applies to
  `reflexivePolytopeProblem` in StringTorics; use one naming pattern for both.
  Also decide whether to export it.

- **`secondaryFan`**: reviewed 2026-12-05, see `secondaryFan-review.md`
  (argument + checks; script `secondaryFan-checks.m2`).  Correct on the
  examples, including complete fans.  Increment to do (after the StringTorics
  session's benchmarks): Homogenize option for `secondaryFan Matrix`, starting
  from `oneTriangulation`; error on a non-regular start, and on a non-fine
  start with `Fine => true`; doc fixes and a complete-fan example; a
  complete-fan TEST.  Then export it (and the key `Cones`).

- **Facets from known facet normals** (low priority; Mike, 2026-12-08).  An
  exported function, say `setFacetNormals(A, U)` (name open): U the inward
  facet normals, with <u, a> >= -1 for every column a (reflexive form; maybe
  also heights b for <u, a> >= -b).  It stores `A.cache#"facetIndices"`
  = (facet k = the columns with <u_k, a> = -1, in U's order; true) and
  `"facetSets"`, after cheap checks: every column satisfies every
  inequality, and each facet's columns have affine rank d (a missing
  normal is not detected; the caller is responsible).  StringTorics would
  call it in `raysMatrix Q` and `allPointsMatrix Q` with `facetNormals Q`
  (conv(rays Q) = Q).  Speed gain is small (`facetIndices` 0.08 s on KS#0
  and KS#14, against ~1 s for `oneStarFan`; 3 ms at h11 = 6,
  once per matrix); the main point is keeping the facet numbering in sync
  with StringTorics' facet indices.

- **Ideas from CYTools** (surveyed 2026-12-09: ~/src/projects/cytools/cytools,
  commit 72624d9, and regfans in the cytools-dev conda env).  Not here: NTFE
  (non-two-face-equivalent FRSTs, arXiv:2309.10855), being done in StringTorics;
  Kahler/Mori cones, intersection numbers, c2, GV flops (StringTorics).
  Candidates for this package, roughly in order:
  1. Restriction of a triangulation to the faces of the convex hull
     (CYTools `restrict`, `simplices(on_faces_dim=...)`); basis of 2-face
     equivalence; uses the facet data cached on the matrix.  Check first
     whether StringTorics already has it (NTFE needs it).
  2. A Triangulation from a height vector (regular subdivision that is a
     triangulation, as a Triangulation object), and a random-heights sampler
     (CYTools `random_triangulations_fast`: Gaussian around the Delaunay
     heights, or isotropic; fast but biased).  Also useful as varied starting
     points for walks.
  3. Flips along a straight line of heights h(t) = (1-t) h0 + t h1 (regfans
     `flip_linear`, with a hook at each flip); also gives "make fine by
     flipping" and a path between two regular triangulations.
  4. Flip graph limited to distance k from the seed (regfans
     `flip_subgraph(max_flips => k)`); our flipGraph's Limit counts
     triangulations.  Also a star-fan restriction for flipGraph (their
     `only_pc_triang`); starFans does the walk but returns no graph.
  5. Moving cone (support of the fine part of the secondary fan, from the
     Gale vectors).
  6. Stanley-Reisner ideal (minimal non-faces) of a triangulation; maybe
     better left to NormalToricVarieties / StringTorics.
  7. Polytope automorphisms: orbit of a triangulation, equivalence up to
     automorphisms (optionally only on faces of a given dimension).  Larger.
  8. The "fair" sampler (CYTools `random_triangulations_fair`, Algorithm 3 of
     arXiv:2008.01730): random walks in height space within the fine part of
     the secondary fan, mixed with flips; for large polytopes, where flip
     walks mix slowly.  Many tuning parameters.  Larger.
  9. Enumeration without topcom (regfans `grow4d`, C: simplex by simplex with
     backtracking, finds non-regular ones too, count-only and sampling
     modes), and regularity of a whole enumeration at once (`regular_mask`,
     walls shared between fans).
  10. Small: star / link of a cell in a triangulation; integral heights.
  Things we do that they do not: exact regularity certificates (they use
  floating point LPs with tolerances), general vector configurations.
  Their `random_flips` picks a random valid neighbor (biased toward
  triangulations with many neighbors; no Metropolis correction).

- **Displaying triangulations** (2026-12-09).  Neither CYTools nor regfans
  draws anything (only a one-line text summary; flip graphs as networkx
  graphs).  Cheap options: an SVG picture for 2D point sets (shows in the HTML
  doc); export of 3D fans / polytopes to a viewer; flip graphs to Graphviz or
  the M2 Graphs package.

- **Audit of every function**: tracked in `AUDIT.md` (checklist, order,
  status, findings).  Complete fans first.

- **Port `coneInteriorLatticePoint`** from StringTorics (`MyPolyhedra.m2`) to
  replace the private `interiorLatticePoint` / `coneFullDim` here, at the
  start of audit area 2 (regularity).  Decide where it lives (probably not
  this package; Polyhedra or Core?).  Make regularity answers certified:
  "regular" by checking the lattice point exactly; "not regular" by an exact
  Farkas certificate (a nonzero nonnegative combination of the rows equal
  to 0), not by the floating-point LP alone.

- **Decisions from the old comment block at the top of `Triangulations.m2`**
  (Mike is removing it; recorded here so they aren't lost):
  - Export `secondaryFan` (and the key `Cones`), after its review.
  - DONE 2026-12-04 (both removed). Remove `naiveIsTriangulation` (decided 2026-12-02): it was never
    exported, and nothing outside this file uses it.  The unexported
    `isTriangulation` is the same alias; probably remove it too.
  - The other items there are covered by `AUDIT.md`: `interiorLatticePoint`
    unexported (to be replaced by the `coneInteriorLatticePoint` port), the
    engine code for regularity, non-fine inputs to `neighbors` /
    `generateTriangulations`, a fine regular triangulation of an acyclic
    vector configuration, front-page examples (a polytope and a fan),
    checking all docs.

- **DONE 2026-12-04. Drop `T.cache#"point set"`** (decided 2026-12-02).  Nothing reads it
  except tests.  A point-set triangulation is stored as its homogenized
  vector configuration (`vectors`, `matrix`); say so in the `triangulation`
  doc.  Keep the field name `vectors` (not `rays`).  Edits: the line setting
  it in `triangulation(Matrix, List)`; in the constructor TEST, the two
  asserts on it (the `numRows matrix` asserts next to them already check the
  same thing); in the test with `t0, t1, t2`, replace the assert by
  `numRows matrix t == numRows A`.

- **Star triangulations** (discussed 2026-12-02; interface still to be
  designed and checked):
  - DONE 2026-12-04: `refinesFaceFan T` (exported), with private
    `facetIndices M`; cross-checked on the cube (64 star fans either way).
  - Agreed names (2026-12-04): `triangulations` / `oneTriangulation`
    (defaults: all, i.e. Fine => false, RegularOnly => false, everything,
    not just those connected to regular ones); `simplicialFans` /
    `oneSimplicialFan` and `starTriangulations` / `oneStarTriangulation`
    (defaults Fine => true, RegularOnly => true; star ones returned as fans
    on A, origin dropped); `Limit` via the flip walk.  Options say what,
    the package decides how (ConnectedToRegular default null).
  - For filters over many fans: `T.cache` is per object, so compute
    `facetIndices` once and pass it in, rather than relying on the cache.
  - Main representation for reflexive/toric work: the complete fan (vector
    configuration A, simplices of size d), not the point set A + origin.
    Mike tentatively agrees; wants to see the interface first.
  - For a complete fan, "star" should probably mean: refines the face fan
    of conv(A) (the vectors of each cone lie on a common facet).  For a
    point set / pointed vector configuration: every simplex contains a
    chosen column (option; default last column).
  - Which vectors to include (e.g. facet-interior points) is the caller's
    choice; the package code is independent of it.
  - Claim to write up (checked on one example): a regular triangulation of
    A is star iff its secondary cone contains the all-ones height in its
    closure.  Then a flip walk restricted to star triangulations reaches
    all regular star ones.  Open: are the fine ones around the all-ones ray
    connected?
  - Conversions star point-set triangulation <-> fan; a `Star` filter for
    `flipGraph` / `secondaryFan`; rework `fineStarTriangulation`,
    `regularFineStarTriangulation`.
  - The secondary fan is not complete for vector configurations (it is
    complete exactly for acyclic ones); tests of `secondaryFan` on complete
    fans must sample heights from its support.

- **Move the chirotope functions to Topcom** (decided 2026-12-02): the
  `Chirotope` type, `chirotope` (Matrix, String), `naiveChirotope`,
  `toString Chirotope`, `Chirotope == Chirotope`, their doc nodes and tests.
  They only wrap Topcom's `chirotopeString` / `naiveChirotopeString`, and
  nothing else in Triangulations uses them.  Triangulations re-exports
  Topcom, so users still get them.  StringTorics uses
  `chirotope(..., Homogenize => false)` in a doc example and a test; it
  keeps working.  A native (topcom-free) chirotope, e.g. for computing
  flips without topcom, would be new code later.

- **Point set vs vector configuration: one rule** (agreed 2026-12-04).
  - Only the `triangulation` constructor homogenizes; the simplex size
    decides (d+1 elements: point set; d: vector configuration).
  - Functions about a triangulation take a `Triangulation`.  The `(A, tri)`
    forms that are in the released package (stable v0.6) become one-line
    wrappers `f(A, tri) := opts -> f(triangulation(A, tri), opts)`, with no
    `Homogenize` option.  This fixes `isRegularTriangulation(A, tri)` /
    `regularTriangulationWeights(A, tri)` with `Strategy => Topcom` (they
    homogenize fans) and the `Homogenize => false` trap of
    `generateTriangulations(A, tri)` / `flipGraph(A, tri)`.
  - `Homogenize` on `triangulation` adds nothing (the size always decides):
    make it a no-op, or remove it.
  - Matrix-only forms keep `Homogenize` (default true); add it to
    `secondaryFan Matrix`.
  - Naming in code: `A` = configuration as the user gives it; `M` = the
    vector configuration used (`matrix T`, homogenized for point sets);
    `tri` = list of simplices; `T` = Triangulation.  Private helpers take
    `(M, tri)` and never homogenize.  Rename `Amat`, `A1`, ... as each
    function is touched.
  - DONE 2026-12-04: removed `isWellDefined(Matrix, List)` (new on this
    branch, not in stable).
  - DONE 2026-12-04: `(A, tri)` wrappers for isFine, isStar, flipCandidates,
    wallCircuits, secondaryCone, volumeVector, isRegularTriangulation,
    regularTriangulationWeights, generateTriangulations, flipGraph;
    `Homogenize => null` default in flipGraph / generateTriangulations
    (option (a)).  Still to do: `secondaryFan Matrix` Homogenize;
    `fineStarTriangulation(A, tri)` (with the star redesign).

- **`triangulations` (step 2a, DONE 2026-12-04).**  Retry on empty topcom
  output: up to 3 attempts, always warning, then error (only when an empty
  answer is impossible: Fine => false, spanning).  Remove the retry if the
  warning never shows up.  To write up (proof note): the heights giving fine
  triangulations form a convex set (point i is used iff w_i < g_i(w), g_i a
  minimum of linear functions, hence concave), so topcom's regular search
  with Fine => true is complete; same argument for vector configurations.
  Later: `refinesFaceFan` / star functions accept precomputed facets (a
  ReflexivePolytope in StringTorics will know its facets).
- **Next: 2b `oneTriangulation`** (design needed: a fine regular one may not
  exist for vector configurations; fallbacks per case).

- **TOPCOM bug (report upstream).**  Homebrew TOPCOM 1.1.2:
  `points2finetriang` (with or without `--regular`) returns invalid output
  (cells of 5-8 points) for the point set: 8 cube vertices (+-1,+-1,+-1)
  plus the face center (1,0,0); also with a second face center (0,1,0).
  Fine: square + edge midpoint, tetrahedron + edge midpoint, cube + edge
  midpoint.  The enumerations (points2finetriangs etc.) gave valid output on
  the same input.  `topcomRegularFineTriangulation` uses it, hence so do
  `regularFineTriangulation`, `regularFineFanTriangulation`,
  `someTriangulation`, the star constructors, and the Matrix forms of
  `generateTriangulations`, `flipGraph`, `secondaryFan`.  `oneTriangulation`
  avoids it (placing triangulation + pulling).  DONE 2026-12-04: those
  functions now call `oneTriangulation`; `makeFine` reimplemented with
  `pullVector` (support-increasing flips = stellar subdivisions, so it always
  kept regularity; the old version was just 20x slower).  `Topcom`'s own
  `topcomRegularFineTriangulation` is unchanged: document the bug there?
- **`oneTriangulation` (step 2b, DONE 2026-12-04).**  TODO: the case of a
  vector configuration that is neither pointed nor totally cyclic uses
  `first triangulations(..., RegularOnly => true)` (slow); find a direct
  method (e.g. reduce modulo the lineality space).
- **Uncertified LP seen in practice.**  `coneInteriorLatticePoint` returned
  {null, ...} (so isRegularTriangulation fell back to topcom, with the
  warning) for one of 31 random point sets: setRandomSeed 8; random(ZZ^3,
  ZZ^9, Height => 20), with placing + pulling + isRegularTriangulation on
  each.  Investigate the rounding in cilpExactInterior / cilpExactCertificate.

- **TOPCOM bugs: keep the list in `topcom-bugs/`** (README.md plus one
  `.in` file per case; Mike will send it to the TOPCOM authors).  Add every
  new TOPCOM failure there, with the command, the input, what is printed, and
  what is expected.  Current cases: `points2finetriang` invalid on a point set
  (cube + face center) and on a totally cyclic vector configuration;
  `points2finetriang(s)` assertion failure (FineTriang.cc:46).  Note: the
  directory is installed with the package (AuxiliaryFiles); move it out if
  that is not wanted.
- **Remove `delaunaySubdivision`** (decided 2026-12-04); keep
  `delaunayWeights`.  In the `delaunayWeights` doc node, show how to get the
  Delaunay subdivision (`regularSubdivision(A, matrix{delaunayWeights A})`,
  Polyhedra) and how to triangulate it (it need not be a triangulation when
  points are cospherical: e.g. perturb the weights generically, or refine).
  It is in stable's export list: removing it changes the API (Mike decided).
- **Chirotope functions to Topcom** (entry above): confirmed by Mike
  2026-12-04 that the package no longer uses them.
- **Step 3 DONE 2026-12-04:** `simplicialFans`, `oneSimplicialFan`,
  `starTriangulations`, `oneStarTriangulation` (exported, documented,
  tested; private helpers `starSetup`, `boundaryFan`).  `starTriangulations`
  works on the point set A + origin (topcom's regular search when
  RegularOnly), then keeps the star ones: on the h11=6 example (10 rays) it
  took 6 s, versus 92 s via all fine fans + regularity test + refinesFaceFan
  (same 239 answers).  Later:
  - faster star enumeration: a flip walk among star triangulations (the
    chambers of the secondary fan around the all-ones height);
  - `simplicialFans(A)` with RegularOnly enumerates all fans and tests each
    for regularity (Engine): ~90 s on that example (2968 fine fans).  Speed up
    the regularity test (secondaryCone), or use topcom's regular search on
    vector configurations where it is reliable;
  - `Limit` for these functions (step 4);
  - precomputed facets as an optional argument (for ReflexivePolytope).
- **Random triangulations** (Mike, 2026-12-04; method open).  Options:
  (1) a random walk on the flip graph (restricted by Fine / RegularOnly /
  star, as in flipWalk); for a uniform distribution, use Metropolis-Hastings:
  move to a random neighbor T' with probability min(1, deg T / deg T'),
  where deg = number of neighbors in the restricted graph; mixing time
  unknown.  (2) For regular ones: random heights (each gives a regular
  triangulation; biased toward large secondary cones), e.g. random heights
  near the all-ones height for random FRSTs.  (I believe CYTools has both a
  "fast" random-heights method and a "fair" random-walk method; check.)

- **Speeding up the flip walk** (started 2026-12-04; `benchmark-walk.m2`
  measures it).  ms per triangulation (fan walk all / regular; grid all /
  regular): original 3.18 / 15.97 / 3.10 / 16.44; after (a) wallsOf (linear)
  + circuitOf cache in M.cache#"circuits": 1.94 / 5.35 / 1.84 / 5.69; after
  (b) indexed bistellarFlip (simplicesContaining, linkOf, flipSimplices):
  1.23 / 4.26 / 1.24 / 5.16; after (c) regularity (wallCircuits oriented by
  an apex, insertion walls from cached circuits instead of solve,
  secondaryCone via a cached integer left inverse of Q, degreeMatrix cached):
  1.24 / 3.18 / 1.20 / 3.48.  topcom: 0.32 (all fans).  isRegularTriangulation
  on all 8387 triangulations of the h11=6 fan: 2.0 -> 0.74 ms each;
  refinesFaceFan (facets cached in M.cache, not T.cache) on its 2968 fine
  ones: 19.1 s -> 0.17 s.  Now per regularity test (fan, ms): wallCircuits
  0.40, secondaryCone 0.10, coneInteriorLatticePoint 0.23 (the LP itself
  0.04; the rest is the exact certificate).  Next candidates: the exact
  certificate (keep in sync with StringTorics), the per-wall work in
  wallCircuits.  Smaller: newTriangulation re-sorts simplices that callers
  already sorted.  The old private `link` is now unused.  Mike's BENCHMARK
  (h11=7) shows isWellDefined at ~88 ms per triangulation: look at that.
  If still far from topcom: integer-coded simplices, incremental updates.
- **Speed up isWellDefined** (planned 2026-12-05, on hold while the StringTorics
  session benchmarks against the current code).  Now ~13 ms per triangulation
  (h11=6 fans): (W) syz per wall 8.2, (A) solve per simplex 2.8, (B) det per
  simplex 1.4.  Plan: wallVector(M, w) = phi . M_i over all columns (phi the
  normal of the wall w), stored in M.cache#"wallVectors" (MutableHashTable
  w => (s, hasPos, hasNeg), or false if w is dependent, since ??= recomputes a
  stored null).  Then (W) reads it; (B) t is a basis iff w = t - {t#0} is
  independent and s_w#(t#0) != 0; (A) phi . u0 = sum of s_w#i over i in t0, so
  u0 in cone(t) iff for each a in t that sum and s_w#a (w = t - {a}) do not
  have opposite signs.  Same messages and check order.  Check against the old
  code on valid and broken lists (a simplex removed or replaced, two
  triangulations combined, a duplicate, a dependent simplex), including QQ input.
  Cache size: at most C(n, m-1) walls; note it for large configurations.
