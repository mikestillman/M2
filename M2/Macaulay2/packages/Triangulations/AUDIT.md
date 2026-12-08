# Triangulations package: audit

Mike's audit of every function in the package.  Complete fans (totally
cyclic vector configurations) are the most important case.

## Checklist (for each function)

1. **Contract**: what it should compute, for each input type: point set,
   pointed vector configuration, complete fan.
2. **Code vs contract**: does it handle each type, or silently assume a
   point set / homogenize?  Which backend (topcom, engine, own code)?  Does
   topcom still run under `Strategy => Engine`?
3. **Correctness**: a short argument, or a literature pointer.  Note gaps.
4. **Tests**: a test with real assertions for each input type, complete fans
   especially.
5. **Docs**: the agreed doc standard (typed inputs/outputs, every option with
   default and meaning, input types allowed, failure modes, fast example with
   asserts, SeeAlso).
6. **Efficiency**: anything quadratic or worse that will hurt at h11 ~ 20-30.

Findings become TEST blocks (failing first), then fixes in small increments
that Mike reviews.

Status: not started / reviewing / issues / done.

## 1. Foundations

| function | status | notes |
|---|---|---|
| `triangulation` | issues | F1, F2 fixed (2026-12-04); F7 partly (doc says no validity check, point sets stored homogenized) |
| `vectors` | issues | F3 |
| `isFine` | issues | F2 (only the `(Matrix, List)` form is still unchecked), F6 |
| `isStar` | issues | F5 |
| `degreeMatrix` | issues | F4 |
| `chirotope`, `naiveChirotope` | moving | to Topcom; see TODO.md |
| `isWellDefined` | done | proof in `isWellDefined-proof.md`; diagnostics via `triangulationProblem`; proof write-up fixes pending (Step 2 last case needs $\gamma \ne \sigma_\pm$; $2\varepsilon \to \varepsilon$; remark on $m = 1$); randomized cross-check not done |

### Area 1 findings (2026-12-02)

Read-only review of `triangulation`, `vectors`, `isFine`, `isStar`,
`degreeMatrix` (code at `Triangulations.m2:112-250, 582-596, 798-800`; docs
at the nodes for each).  Each finding was checked by running the code.

- **F1 (bug) `triangulation` does not sort `max` correctly.**  It computes
  `tri//sort/sort`: it sorts the outer list *before* sorting each simplex.
  With `A` the fan of P^2 plus the ray (1,1),
  `max triangulation(A, {{3,0},{1,2}})` is `{{1,2},{0,3}}`, not sorted, and
  `triangulation(A, {{3,0},{1,2}}) == triangulation(A, {{0,3},{1,2}})` is
  `false`.  `==` is `===`, so equality of triangulations depends on the
  input order.  The `(max, Triangulation)` doc promises a sorted outer list.
  Fix: `sort(tri/sort)`.  Test: the equality above.
- **F2 (bug) indices are not range-checked.**  `triangulation(V, {{-1,0,1}})`
  and `triangulation(V, {{0,1,7}})` (V has 4 columns) are accepted.
  `isFine(V, {{0,1,2},{0,1,7}})` returns `true` (it counts distinct indices).
  Fix: check `0 <= i < numColumns A` in `triangulation` (an error), as
  `triangulationProblem` now does.  The `(Matrix, List)` forms of `isFine`
  and `isStar` do no checking at all (documented for validity, not for
  indices); decide whether to check there too.
- **F3 (doc) `vectors`** says "If T was constructed with the default
  Homogenize => true"; the default is `null` (inferred from simplex sizes).
- **F4 (doc) `degreeMatrix`** says the output is $(N-d) \times N$; that
  assumes rank $A = d$.  In general it has $N - \operatorname{rank} A$ rows.
  The doc claims a $\mathbb{Z}$-basis of $\ker A$; `syz` gives a generating
  set, and in 20 random 3x7 tests it had the right number of rows and
  maximal minors with gcd 1 (so a basis), but this is not guaranteed by
  `syz`'s contract; check or document.  (Sizes for a point set: uses the
  homogenized matrix, correctly.)
- **F5 (contract) `isStar` on complete fans** is always `false`: no ray lies
  in every cone of a complete fan.  For pointed vector configurations,
  "star w.r.t. the last vector" makes sense.  Decide the contract for
  complete fans (always false? not applicable?) and document it.  The doc
  input says only `A:Matrix`; say points or vectors.
- **F6 (doc) `isFine`** doc says "every point"; for vector configurations
  it is every vector, and a zero column (never usable) makes every
  triangulation non-fine.  Say so.
- **F7 (doc) `triangulation`** says "Very little computation is performed";
  it should say plainly that it does not check that `T` is a triangulation
  (use `isWellDefined`), and that repeated simplices are kept.
  `toExternalString` writes `Homogenize => false` with the homogenized
  vectors, so a point-set triangulation reads back as the equivalent vector
  configuration (equal under `==`); fine, but worth a sentence.

Not yet reviewed in area 1: tests for complete fans in `isFine` / `isStar`.

## 2. Regularity

| function | status | notes |
|---|---|---|
| `wallCircuits` | not started | |
| `secondaryCone` | not started | rows include redundant inequalities |
| `isRegularTriangulation` | reviewing | Engine now certified via `coneInteriorLatticePoint` (2026-12-04), topcom fallback with a warning; correctness rests on `secondaryCone` (not yet audited) |
| `regularTriangulationWeights` | reviewing | Engine returns exact integer weights (2026-12-04) |
| `delaunayWeights`, `delaunaySubdivision` | not started | |
| `interiorLatticePoint`, `coneFullDim` (private) | done | removed; replaced by `coneInteriorLatticePoint` (copied from StringTorics for now) |

## 3. Flips

| function | status | notes |
|---|---|---|
| `flipCandidates` | not started | |
| `flips` | not started | uses `topcomFlips` |
| `bistellarFlip` | not started | |
| `neighbors` | not started | |

## 4. Enumeration

| function | status | notes |
|---|---|---|
| `flipGraph` | not started | |
| `generateTriangulations` | not started | |
| `allTriangulations` | not started | |
| `secondaryFan` (private) | reviewed, issues | 2026-12-05: argument and checks in `secondaryFan-review.md` (complete fans: agrees with topcom on fan7, h11=6; support is the pointed cone pos(Q); generic points in exactly one cone).  To fix before export: `secondaryFan Matrix` always homogenizes; non-regular start accepted; `Fine => true` needs a fine start; doc |

## 5. Constructions

| function | status | notes |
|---|---|---|
| `regularFineTriangulation` | not started | |
| `regularFineStarTriangulation` | not started | |
| `regularFineFanTriangulation` | not started | |
| `someTriangulation` | not started | |
| `makeFine` | not started | |
| `fineStarTriangulation` | not started | |

## 6. Invariants

| function | status | notes |
|---|---|---|
| `volumeVector` | not started | |
| `gkzVector` | not started | |
