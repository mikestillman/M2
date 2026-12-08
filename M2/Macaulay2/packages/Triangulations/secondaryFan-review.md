# Review of `secondaryFan` (2026-12-05)

`secondaryFan T` = `flipGraph(T, RegularOnly => true, Fine => ...)` (a walk over
flips, keeping only regular triangulations), then `secondaryCone` of each
triangulation found, all in one degree matrix Q (rows: a basis of ker M).
Checks: `secondaryFan-checks.m2` in this directory.

Notation: M is the m x n configuration matrix (a point set is homogenized), w a
height vector (one entry per column), t = Q w its coordinates modulo the row
space of M.  A cell s is in the regular subdivision of w iff some linear l has
l(v_i) = w_i on s and l(v_i) < w_i off s ("lower faces").

## Correctness argument

1. **All flips of T are found** (`flipCandidates`, `flipSimplices`).  A circuit
   Z = (Z+, Z-) is flippable in T iff for one side, say Z+, the cells Z - {v}
   (v in Z+) all have the same link L in T, i.e. L * T+ is a subcomplex of T
   (De Loera-Rambau-Santos, Thm 4.4.1); the flip replaces L * T+ by L * T-.
   `flipSimplices` tests exactly this (links compared with `linkOf`).
   - If #Z+ >= 2: for s in L and v != v' in Z+, the cells s | (Z - {v}) and
     s | (Z - {v'}) share a facet, so c = s | Z is a wall (`wallsOf`); its
     kernel vector is Z, with zeros on s (Z may be smaller than m+1), and
     `flipCandidates` keeps only the nonzero entries.
   - If Z+ = {v}: v is in the cone over Z-, so v is unused in T, and for s in L
     the set (s | Z - {v}) | {v} is one of the insertion walls sigma | {v}.
   - A totally cyclic circuit (one side empty, e.g. 0 in the interior of the
     cone over Z, common in complete fans) has only one triangulation, so it
     is not a flip; `flipSimplices` returns null.

2. **The walk reaches every regular triangulation.**  The closed secondary
   cones of the regular triangulations cover a convex cone, the support: in
   t-coordinates, pos(columns of Q) (the Gale vectors).  It is full
   dimensional (the columns of Q span).  For a point set (acyclic) it is the
   whole space; for a totally cyclic configuration (complete fans) it is a
   pointed cone, so the secondary fan is not complete; otherwise in between.
   Two generic interior points are joined by a segment in the interior of the
   support that meets only codimension-1 cones; crossing such a wall, the two
   triangulations differ by one flip (the coarsening at the wall merges L * T+
   into L * conv(Z)).  So the regular triangulations are connected by flips
   among themselves, and the walk (which only passes through regular ones)
   finds all of them.
   - `Fine => true`: for each column p, let g_p(w) = min{ sum l_i w_i :
     sum l_i v_i = v_p, l >= 0, l_p = 0 } (concave in w).  p is used iff
     w_p < g_p(w), a sublevel set of the convex function w_p - g_p.  So the
     fine region is convex (open), the same argument applies inside it, and a
     wall crossing inside it keeps the support (a flip with both sides of size
     >= 2).  This needs a fine starting triangulation: for another support S,
     the region "exactly S used" involves w_p > g_p(w) and need not be convex.

3. **`secondaryCone` is the closed secondary cone.**  Rows (`wallCircuits`):
   - each wall c = s1 | s2 (apexes a, b): with z the circuit oriented positive
     on a, b and l linear with l = w on s1, z . w = z_b (w_b - l(v_b)); so
     z . w > 0 iff b is lifted above the hyperplane of s1 (convexity across
     the wall);
   - each unused v: z . w > 0 iff v is lifted above the cell containing it.
   The piecewise linear function interpolating w on the cells is convex on
   the (convex) support iff it is convex across every wall; with the unused
   points above it, w induces T.  In a complete fan, the totally cyclic wall
   circuits (all z_i > 0) are among these rows; they bound the support.
   Rows can be redundant (several walls can give one circuit; we deduplicate
   by circuit, but facets of the support can repeat across cones).

4. **Regularity test**: `isRegularTriangulation` (Engine, certified by
   `coneInteriorLatticePoint`; topcom fallback with a warning).

Not proved here, but checked (below): every edge of the result joins two
cones that share a facet, and conversely (the flip graph of the regular
triangulations is the graph of the fan; DLRS Ch. 5).

## Checks (all passed)

| configuration | cones | edges | = topcom's regular ones |
|---|---|---|---|
| hexagon fan in R^2 (6 rays) | 18 | 30 | yes |
| fan7 (7 rays in R^4) | 17 | 23 | yes |
| fan7, Fine | 10 | 12 | yes |
| h11=6 fan (10 rays in R^4), Fine | 1385 | 4490 | yes (6.4 s) |
| h11=6 fan, all | 4900 | 17512 | yes (24 s) |
| 6 vectors in a closed half plane (neither pointed nor totally cyclic) | 15 | | yes |

- 200-300 random points t = Q lambda (lambda > 0 random up to 10^9, so in the
  interior of the support): each lies in exactly one open cone.  (With lambda
  up to 1000, one point in 200 lay exactly on a wall.)
- 50 points -Q lambda (outside the support, which is pointed): in no closed cone.
- hexagon, fan7: edges = pairs of cones whose intersection has codimension 1
  (Polyhedra).
- fan7, Fine: a generic point is in a fine cone iff the cone of the full fan
  containing it belongs to a fine triangulation.
- The package TEST covers the 6-point "mother" point set.

## Problems (to fix in one increment, then export)

1. `secondaryFan Matrix` always homogenizes (`regularFineTriangulation A`):
   `secondaryFan F7` gives the 7 triangulations of the point set, not the 17
   fans.  Add `Homogenize` (default true) and start from
   `oneTriangulation(A, Homogenize => h, Fine => opts.Fine)` (with
   Fine => false no fine triangulation is needed).
2. A non-regular start is accepted: from the mother triangulation the result
   is that triangulation (cone not full dimensional) plus the 17 regular ones.
   Should be an error.
3. `Fine => true` with a non-fine start: the answer can be incomplete (see 2
   above).  Error, or say so in the doc.
4. Doc: "their union is a convex cone" -> "the closure of their union"; add a
   complete-fan example (the main case).  TODO.md said the flips come from
   `topcomFlips`; they come from `flipCandidates` now.  Add a complete-fan TEST
   (fan7 vs topcom, inside/outside points).
5. Speed: ~5 ms per cone on h11=6 (mostly the walk).  Later.
