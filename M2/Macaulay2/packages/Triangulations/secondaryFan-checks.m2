-- Checks of secondaryFan (see secondaryFan-review.md).  Not a test; takes ~40 s.
-- Run from the M2 directory of the source tree:
--   M2 --no-readline --silent --stop Macaulay2/packages/Triangulations/secondaryFan-checks.m2 < /dev/null
needsPackage("Triangulations", FileName => "Macaulay2/packages/Triangulations.m2")
needsPackage "Polyhedra"
debug Triangulations
-- check(A): secondary fan of the complete fan configuration A (vectors)
checkFan = (label, A, fine) -> (
    T0 := oneSimplicialFan(A, Fine => fine);
    (t, F) := toSequence elapsedTiming secondaryFan(T0, Fine => fine);
    Q := F.DegreeMatrix;
    ref := simplicialFans(A, Fine => fine);   -- topcom enumeration + regularity
    << label << (if fine then " (fine)" else " (all)") << ": " << #F.Triangulations << " cones, " << #F.Edges
       << " edges, " << t << " s; topcom regular: " << #ref
       << "; same set: " << (set(F.Triangulations/max) === set(ref/max)) << endl;
    -- points of the support (pos of the columns of Q) and outside it
    setRandomSeed 1;
    n := numcols A;
    inside := for k to 199 list Q * transpose matrix {for i to n-1 list random(1, 10^9)};
    outside := for k to 49 list -(Q * transpose matrix {for i to n-1 list random(1, 10^9)});
    inClosed := (Z, t) -> all(flatten entries (Z * t), x -> x >= 0);
    inOpen := (Z, t) -> all(flatten entries (Z * t), x -> x > 0);
    -- with fine = true, false is expected here: the fine cones do not cover the support
    << "  inside: every point in exactly one open cone: "
       << all(inside, t -> number(F.Cones, Z -> inOpen(Z, t)) == 1)
       << (if fine then " (false expected: fine cones only)" else "")
       << "; outside: in no closed cone: " << all(outside, t -> not any(F.Cones, Z -> inClosed(Z, t))) << endl;
    F)
-- edges vs cones sharing a facet (small examples only)
checkEdges = F -> (
    C := apply(F.Cones, Z -> polyhedronFromHData(-Z, map(ZZ^(numrows Z), ZZ^1, 0)));
    N := numcols first F.Cones;
    adj := set flatten for i to #C-1 list for j from i+1 to #C-1 list (
        if dim intersection(C#i, C#j) == N-1 then (i,j) else continue);
    E := set apply(F.Edges, e -> (e#0, e#1));
    << "  edges = pairs of cones sharing a facet: " << (adj === E) << " (" << #adj << " pairs)" << endl)
F7 = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
A6 = transpose matrix {{-1,-1,-1,-1},{-1,-1,-1,0},{-1,0,-1,0},{-1,0,0,1},{0,-1,-1,-1},
    {0,-1,0,-1},{0,1,-1,0},{0,1,2,2},{1,0,-1,-1},{1,0,2,0}}
H = transpose matrix {{1,0},{1,1},{0,1},{-1,0},{-1,-1},{0,-1}}  -- hexagon fan in R^2
for fine in {false, true} do checkEdges checkFan("hexagon", H, fine)
for fine in {false, true} do checkEdges checkFan("fan7", F7, fine)
for fine in {true, false} do checkFan("h11=6", A6, fine)
-- further checks: fine region, a half-plane configuration, bad input
inOpen = (Z, t) -> all(flatten entries (Z * t), x -> x > 0);
inClosed = (Z, t) -> all(flatten entries (Z * t), x -> x >= 0);
F7 = matrix {{-1,-1,-1,-1,0,1,1},{-1,-1,-1,0,-1,-1,2},{-1,-1,0,-1,-1,0,2},{-1,0,2,-1,-1,-1,2}}
-- fine region: each generic point is in at most one fine open cone, and in one
-- iff the (unique) full-fan cone containing it is fine
Fall = secondaryFan(oneSimplicialFan(F7, Fine => false), Fine => false);
Ffine = secondaryFan(oneSimplicialFan F7, Fine => true);
Q = Fall.DegreeMatrix; setRandomSeed 2;
pts = for k to 299 list Q * transpose matrix {for i to 6 list random(1, 10^9)};
ok = all(pts, t -> (
    i := position(Fall.Cones, Z -> inOpen(Z, t));
    nf := number(Ffine.Cones, Z -> inOpen(Z, t));
    nf == (if isFine Fall.Triangulations#i then 1 else 0)));
<< "fine region consistent with the full fan: " << ok << endl;
-- neither pointed nor totally cyclic: vectors in the closed upper half plane
V = transpose matrix {{1,0},{2,1},{0,1},{-1,1},{-1,0},{1,2}}
FV = secondaryFan(oneTriangulation(V, Homogenize => false, Fine => false), Fine => false);
ref = triangulations(V, Homogenize => false, RegularOnly => true);
QV = FV.DegreeMatrix;
ptsV = for k to 199 list QV * transpose matrix {for i to 5 list random(1, 10^9)};
<< "half plane: " << #FV.Triangulations << " cones, topcom regular " << #ref << ", same: " << (set(FV.Triangulations/max) === set(ref/max))
   << "; generic points in one open cone: " << all(ptsV, t -> number(FV.Cones, Z -> inOpen(Z, t)) == 1) << endl;
-- bad input 1: secondaryFan Matrix on fan rays treats them as points
G = secondaryFan F7;
<< "secondaryFan F7: rows of matrix = " << numrows matrix first G.Triangulations << " (homogenized), " << #G.Triangulations << " triangulations" << endl;
-- bad input 2: a non-regular start
A = transpose matrix {{0,3},{0,1},{-1,-1},{1,-1},{-4,-2},{4,-2}}
Tnr = triangulation(A, {{0,1,2},{1,3,5},{2,3,4},{0,1,5},{0,2,4},{3,4,5},{1,2,3}})
H = secondaryFan Tnr;
<< "non-regular start: " << #H.Triangulations << " triangulations, first regular: " << isRegularTriangulation first H.Triangulations << endl;
exit 0
