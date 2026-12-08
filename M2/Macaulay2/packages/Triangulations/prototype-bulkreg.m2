-- Prototype: regularity of many fine triangulations of one configuration,
-- sharing the wall rows (one global table) and the non-regularity certificates.
needsPackage("Triangulations", FileName => "/Users/mike/src/M2-worktree/triangulations-iswelldefined/M2/Macaulay2/packages/Triangulations.m2")
debug Triangulations

-- bulkRegular(M, tris): a list of booleans; tris: fine triangulations of the columns of M
-- (lists of sorted simplices).  Exact: true comes with a certified interior point,
-- false with a certificate y >= 0, y G = 0, reused for later triangulations.
bulkRegular = (M, tris) -> (
    n := numcols M;
    B0 := first first tris;   -- a fixed basis (any simplex)
    N0 := toList(0 .. n-1) - set B0;
    rowId := new MutableHashTable;   -- {inTri, notInTri} => row number
    rows := new MutableList;         -- row number => integer row on N0
    wallKey := new MutableHashTable; -- (c, a) => row number
    certs := new MutableHashTable;   -- row number => list of certificates (Sets) containing it as max
    stats := new MutableHashTable from {"lp" => 0, "cert" => 0};
    rowOf := (c, a) -> wallKey#(c, a) ??= (
        z := circuitOf(M, c);
        if z#(position(c, i -> i == a)) < 0 then z = - z;
        key := {c_(positions(z, zi -> zi > 0)), c_(positions(z, zi -> zi < 0))};
        rowId#key ??= (
            r := new MutableList from (n : 0);
            scan(#c, k -> r#(c#k) = z#k);
            rN := (toList r)_N0;
            d := lcm apply(rN, a -> denominator(a * 1_QQ));
            rows#(#rows) = apply(rN, a -> lift(d * a * 1_QQ, ZZ));
            #rows - 1));
    results := for tri in tris list (
        ids := unique for ca in wallsAndApexes tri list rowOf ca;
        S := set ids;
        known := any(ids, i -> certs#?i and any(certs#i, C -> isSubset(C, S)));
        if known then (stats#"cert" = stats#"cert" + 1; false) else (
            stats#"lp" = stats#"lp" + 1;
            G := matrix (toList rows)_ids;
            r := coneInteriorLatticePoint(- G);
            if r#0 === null then error "no certified answer";
            if r#0 then true else (
                C := set ids_(positions(r#1, y -> y > 0));
                m := max toList C;
                certs#m = append(certs#m ?? {}, C);
                false)));
    << "rows " << #rows << ", LPs " << stats#"lp" << ", settled by certificate " << stats#"cert"
       << ", certificates " << sum(values certs, length) << endl;
    results)

A = transpose matrix {{-1, -1, -1, 0}, {-1, -1, 0, -1}, {-1, -1, 0, 0}, {-1, 0, -1, 0}, {-1, 0, 0, -1}, {0, -1, -1, 0}, {0, -1, 0, -1}, {0, 1, -1, 1}, {1, 0, 1, -1}, {1, 1, 1, 1}};
tris = topcomAllTriangulations(A, Homogenize => false, Fine => true, ConnectedToRegular => false, RegularOnly => false);
vecs = transpose entries A;
Ts = for t in tris list newTriangulation(A, vecs, t);
t1 = first elapsedTiming (old = for T in Ts list isRegularTriangulation T);
<< "isRegularTriangulation each: " << t1 << " s" << endl;
t2 = first elapsedTiming (bulk = bulkRegular(A, tris));
<< "bulkRegular: " << t2 << " s" << endl;
<< "same answers: " << (old === bulk) << ", regular: " << #select(bulk, identity) << endl;
t3 = first elapsedTiming (for tri in tris do wallsAndApexes tri);
<< "wallsAndApexes alone: " << t3 << " s" << endl;
-- the LPs alone, on the matrices the prototype solves (regular ones only)
G0 = for i in positions(bulk, identity) list (
    M := A; n := numcols M; B0 := first first tris; N0 := toList(0 .. n-1) - set B0;
    wallMatrixN Ts#i);
t4 = first elapsedTiming (for G in G0 do coneInteriorLatticePoint(- G));
<< "coneInteriorLatticePoint on the 2176 regular: " << t4 << " s" << endl;
t5 = first elapsedTiming (for G in G0 do rawConeInteriorPoint raw (- G));
<< "  of which the LP: " << t5 << " s" << endl;
