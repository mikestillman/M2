-- Tests for the live cone LP (e/interface/polyhedra.h; the code is in
-- e/polyhedra/cone-lp.cpp): is the open cone {x : z . x > 0 for every row z}
-- nonempty?  A cone LP is a RawComputation: rows are added and deleted,
-- rawStartComputation solves it (starting from the previous solve), and
-- rawConeLPResult gives (status, t, w, x, y):
--   status 0: Interior, w an integer vector with z . w > 0 for every row
--   status 1: Empty, y >= 0, y != 0, sum y_i z_i ~ 0 (y by row position)
--   status 2: Unknown.
-- rawConeLatticeInteriorPoint Z gives the same for the rows of Z, in one call.
-- The answers are checked independently here (matrix products in M2), and
-- against the older one-shot rawConeInteriorPoint.

debug Core

-- checks a result (status, t, w, x, y) for the rows of the matrix A
checkResult = (A, r) -> (
    (st, t, w, x, y) := r;
    assert(member(st, {0, 1}));
    if st == 0 then (
        assert(#w == numColumns A);
        if numRows A > 0 then (
            assert all(flatten entries(A * transpose matrix{w}), a -> a > 0);
            assert(gcd w == 1 or gcd w == -1))
        else assert(w == toList(numColumns A : 0)))
    else (
        assert(#y == numRows A);
        assert all(y, a -> a >= 0);
        assert(max y > 0);
        s := flatten entries(matrix{y} * (A ** RR));
        assert all(s, a -> abs a < 1e-7 * max y * (1 + max apply(flatten entries A, abs)) * numRows A)))

result = C -> (rawStartComputation C; rawConeLPResult C)

------------------------------------------------------------
-- small examples
------------------------------------------------------------
C = rawConeLP 2
assert(toString C == "ConeLPComputation(2 variables, 0 rows)")
assert(rawConeLPAddRows(C, raw matrix{{1,0},{0,1},{1,1}}) == {0,1,2})
assert(rawStatus1 C == 4)  -- not started
r = result C
assert(rawStatus1 C == 6)  -- done
assert(r#0 == 0 and r#2 == {1,1})
assert(abs(r#1 - 1) < 1e-9)
-- the rows changed: the old result cannot be read
rawConeLPDeleteRows(C, {1})
assert(rawStatus1 C == 4)
assert(try (rawConeLPResult C; false) else true)
-- x_1 > 0 and -x_1 > 0: empty, with y = (1/2, 0, 1/2) on rows (1,0), (1,1), (-1,0)
assert(rawConeLPAddRows(C, raw matrix{{-1,0}}) == {3})
r = result C
assert(r#0 == 1)
assert(rawConeLPRowIds C == {0,2,3})
A = map(ZZ, rawConeLPRows C)
assert(A == matrix{{1,0},{1,1},{-1,0}})
checkResult(A, r)
assert(abs(r#4#0 - r#4#2) < 1e-9 and abs(r#4#1) < 1e-9)
-- deleting the row -x_1 makes it feasible again
rawConeLPDeleteRows(C, {3})
r = result C
assert(r#0 == 0)
checkResult(map(ZZ, rawConeLPRows C), r)
assert(rawConeLPIsInterior(C, raw matrix{{1,0}}) == true)
assert(rawConeLPIsInterior(C, raw matrix{{0,1}}) == false)  -- the row (1,0) gives 0
-- solves, cold restarts, failures
assert(rawConeLPStats C == {3,0,0})

------------------------------------------------------------
-- one shot, and edge cases
------------------------------------------------------------
r = rawConeLatticeInteriorPoint raw matrix{{1,2,3},{3,-1,0}}
assert(r#0 == 0)
checkResult(matrix{{1,2,3},{3,-1,0}}, r)
-- no rows: interior, w = 0, and the LP is not solved
r = rawConeLatticeInteriorPoint raw map(ZZ^0, ZZ^3, 0)
assert(r == (0, 0., {0,0,0}, {}, {}))
-- n = 0
assert(rawConeLatticeInteriorPoint raw map(ZZ^0, ZZ^0, 0) == (0, 0., {}, {}, {}))
assert(rawConeLatticeInteriorPoint raw map(ZZ^2, ZZ^0, 0) == (1, 0., {}, {}, {1., 0.}))
-- a zero row
r = rawConeLatticeInteriorPoint raw matrix{{1,1},{0,0}}
assert(r#0 == 1)
checkResult(matrix{{1,1},{0,0}}, r)
-- large entries
a = 2^40
r = rawConeLatticeInteriorPoint raw matrix{{a,-1},{-1,a}}
assert(r#0 == 0)
checkResult(matrix{{a,-1},{-1,a}}, r)
-- an exact test that needs more than 128 bits
M = 2^63 - 1
C = rawConeLP 3
rawConeLPAddRows(C, raw matrix{{M, M, -M}})
assert(rawConeLPIsInterior(C, raw matrix{{M, M, M-1}}))
rawConeLPAddRows(C, raw matrix{{-M, -M, M}})
assert(not rawConeLPIsInterior(C, raw matrix{{M, M, M-1}}))

------------------------------------------------------------
-- errors
------------------------------------------------------------
assert(try (rawConeLP(-1); false) else true)
C = rawConeLP 2
assert(try (rawConeLPAddRows(C, raw matrix{{1,2,3}}); false) else true)       -- wrong number of columns
assert(try (rawConeLPAddRows(C, raw matrix{{2^63, 0}}); false) else true)     -- entry too large
assert(try (rawConeLPAddRows(C, raw matrix{{1/2, 0}}); false) else true)      -- not over ZZ
ids = rawConeLPAddRows(C, raw matrix{{1,0},{0,1}})
assert(try (rawConeLPDeleteRows(C, {ids#0, 17}); false) else true)          -- not an id
assert(try (rawConeLPDeleteRows(C, {ids#1, ids#1}); false) else true)       -- twice
assert(rawConeLPRowIds C == ids)                                            -- nothing deleted
assert(try (rawConeLPIsInterior(C, raw matrix{{1}}); false) else true)
assert(try (rawConeLPResult rawConeLP 1; false) else true)                    -- not started
-- another kind of computation
R = QQ[x,y]
G = (gb ideal(x,y)).RawComputation
assert(try (rawConeLPResult G; false) else true)
assert(try (rawConeLPAddRows(G, raw matrix{{1}}); false) else true)
assert(try (rawConeLPStats G; false) else true)

------------------------------------------------------------
-- random systems: agreement with rawConeInteriorPoint (which tests A x < 0)
------------------------------------------------------------
setRandomSeed 1
-- a random row in [-c,c]^n; with probability p, negated if z . h < 0
randomRow = (n, c, h, p) -> (
    z := apply(n, j -> random(-c, c));
    if sum(n, j -> z#j * h#j) < 0 and random 1.0 < p then - z else z)
counts = new MutableList from {0,0,0}
for trial from 1 to 150 do (
    n := random(1, 6);
    m := random(1, 3*n + 2);
    h := apply(n, j -> random(-3, 3));
    A := matrix apply(m, i -> randomRow(n, 3, h, 0.7));
    r := rawConeLatticeInteriorPoint raw A;
    counts#(r#0) = counts#(r#0) + 1;
    checkResult(A, r);
    old := flatten entries map(RR_53, rawConeInteriorPoint raw(-A));
    assert((r#0 == 0) == (old#0 == 1));
    assert(abs(r#1 - old#1) < 1e-7))
assert(counts#0 > 20 and counts#1 > 20 and counts#2 == 0)

------------------------------------------------------------
-- random add/delete sequences: the warm-started answers agree with fresh ones
------------------------------------------------------------
for s from 1 to 10 do (
    n := random(2, 7);
    h := apply(n, j -> random(-4, 4));
    C := rawConeLP n;
    rows := new MutableHashTable;  -- id => row
    for iter from 1 to 30 do (
        if #rows < n or random 3 > 0 then (
            k := random(1, 4);
            Z := apply(k, i -> randomRow(n, 4, h, 0.9));
            ids := rawConeLPAddRows(C, raw matrix Z);
            scan(k, i -> rows#(ids#i) = Z#i))
        else (
            del := take(shuffle keys rows, random(1, min(3, #rows)));
            rawConeLPDeleteRows(C, del);
            scan(del, i -> remove(rows, i)));
        assert(sort rawConeLPRowIds C == sort keys rows);
        A := matrix apply(rawConeLPRowIds C, i -> rows#i);
        assert(map(ZZ, rawConeLPRows C) == A);
        r := result C;
        checkResult(A, r);
        fresh := rawConeLatticeInteriorPoint raw A;
        assert(r#0 == fresh#0);
        assert(abs(r#1 - fresh#1) < 1e-7 * (1 + fresh#1)));
    st := rawConeLPStats C;
    assert(st#0 == 30 and st#2 == 0))
