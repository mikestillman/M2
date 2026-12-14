-- Tests for rawRegularTriangulation (e/interface/polyhedra.h; the code is in
-- e/polyhedra/regular-triangulation*.cpp): the regular triangulation of a
-- point or vector configuration (the columns of V) given by height levels
-- (the rows of H), compared lexicographically, with remaining ties broken
-- by the column index (a smaller index is lifted higher).  The optional
-- third argument chooses the algorithm: 0 incremental (the default), 1 subset.

debug Core

-- the cells, as a list of sorted lists of 0-based column indices; also
-- checks that both algorithms agree
cells = (V, H) -> (
    T := entries transpose map(ZZ, rawRegularTriangulation(raw V, raw H));
    assert(T == entries transpose map(ZZ, rawRegularTriangulation(raw V, raw H, 0)));
    assert(T == entries transpose map(ZZ, rawRegularTriangulation(raw V, raw H, 1)));
    T)
noHeights = V -> map(ZZ^0, ZZ^(numColumns V), 0)
-- sum of |det| over the cells: the normalized volume, for a point configuration
vol = (V, cs) -> sum(cs, c -> abs det V_c)

------------------------------------------------------------
-- the unit square, homogenized
------------------------------------------------------------
V = matrix {{1,1,1,1}, {0,1,0,1}, {0,0,1,1}}
-- no heights: the index tie-break (point 0 is lifted highest)
assert(cells(V, noHeights V) == {{0,1,2}, {1,2,3}})
-- heights raising point 1
assert(cells(V, matrix {{0,1,0,0}}) == {{0,1,3}, {0,2,3}})
-- a second level breaks the tie of the first
assert(cells(V, matrix {{0,0,0,0}, {0,1,0,0}}) == {{0,1,3}, {0,2,3}})
-- ... and is not used if the first level decides
assert(cells(V, matrix {{0,1,0,0}, {0,0,0,7}}) == {{0,1,3}, {0,2,3}})
-- affine heights do not change a point configuration
assert(cells(V, matrix {{2,5,1,4}}) == cells(V, noHeights V))

------------------------------------------------------------
-- not fine: the square with its center (coordinates doubled)
------------------------------------------------------------
V = matrix {{1,1,1,1,1}, {0,2,0,2,1}, {0,0,2,2,1}}
assert(cells(V, matrix {{0,0,0,0,5}}) == {{0,1,2}, {1,2,3}})  -- center unused
assert(cells(V, matrix {{0,0,0,0,-5}}) == {{0,1,4}, {0,2,4}, {1,3,4}, {2,3,4}})

------------------------------------------------------------
-- the unit cube: always volume 6
------------------------------------------------------------
C = transpose matrix flatten flatten apply(2, x -> apply(2, y -> apply(2, z -> {1,x,y,z})))
cubeHeights = {noHeights C, matrix {{0,0,0,0,0,0,1,1}}, matrix {{0,3,1,7,2,9,4,1}},
    matrix {{0,0,0,0,0,0,1,1}, {0,0,0,1,0,0,0,0}}}
for H in cubeHeights do assert(vol(C, cells(C, H)) == 6)

------------------------------------------------------------
-- a vector configuration: the rays of a reflexive polygon
------------------------------------------------------------
W = matrix {{1,1,0,-1}, {0,1,1,-1}}
-- constant heights: the cones over the edges (a complete fan)
assert(cells(W, matrix {{1,1,1,1}}) == {{0,1}, {0,3}, {1,2}, {2,3}})
-- invalid heights: no cells
assert(cells(W, matrix {{-1,-1,-1,-1}}) == {})

------------------------------------------------------------
-- a fine regular star triangulation of Q = [-1,1]^3 in one call (heights
-- (1; h) on the rays) equals the one computed facet by facet (heights h)
------------------------------------------------------------
R = transpose matrix select(toList((-1,-1,-1)..(1,1,1)) / toList,
    p -> #select(p, x -> x != 0) >= 2)
m = numColumns R
assert(m == 20)
h = apply(m, j -> (7 * j) % 4)
oneCall = cells(R, matrix {toList(m:1), h})
perFacet = flatten flatten for i to 2 list for e in {-1,1} list (
    idx := select(m, j -> R_(i,j) == e);
    apply(cells(R_idx, matrix {h_idx}), c -> idx_c))
assert(#oneCall == #perFacet and set oneCall === set perFacet)

------------------------------------------------------------
-- large entries (above 2^31, so a 32-bit build also exercises its
-- conversions; beyond the __int128 bound, so FLINT fmpz is used): scaling V
-- and H by t > 0 does not change the cells
------------------------------------------------------------
t = 2^40
for H in cubeHeights do assert(cells(t * C, t * H) == cells(C, H))
-- a height of 2^63 - 1 is allowed, 2^63 is not
V = matrix {{1,1,1,1}, {0,1,0,1}, {0,0,1,1}}
assert(cells(V, matrix {{0,0,0,2^63-1}}) == {{0,1,2}, {1,2,3}})
assert(try (cells(V, matrix {{0,0,0,2^63}}); false) else true)

------------------------------------------------------------
-- errors
------------------------------------------------------------
-- H with the wrong number of columns
assert(try (cells(V, matrix {{0,1,0}}); false) else true)
-- a repeated column
assert(try (cells(matrix {{1,1,1}, {0,1,0}, {0,0,0}}, map(ZZ^0, ZZ^3, 0)); false) else true)
-- rank < number of rows
assert(try (cells(matrix {{1,1,1}, {0,1,2}, {0,0,0}}, map(ZZ^0, ZZ^3, 0)); false) else true)
-- not over ZZ
assert(try (cells(V ** QQ, noHeights V); false) else true)
-- wrong arguments
assert(try (rawRegularTriangulation(raw V); false) else true)
assert(try (rawRegularTriangulation(raw V, 3); false) else true)
assert(try (rawRegularTriangulation(raw V, raw noHeights V, 2); false) else true)
assert(try (rawRegularTriangulation(raw V, raw noHeights V, "subset"); false) else true)
assert(try (rawRegularTriangulation(raw V, raw noHeights V, 0, 1); false) else true)
