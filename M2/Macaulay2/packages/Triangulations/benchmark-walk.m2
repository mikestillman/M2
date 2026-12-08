-- Benchmark for the flip walk (triangulations / simplicialFans with Limit).
-- Not a test.  Run from the M2 directory of the source tree:
--   M2 --no-readline --silent --stop Macaulay2/packages/Triangulations/benchmark-walk.m2 < /dev/null
-- It prints the time per triangulation found, for a complete fan and a point
-- set, with and without the regularity test, and the time of topcom's
-- enumeration for comparison.

needsPackage("Triangulations", FileName => "Macaulay2/packages/Triangulations.m2")

-- the 10 rays of the h11 = 6 polytope (2968 fine fans, 1385 regular)
A6 = transpose matrix {{-1,-1,-1,-1},{-1,-1,-1,0},{-1,0,-1,0},{-1,0,0,1},{0,-1,-1,-1},
    {0,-1,0,-1},{0,1,-1,0},{0,1,2,2},{1,0,-1,-1},{1,0,2,0}}
-- the 6 x 6 grid of points
G = transpose matrix flatten for i from 0 to 5 list for j from 0 to 5 list {i,j}

-- bench(label, f): time f(), which returns a list of triangulations
bench = (label, f) -> (
    (t, Ts) := toSequence elapsedTiming f();
    << label << ": " << #Ts << " in " << t << " s, "
       << 1000.0 * t / #Ts << " ms each" << endl)

bench("fan walk, all       ", () -> simplicialFans(A6, RegularOnly => false, Limit => 300))
bench("fan walk, regular   ", () -> simplicialFans(A6, Limit => 300))
bench("grid walk, all fine ", () -> triangulations(G, Fine => true, Limit => 100))
bench("grid walk, regular  ", () -> triangulations(G, Fine => true, RegularOnly => true, Limit => 100))
bench("topcom, fans        ", () -> simplicialFans(A6, RegularOnly => false))
exit 0
