-- Benchmark (2026-12-06): starTriangulations and simplicialFans on the first 10
-- Kreuzer-Skarke polytopes at h11 = 6, using their VERTICES (6-10 rays) as the
-- configuration (the StringTorics comparisons use all rays: see
-- ~/src/stringtorics/benchmarks/cytools-compare/README.md, which also has the
-- CYTools / regfans times).  Data: m2-frsts-h6.txt from that directory.
--   M2 --no-readline --silent -e 'load "benchmark-h6.m2"; exit 0' < /dev/null
-- Results (f8eb85c10f, plus the uncommitted Topcom parse speedup):
--   #2 (10 rays): starTriangulations 206 in 0.85 s (CYTools 0.92 s);
--   simplicialFans fine 2176 in 2.37 s (before: 5.55 s; regfans ~0.35 s),
--   all 5987 in 5.77 s (before: 12.1 s).
needsPackage "Triangulations"
L = lines get "/Users/mike/src/stringtorics/benchmarks/cytools-compare/m2-frsts-h6.txt";
for l in L do (
    e := value l;
    A := transpose matrix e#1;
    (t0, S0) := toSequence elapsedTiming starTriangulations A;
    (t1, S1) := toSequence elapsedTiming simplicialFans A;
    (t2, S2) := toSequence elapsedTiming simplicialFans(A, Fine => false);
    << e#0 << ": " << numcols A << " rays; star " << #S0 << " in " << t0 << " s; fans fine " << #S1
       << " in " << t1 << " s; all " << #S2 << " in " << t2 << " s" << endl;
    )
