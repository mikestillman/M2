# Engine projects

A list of cleanup and improvement projects for the Macaulay2 C++ engine
(`M2/Macaulay2/e`), written for people who are learning the engine and want
to help. Started 2026-12-29.

How we work: small increments. Each change should be reviewable on its own,
should build without new warnings, and should pass the engine unit tests and
the relevant M2 tests. Please send the change for review before committing.

Sizes are rough: **S** = an afternoon, **M** = a few days, **L** = weeks,
needs design discussion first.

## Background: `ring_elem`

Most of the engine passes ring elements around as `ring_elem`
(`rings/ringelem.hpp`). It is a one-word union: a small integer, a double, or
a pointer to an `mpz`, `mpfr`, polynomial (`Nterm*`), fraction, etc. Which
member is valid depends on which `Ring` the element belongs to. All
arithmetic goes through virtual functions on `Ring` (`rings/ring.hpp`, about
137 virtuals), for example `R->add(f, g)`.

Everything a `ring_elem` points to is allocated in garbage-collected (GC)
memory. Because of that, `Ring::remove` is a no-op in every ring, and the
code never frees ring elements.

The newer coefficient rings ("arings", `basic-rings/aring-*.hpp`) have their
own element types (`fmpz`, `mpz_struct`, `long`, ...). They are wrapped as a
`Ring` by `ConcreteRing<ARing>` (`basic-rings/aring-glue.hpp`), which converts
to and from `ring_elem` on every call. Code templated directly on an aring
(e.g. `DMat<ARing>`, `SMat<ARing>`) uses no `ring_elem` and no virtual calls.

### Measurements (2026-12-29)

Product of two random degree-8 polynomials (about 1287 terms each) in
`K[a..f]`, through `PolyRing`. Release build, Apple clang, arm64:

| K | s per product | ns per term pair |
|---|---|---|
| ZZ/32003, ZZ/2147483629, GF(256), RR_53 | 0.28–0.30 | 170–180 |
| ZZ | 0.61 | 444 |
| RR_200 | 1.34 | 807 |
| QQ | 1.49 | 899 |

Profile (macOS `sample`, share of busy samples; GC includes the parallel
marker threads):

| K | GC | malloc/free | GMP | PolyRing/Monoid | `ConcreteRing` virtual glue |
|---|---|---|---|---|---|
| ZZ/32003 | 69% | – | – | 18% | 0.7% |
| ZZ | 56% | 18% | 7% | 7% | 1.1% |
| QQ | 36% | 31% | 18% | 4% | 0.2% |

Conclusion: in polynomial arithmetic, memory allocation dominates and the
virtual calls are about 1%. See projects 4 and 9.

To reproduce:

```m2
polymulBench = (d, n) -> (
  setRandomSeed 1;
  for K in {ZZ/32003, ZZ/2147483629, GF(2,8), QQ, ZZ, RR_53, RR_200} do (
    R := K[a..f];
    f := random(d,R); g := random(d,R);
    h := f*g;
    t := (timing (for i to n-1 do h = f*g))#0 / n;
    << pad(toString K, 14) << " #fg=" << #terms h << "  " << t << " s/mult  "
       << 1e9*t/(#terms f * #terms g) << " ns/term-pair" << endl << flush;
  ))
polymulBench(8, 3)
```

Run it with `M2 --no-readline --silent --stop -e '...; exit 0' < /dev/null`.
`--stop` makes M2 exit on an error instead of waiting at the debugger
prompt. To profile on macOS, run `f*g` in a loop and `sample <pid> 5`.

---

## 1. No implicit conversions to or from `ring_elem` (S–M, good first project)

Goal: every conversion between `ring_elem` and a raw type is visible in the
source. This is a prerequisite for projects 3 and 9.

Three implicit conversions remain in `rings/ringelem.hpp`. Here is what breaks
when each is removed, counted with `-fsyntax-only` over all engine files
(unique error sites):

| Change | Sites | Files | Where |
|---|---|---|---|
| make `ring_elem(int)` explicit | 6 | 3 | `rings/GF.cpp`, `schur-rings/schur2.cpp`, `interface/mutable-matrix.cpp` |
| make `ring_elem(Nterm*)` explicit | 123 | 24 | 62 in `rings/poly.cpp`, 11 in `rings/qring.cpp` |
| remove `operator tpoly()` (to `Nterm*`) | 169 | 31 | 96 in `rings/poly.cpp` |

The fixes are mechanical: `Nterm *t = f;` becomes `Nterm *t = f.get_poly();`,
`return head.next;` becomes `return ring_elem(head.next);`, and range-for over
a `ring_elem` needs `get_poly()`.

Steps, one review each:
1. `explicit ring_elem(int)` (6 sites).
2. `explicit ring_elem(Nterm*)`, one directory at a time if that helps review.
3. Remove `operator tpoly()`.

Tip: you can measure the size of a header change without editing the tree
by giving clang a modified copy of the header with `-ivfsoverlay` (a small
YAML file mapping the real path to the copy) and running `-fsyntax-only`
over the entries of `compile_commands.json`. Drop `-Wfatal-errors` from the
flags, or each file stops at its first error.

## 2. Tower polynomials get their own slot in `ring_elem` (S)

`basic-rings/aring-tower.hpp` and `rings/tower.cpp` store an
`ARingTowerPolynomial` in `ring_elem::poly_val` with a `reinterpret_cast`,
through the `TOWER_VAL` / `TOWER_RINGELEM` macros (25 uses). Add a typed union
member, constructor and accessor, as `local_elem` and `schur_poly` already
have, and remove the macros.

## 3. Make `ring_elem` opaque outside the ring classes (M)

Goal: only `Ring` subclasses look inside a `ring_elem`; algorithm code uses
`Ring` operations. About 100 `get_*()` calls outside the ring implementations
read the union directly, mostly `get_mpz()`:

- `computations/LLL.cpp` (20), `groebner-computations/gbring.cpp` (15),
  `groebner-computations/gb-default.cpp` (12),
  `groebner-computations/reducedgb-ZZ.cpp` (8), `interface/cone.cpp` (7),
  `cra.cpp` (7), `hermite.cpp` (6);
- interface code: `interface/ringelement.cpp`, `interface/polyroots.cpp`,
  `interface/factory.cpp`, `fplll-interface.cpp`,
  `computations/ntl-interface.cpp`.

Interface code converting at the boundary is fine. Projects 5–7 remove most
of the rest.

## 4. Faster polynomial multiplication in `PolyRing` (M)

`PolyRing::mult` (`rings/poly.cpp`) forms `g * a` for each term `a` of `f`
and adds it into a `polyheap`. A product of two polynomials with m and n terms
allocates m·n GC'd `Nterm`s, almost all of which become garbage right away.
This is most of the 69% GC time for ZZ/32003 above.

Try a heap-based product (Johnson / Monagan–Pearce): keep a heap of
(i, j) index pairs ordered by the monomial of f_i·g_j, and allocate only the
terms of the result. This is independent of the GC question. Measure with the
benchmark above and compare results with the current `mult`.

`PolyRing::n_flat_terms` also shows up in the profile. The `polyheap` code
calls it through `n_terms` (`rings/geopoly.hpp:55`, `:64`, `:75`) to choose a
bucket, and it walks the whole list to count terms.

**Experiment done (2026-12-30, uncommitted in bench-ringelem):** the same
geobucket algorithm, but intermediate terms come from a local arena and the
result is copied into GC memory at the end. The arena:
- serves the first 4 KB of terms from a buffer on the stack;
- then takes 64 KB `GC_MALLOC_UNCOLLECTABLE` chunks, scanned by the
  collector but never collected, and freed by its destructor;
- reuses terms discarded while merging (free list).

The arena path applies only to plain `PolyRing`. `M2_MULT_ARENA=0`
selects the old code.

| K | before (ns/pair) | arena (ns/pair) |
|---|---|---|
| ZZ/32003, ZZ/2147483629, GF(256) | 172–181 | 65–69 |
| ZZ | 443 | 143–149 |
| QQ | 923 | 383–386 |
| RR_53 | 169 | 67 |
| RR_200 | 831 | 294–301 |

These are CPU times (M2 `timing`, which includes the GC marker threads):
2.4–3.1× less CPU, with no collections during a ZZ/32003 product (2.6 per
product before). **Wall-clock time improves less** (2026-12-31, experiment
E001 in the m2-experiments repo, `~/src/m2-experiments`): 1.2–1.3× for ZZ/p, GF(256) and RR_53,
because 16 marker threads did the old GC work in parallel, and 2.1–2.3× for
QQ, ZZ and RR_200. Small products (1–20 terms) are as fast or faster.

Checks:
- identical output over 23 rings (`scratch-2026-12-29/arena/prods.m2`);
- 36 evaluation checks of products with about 200-bit coefficients while
  collections run (`stress.m2`);
- `tests/normal` and `tests/engine` (420 files, `runtest.sh`): the same
  407 pass and 13 fail with and without the arena, and the outputs differ
  only in timings and addresses.

Two lessons:
- **The free list is essential.** Without it, the arena held all m·n
  terms (about 100 MB) and was *slower* than GC, because uncollectable
  chunks count toward the collection trigger and are scanned at every
  collection.
- **Running ctest on macOS:** ctest runs each test from `tests/normal`,
  where `parsing.m2` shadows the `Parsing` package on the case-insensitive
  filesystem, so 423 of 462 tests fail at startup.

To do: share the merge with `internal_add_to` instead of duplicating it;
apply the same idea to `power`, the `geobucket` used elsewhere, and GB
reduction.

## 5. LLL on flint integers (M)

`computations/LLL.cpp` does all its work through `MutableMatrix::get_entry`
/ `set_entry` over `globalZZ`, so every entry access converts to a GC'd
`mpz` `ring_elem`. Options: rewrite it on `DMat<M2::ARingZZ>` (flint `fmpz`),
or call flint's `fmpz_lll`. fplll and NTL interfaces already exist
(`fplll-interface.cpp`, `computations/ntl-interface.cpp`) and are useful for
checking results.

What exists today (package `LLLBases`): `LLL` dispatches through `rawLLL`
by `Strategy`: `NTL` (the default, with Givens and BKZ variants), `fpLLL`,
`CohenEngine` (the engine's `LLL.cpp`), and `CohenTopLevel` (written in the
Macaulay2 language). `kernelLLL`, `hermite` (Havas–Majewski–Matthews) and
`gcdLLL` exist only in the Macaulay2 language. They are slow, but Mike
wants to keep them as a version to experiment with. Faster careful coding
is possible but may not be worth it.

Steps:
1. **Add flint's LLL** (`fmpz_lll`, with its options) as a new `Strategy`
   in `rawLLL` and `LLLBases`. flint also has Hermite and Smith normal forms
   (`fmpz_mat_hnf`, `fmpz_mat_snf`) and integer kernels/nullspaces
   (`fmpz_mat_nullspace`), which could back fast versions of `hermite`,
   `kernelLLL`-style kernels, and Smith normal form.
2. **Test all backends against each other**: flint, NTL, fplll, the engine
   (`CohenEngine`) and the Macaulay2-language versions. The reduced bases
   need not be equal, so compare invariants: same lattice (mutual
   containment, as in the checks below), the LLL conditions (size reduction
   and the Lovász condition with the given threshold), determinant, and for
   HNF and SNF the canonical forms. Include random matrices, kernels of
   random matrices, knapsack-type and badly conditioned examples.
3. **Benchmark** them, and decide what the default should be and whether
   `CohenEngine` (`LLL.cpp`) is still needed.

Data point: the randomized lattice checks in project 17 use `kernelLLL` and
`hermite` from `LLLBases`. On the larger matrices there (3 variables,
degrees up to 6) some trials took more than 10 s and timed out.

## 6. Hermite normal form on flint integers (M)

`hermite.cpp` is a Gröbner-style computation on `vec` lists (`vecterm` with
`mpz` `ring_elem` coefficients) and needs sparse vectors. Use sparse vectors
of `fmpz` (see project 8). Only the input and output need to be `Matrix`.

## 7. `cra.cpp` on flint integers (S–M)

Chinese remaindering already does its arithmetic on raw `mpz_t`, reading
`f->coeff.get_mpz()` term by term. flint's `fmpz` and `fmpz_CRT` fit
naturally. Results are front-end polynomials and matrices, so `ring_elem`
stays at the output.

## 8. Compact sparse matrices (L)

`SMat<ARing>` (`basic-mutable-matrices/smat.hpp`) stores each column as a
linked list of nodes, one GC allocation per nonzero: about 24 bytes of
payload per ZZ/p entry plus GC overhead, and pointer-chasing. Mutable sparse
matrices over ZZ are `MutableMat<SMat<ARingZZGMP>>`
(`basic-mutable-matrices/mat.cpp`).

Mike and Frank Moore's branch `mike/sparse-matrices-rebased` (33 commits,
rebased 2026-01-03) starts on a replacement:

- `SparseMatrixZZp`: compressed sparse row (values, column indices, row
  offsets), immutable, built from sorted triples or an SMS file. ZZ/p only
  (`ARingZZpFlint`).
- Transpose, permutations, random matrices, conversion to a dense FFPACK
  matrix, SMS export.
- `PivotHelper` / `PivotGraph` for finding structural pivots (sparse PLUQ,
  rank), and a hook to export the F4 rank matrices from
  `res-f4-m2-interface`.
- Unit tests: `unit-tests/TestSparseMatrixZZp.cpp`.
- Not finished: `SparseVector`, `DenseVector`, `MatrixOps` (triangular
  solve, scatter, Schur complement, rank) are mostly declarations;
  `BasicMatrix` is empty.
- It predates the engine directory reorganization (includes such as
  `aring-zzp-flint.hpp`, `dmat.hpp`, `schreyer-resolution/`), so bringing it
  to current `development` needs path and build-file fixes.

Probably two kinds of matrix are needed:
- a compact immutable CSR/CSC matrix for linear algebra (F4 and resolution
  rank matrices, solving, sparse LU);
- a mutable sparse matrix stored as a vector of columns, each a pair of
  `std::vector`s (indices, values), behind the `MutableMatrix` interface.

Both should be templated on the aring element type, which gives compact
sparse ZZ matrices via `fmpz` (one word, small integers inline). Both are
non-GC containers that own their elements, as `DMat` does via
`ElementArray`.

First steps: bring the branch up to date with `development`, build it, and
run its unit tests.

## 9. Take ring elements out of garbage collection (L, long term)

Every bignum coefficient operation through `ring_elem` does a GMP malloc and
free, copies the limbs into GC memory (`mpz_reallocate_limbs`,
`interface/gmp-util.h`) and allocates a GC header. That accounts for the
18–31% malloc/free on ZZ and QQ, beyond the GC time itself.

What it takes:
- **Ownership.** Decide who owns each element, and make `remove` do real
  work. Coefficients are sometimes shared rather than copied (e.g.
  `rings/ring-vecs.cpp:61`, "copy is not done"), so the existing `remove`
  calls are only a rough guide to where frees go.
- **Storage.** About 67 class members and containers hold `ring_elem`s, plus
  every `Nterm` (`PolyRing::new_term`, `GETMEM`) and `vecterm`
  (`our_new_delete`) list.
- **The front-end boundary.** Either copy into GC memory when a `Matrix` or
  `RingElement` goes to the interpreter, or register finalizers.
  `finalize.cpp` already does this for mutable matrices, GBs and
  resolutions.

**What finalization costs (2026-12-30).** These numbers come from a
standalone benchmark, `scratch-2026-12-29/gcfinal/gcfinal.cpp`, against the
libgc M2 links (Homebrew bdw-gc 8.2.12, M2's 150 MB starting heap). It uses
32-byte objects, the size of a `RingElement`, dropped immediately as
temporaries are.

- **Base cost:** registering a finalizer costs about 50–70 ns per object;
  allocation without one is 5–15 ns. A finalizer record uses about 100
  bytes until it runs. Anything the object points to survives one extra
  collection.
- **Pathology:** the finalizer hash table doubles when its entries exceed
  its buckets. But once it has 4096 buckets (`GC_ON_GROW_LOG_SIZE_MIN` =
  `CPP_LOG_HBLKSIZE` = 12), libgc first runs a full collection (skipped
  only in incremental mode, which M2 doesn't use). It then doesn't double
  if fewer than 75% of the entries survive. This is `GC_grow_table` in
  bdwgc 8.2.12's `finalize.c`. When finalizable objects die quickly, every
  such collection frees them, so the table stays at 4096 and there is **a
  full collection every ~4096 registrations** (1,220 for 5M), each marking
  the whole live heap. Measured per object:

  | live heap | 0 MB | 100 MB | 400 MB |
  |---|---|---|---|
  | no finalizer | 12 ns | 14 ns | 8 ns |
  | finalizer | 46 ns | **4,000 ns** | **16,700 ns** |

  `GC_set_allocd_bytes_per_finalizer` has no effect on it.
- **Workaround:** register finalizers on 10⁶ dummy objects at startup and
  let them die. The table keeps its size, and the cost becomes 82 ns at
  100 MB live and 178 ns at 400 MB.
- **Malloc'd payload:** with a payload of 10 `malloc`ed nodes freed by the
  finalizer, libgc doesn't see the malloc'd bytes, so without the
  finalizers no collection would be triggered. It costs about the same as a
  GC payload (315 against 383 ns/object at 100 MB live) and uses less peak
  memory.
- **In M2 today:** at the M2 level, a front-end `R` addition costs about
  740 ns, `mutableMatrix(R,2,2)` 14–40 µs, and a 10×10 matrix product
  140 µs. So finalizing `Matrix` objects would cost little. Finalizing every
  `RingElement` costs about 10% with a pre-grown table, and many times the
  work without one.

Projects 1, 3, 4 and 5–8 each shrink this.

## 10. Cost of virtual calls (S, low priority)

In polynomial arithmetic the `Ring` virtual calls cost about 1% (see the
measurements). A tight loop (vector axpy, dense LU over ZZ/p) might still
show a difference between `Ring*` on `ring_elem` and a direct aring call.
A small C++ benchmark in `unit-tests/` would settle it.

---

# Modernization

These are mostly mechanical, and good ways to get to know the code base.
Counts are from one clang `-fsyntax-only` pass over all engine files with the
extra warnings turned on (unique source locations, 2026-12-29). They exclude
the vendored libraries `mathic/`, `mathicgb/` and `memtailor/`, which are
separate projects.

## 11. Use `override` consistently (M, many small pieces)

Today: about 1232 `virtual` and only 105 `override` in engine code.
`-Wsuggest-override` reports 741 sites in 54 files. The largest are
`rings/poly.hpp` (80), `rings/polyquotient.hpp` (74),
`mutable-matrices/mutablemat-defs.hpp` (61), `basic-rings/aring-glue.hpp`
(50), `resolutions/res-a2.hpp` (39), and `rings/ZZ.hpp`, `rings/ZZp.hpp`,
`rings/GF.hpp` (30+ each).

Partial use is worse than none. As soon as one method in a class is marked
`override`, clang warns about every unmarked one
(`-Winconsistent-missing-override`): 209 warnings today, from 6 headers
(`rings/frac.hpp`, `rings/localring.hpp`, `M2FreeAlgebra.hpp`,
`M2FreeAlgebraQuotient.hpp`, `rings/polyring.hpp`, `rings/tower.hpp`).
Branch `fix-missing-override` (1 commit) silences those for now by removing 6
`override` keywords (on `makeTerm(..., const_varpower monom) const`).

Steps:
- Decide the style first. The usual rule (C++ Core Guidelines C.128) is:
  `virtual` only on the first declaration, `override` (without `virtual`) in
  derived classes, `final` where appropriate.
- Do one class tree, or one header, per change, and finish each class
  completely. Start with the 6 headers above, then `Ring` and its
  subclasses, `MutableMatrix`/`MutableMat`, and `Computation`.
- Once a tree is done, `-Wsuggest-override` stays quiet for it. Eventually
  turn the warning on in the build.
- Adding `override` sometimes finds real bugs: a "derived" method whose
  signature has drifted, so it no longer overrides anything.

## 12. Use `nullptr` for null pointers, and `0` only for numbers (S–M)

- `-Wzero-as-null-pointer-constant` reports 271 sites where a literal `0` is
  used as a pointer, in 56 files. The largest are
  `basic-mutable-matrices/smat.hpp` (57),
  `mutable-matrices/mutablemat-imp.hpp` (26), `interface/ringelement.cpp`
  (22) and `rings/poly.cpp` (20).
- `NULL` appears 324 times in 85 files. Replace it with `nullptr` in C++
  files (285 uses). Keep it in the C files and the `extern "C"` headers that
  C code also includes (39 uses).
- The reverse is related: places where `0` is used as a `ring_elem` or as a
  "zero" of some other type, e.g. `result->coeff = 0;` in
  `PolyRing::new_term` (`rings/poly.cpp:150`). Its comment explains that this
  only sets the int part of the union. Project 1 finds these.

The fixes are mechanical, one directory per change. Turn the warning on once
the engine is clean.

## 13. Use `enum class` (M)

There are about 31 plain `enum` definitions and 12 `enum class`. Kinds:

- **Interface enums** in `extern "C"` headers: `ComputationStatusCode`,
  `StrategyValue`, `Algorithm`, `gbTraceValue`
  (`interface/computation.h`), `MonomialOrdering_type`
  (`interface/monomial-ordering.h`). The interpreter doesn't use these names,
  but their numeric values cross the boundary (e.g. `rawStatus1` returns a
  `ComputationStatusCode`). These can become `enum class` with an explicit
  underlying type and fixed values, converted to `int` at the interface
  functions. Do these last, and check the Macaulay2-language side
  (`m2/*.m2`) for the numeric values.
- **Engine-internal named enums**: e.g. `RingID` (`basic-rings/aring.hpp`),
  `CoefficientType` (`rings/ring.hpp`), `gbelem_type` and `pair_type`
  (`f4/f4-types.hpp`), `divisor_type` (`groebner-computations/reducedgb-ZZ.hpp`),
  `SPAIR` and `gbA_state` (`groebner-computations/gb-default.hpp`),
  `GATE_TYPE` and `SolutionStatus` (`SLP/`), `overflow_type`
  (`monoid.hpp`), `PreRowType` (`NCAlgebras/NCF4.hpp`). Convert each to
  `enum class` and qualify the uses (`RingID::ring_ZZ`). The compiler finds
  every site, including places where the value is used as an integer. Those
  need a deliberate decision.
- **Anonymous enums used as integer constants** (e.g. `resolutions/res-a0.hpp`,
  `resolutions/res-a0-pair.hpp`, `resolutions/res-a1-poly.hpp`): make them
  `constexpr int` (or a named `enum class` if they really are a set of
  states).
- **Anonymous enums used as tags** inside a struct (`enum { node, leaf } tag;`
  in `monomials/monideal.hpp`, `f4/f4-monlookup.hpp`,
  `schreyer-resolutions/res-f4-monlookup.hpp`): a small named
  `enum class`.
- The C-style elaborated type specifier `enum ComputationStatusCode f()` is
  used in many C++ function signatures. In C++ the `enum` keyword is
  redundant there; remove it when touching that code.

## 14. Replace `exptable.c` / `table.c` with modern C++ (S–M)

`exptable.{c,h}` (130 lines) is a C hash table from exponent vectors (fixed
length `int*`) to `long`. It is built on `table.{c,h}`, David Hanson's
generic table from *C Interfaces and Implementations*. The only user is
`matrices/matrix.cpp`, in two places:

- `Matrix::monomials` (around line 1742): collects the distinct monomials
  (restricted to some variables, plus the component) of all entries.
- `Matrix::coeffs` and its helper `coeffs_of_vec` (around lines 1855 and
  1807): maps each monomial to its row index in the coefficient matrix.

Nothing else uses `table.c`, so both can be removed.

**The hash is broken: both callers are quadratic.** `exp_hash` returns
8 × (sum of the exponents and the component), so the bucket depends only on
the degree. The table also never grows: it has at most 65521 buckets, chosen
once from the hint. For homogeneous input every monomial lands in the same
bucket, and each insert or lookup scans a linked list. Measured with
`f = sum flatten entries basis(d, ZZ/101[a..f])`:

| d | monomials | `monomials f` | `coefficients f` | `monomials` time / n² |
|---|---|---|---|---|
| 6 | 462 | 0.0007 s | 0.0011 s | 3.3 ns |
| 10 | 3003 | 0.021 s | 0.035 s | 2.4 ns |
| 14 | 11628 | 0.31 s | 0.65 s | 2.3 ns |

So 100k monomials would take about 23 s, and 1M about 40 minutes.

**The comments don't state the real contract.** The callers rely on facts
that `exptable.h` doesn't mention. A rewrite that follows the comments can
pass its own tests and still break the callers, or the other way around.
What the code actually does:

- **Keys are stored by pointer, not copied.** `Table_put` keeps the caller's
  `int*`. The caller must allocate a fresh key array for every `put` and
  never change or free it while the table lives. That's why both callers
  allocate a new array per term (`newarray_atomic` in the loop), while
  `get` can use a reused scratch buffer.
- **On a duplicate key, the old key pointer is kept and only the value is
  replaced.** The return value is the previous value, or 0 if there was
  none.
- **0 means "absent".** Values are `long`s cast through `void*` (the comment
  says "unsigned long"). `Matrix::coeffs` stores `i + 1` for that reason.
  If two columns of the monomial matrix have the same monomial, the later
  index silently wins.
- **`to_array` returns bucket order, not insertion order.** It returns a GC'd
  array of (key, value) pairs ending with `NULL`, and the keys are the
  stored pointers. `Matrix::monomials` sorts afterwards, so the order
  doesn't matter there.
- **Equality uses only the first `nvars` entries**, compared by subtraction
  (`xx[i] - yy[i]`, which can overflow, though only `== 0` is tested).
- **Not reentrant.** `nvars` is passed to the hash and compare functions
  through a static global, `table_nvars`, set before each call. Two tables
  in use at once from different threads would interfere.

When rewriting, write the contract down first, as comments and as unit tests
of the callers' real usage, and decide which of these facts to keep. The
C++ version can copy keys, which removes the per-term allocation in the
callers.

Plan:
1. Write a small C++ replacement: e.g. `std::unordered_map` keyed on
   `std::vector<int>` with a hash over the exponents. Or, more compactly,
   store all exponent vectors in one flat `std::vector<int>` arena and keep
   indices in the hash table. Keep insertion order if the callers depend on
   it (`Matrix::monomials` sorts its result afterwards; check
   `coeffs_of_vec`). `hash.hpp` and the exponent classes in `monomials/` may
   already provide pieces.
2. Unit test it in `unit-tests/`.
3. Switch the two callers in `matrix.cpp`. The current code also allocates
   one GC'd array per term (`newarray_atomic` in the inner loop), which goes
   away.
4. Remove `exptable.{c,h}`, `table.{c,h}`, and their entries in
   `CMakeLists.txt` and `Makefile.files.in` (`C_FILES`).
5. Test with `monomials` and `coefficients` on matrices from the M2 test
   suite and the `Macaulay2Doc` examples, including the inexact-coefficient
   case fixed recently (commit d8548bd18a, "fix SIGSEGV in coeffs_of_vec for
   inexact coefficient rings").

**Earlier attempt (2025, with Claude, unfinished):** saved in
`~/M2-attic/loose/M2-standalone-engine-exponent-table-code/M2/Macaulay2/e/`
(on Mike's machine, not in git). It was done on the old `standalone-engine`
branch, before the directory reorganization. What's there:

- `exponent-table.hpp` (429 lines): a header-only `class ExponentTable` on
  `std::unordered_map<ExponentVector, long, ExponentHash>`, where
  `ExponentVector` wraps a `std::vector<int>` and the hash is a
  boost-style `hash_combine`. Methods `put`, `get`, `size`, `to_array`, plus
  `to_c_array` / `free_c_array` and a C-compatible `exponent_table_*`
  wrapper so the callers could switch over unchanged.
- `unit-tests/ExponentTableTest.cpp` (378 lines): tests run against both the
  old C implementation and the new class (basic operations, zero and
  negative exponents, large tables, collisions, `to_array`, C-array format,
  C/C++ compatibility). `unit-tests/ExponentTablePerfTest.cpp` (225 lines)
  compares their speed.
- `matrix-migration-example.cpp`: sketches the change to both callers in
  `matrix.cpp`.
- The original prompt and notes: `mes-claude.md`, `CLAUDE.md`. Related
  patches are in `~/M2-attic/stashes/M2-standalone-engine-exponent-table-code/`
  (`stash-3.patch`, 2025-08-15, wires `exponent-table.hpp` into
  `Makefile.files` and `matrix.cpp`).

Not done: the callers were never switched, and the old files were never
removed. That session wrote code to match the comments in `exptable.h`. It
passed until it was tested on more random input, and then failed, because
the callers depend on an unstated fact about the input (see the contract
list above). Its real improvements: a proper hash (`hash_combine` over all
entries, instead of the degree), and copied keys. Its `CLAUDE.md` still says
it "preserved the original simple hash"; the code doesn't. Check the tests
against the contract above before reusing them. Starting point: copy the header and tests into the current tree,
fix includes and build entries, run the tests, then do steps 3–5 above.
Worth reconsidering: whether to keep the C wrapper at all (the callers are
C++), and whether `to_c_array` (which allocates a copy of every exponent
vector) should be replaced by iterating the table directly.

---

# Gröbner bases

## 15. Remove `GBProxy` (S)

`choose_gb` (`groebner-computations/comp-gb.cpp`) wraps every GB
computation it creates in a `GBProxy` (`comp-gb.cpp:146`,
`groebner-computations/comp-gb-proxy.hpp`). The proxy was meant to let a
finished computation be swapped for a lighter GB object (`replace_GB`), but
`replace_GB` has no callers. The header itself says "Should be expunged, as
full functionality isn't used."

What it costs: 19 forwarding methods, plus code that copies the stop
conditions and status between proxy and wrapped object
(`stop_conditions_ok`, `set_status(G->status())`). Bugs hide in that
copying.

Steps:
1. Return the computation directly from `choose_gb` instead of
   `new GBProxy(result)`.
2. Check that each `GBComputation` subclass that `choose_gb` can create
   (`gbA`, `GBinhom_comp`, `GB_comp`, F4, `binomialGB_comp`,
   `GBF4Interface`) provides everything the proxy forwarded, and handles
   status and stop conditions itself.
3. Remove `comp-gb-proxy.{hpp,cpp}`, the `friend class GBProxy` in
   `comp-gb.hpp`, and the build entries.
4. Run the GB tests in the M2 test suite and the package tests that use `gb`
   heavily, including interrupting a GB and restarting it with a higher
   degree limit.

## 16. Split up `gb-default` and give ZZ and local orders good algorithms (L)

`gbA` (`groebner-computations/gb-default.{hpp,cpp}`, 2848 lines) is the
engine's default GB algorithm, `Algorithm => Inhomogeneous` (engine
algorithm 2, the `default` case in `choose_gb`). It is also the only one
allowed over ZZ and for non-global monomial orders (`m2/gb.m2:122–125`).
Everything is in one class, with run-time branches:

- **Coefficients in ZZ** (about 19 `over_ZZ()` branches): strong Gröbner
  bases using ordinary S-pairs plus gcd pairs (`SPAIR_GCD_ZZ`,
  `spair_make_gcd_ZZ`, `reduce_ZZ`), with a separate monomial lookup table,
  `MonomialTableZZ`. Coefficients are `mpz` `ring_elem`s in `gbvector`s
  (`groebner-computations/gbring.cpp`). The algorithm is Mike's own; he
  worked out the math years ago, but it was never written down. It replaced
  an earlier weak-GB-over-ZZ algorithm, which was removed.
- **Local orders** (`is_local_gb`, about 8 branches; set when the monoid has
  non-term-order variables): Mora-style normal forms, choosing the divisor
  with the smallest "gap" (the ecart), in `find_good_divisor` around
  `gb-default.cpp:1743`, marked "new version, under development". No
  auto-reduction in that case.
- **Quotient rings, Weyl and skew-commutative algebras** (`SPAIR_RING`,
  `SPAIR_SKEW`).
- **Hilbert-function-driven** computation when a Hilbert function is
  supplied.

Its pair selection, reduction strategy and data structures are old and
slow, even over a field. That matters less there because F4 and mathicgb
exist, but over ZZ and for local orders there is no alternative.

Possible plan:
1. **A test and benchmark corpus first.** Collect GB examples over ZZ and
   with local orders (from the M2 tests, `Macaulay2Doc`, packages such as
   `LocalRings`, and the literature), with known answers or independent
   checks (e.g. Singular, Magma, or checking ideal membership and the
   strong-GB property directly). Time the current code on them.
2. **Split the class.** Separate the field, ZZ and local cases into their
   own classes sharing common pieces (pair queue, monomial lookup, `gbring`
   operations), so each can be improved without breaking the others. Do it
   in steps that keep every test passing, starting with the cases that
   touch the least shared code.
3. **Write down the math of the ZZ algorithm** (Mike), before or alongside
   the split: which pairs are formed (S-pairs and gcd pairs), which are
   discarded and why, what the reduction does, and why the result is a
   strong Gröbner basis. This is the specification for the separate ZZ
   class and for its tests.
4. **Improve the ZZ implementation.** Use flint `fmpz` coefficients rather
   than `mpz` `ring_elem`s (see projects 5–9), better pair selection and
   data structures, and consider linear-algebra (F4-style) reduction.
   Compare against other strong-GB-over-ZZ methods (e.g. Lichtblau's, and
   the signature-based algorithms of Eder, Pfister and Popescu; check the
   references before citing them) and other systems (Singular, Magma).
5. **Local orders:** a cleaned-up Mora tangent cone algorithm, finishing
   the "under development" ecart-based divisor choice, and compare with
   Lazard's homogenization approach and with Singular's implementation.

Each step is a separate project; step 1 is a good way to get started.

## 17. Say what `MinimalGenerators` and `trim` promise (M, front end and engine)

Over a field with a homogeneous (graded) input, "minimal generators" is
well defined. Over ZZ, even for homogeneous ideals, and for inhomogeneous
input in general, there is no good notion of a minimal generating set. Yet
`quotient`, `saturate`, `intersect` and others default to
`MinimalGenerators => true` and then call `trim`
(`packages/Saturation.m2`, `quotientHelper`). The result is cached under
the key `mingens B`.

In practice `MinimalGenerators => true` is only a suggestion ("try to make
the generating set smaller"), like `trim`. The interface should say so, and
say what is guaranteed:

- the ideal or module is unchanged (always);
- the generating set is minimal (only over a field, graded case);
- otherwise, some unspecified attempt at a smaller set.

Possible work: document the promises in the engine (`mingens`,
`trim`-related functions) and in the M2 documentation; rename or split
options if the current names promise too much; add tests that check the
"ideal unchanged" guarantee over ZZ and in the inhomogeneous case (see the
randomized checks below).

**Randomized check of ideal quotients over ZZ (2026-12-29).** 80 random
trials in ZZ[x,y,z] (50 homogeneous, 30 inhomogeneous; I with 2–3
generators of degree 2–3, f of degree 1–2, with generators multiplied by
small integers to create torsion), plus 80 principal-ideal tests. Ideals
compared by mutual containment, never by generating sets. No failures.
Checks: Q·f ⊆ I and I ⊆ Q; `trim` and `mingens` keep the ideal; default
(trimmed) result equals the untrimmed one; base change to QQ; I ∩ (f) by
elimination, divided by f (13 of the 30 inhomogeneous cases timed out at
10 s); and, with no GB at all, (g):(f) = (g/gcd(f,g)) and `syz(f,g)` =
(g/h, −f/h). Most checks use `gbA` over ZZ for membership, so they are not
fully independent; only the principal-ideal and QQ checks are.

**Independent degree-by-degree check (2026-12-29).** For homogeneous input,
(I:J)_d and the degree-D part of `syz` are integer kernels. They were
computed with `kernelLLL` and `hermite` from `LLLBases` (Macaulay2-language
code, no GB over ZZ) and compared, as lattices, with what `quotient` and
`syz` return. 100 random trials in ZZ[x,y,z]: J with 1–2 generators,
degrees 0–3, strategies `Quotient`, `Iterate` and the default (trimmed);
`syz` of random 1×k matrices (k = 2–3) in degrees 0–5. No failures. All 100
`syz` checks completed; 63 of the 100 colon checks completed, the rest hit
the 10 s limit (probably slow LLL; the driver doesn't distinguish timeouts
from errors).

**Inhomogeneous check with certificates (2026-12-30).** Bugs are most
likely on inhomogeneous input. Here a "yes" is a certificate checked by
multiplication alone: v ∈ image G when G·(v // G) = v. A wrong GB can make
a check fail but cannot make a wrong answer pass. Each trial checks:

- **GB of I:** `getChangeMatrix` reproduces `gens gb I`; random elements of
  I reduce to 0.
- **Quotient** (`Quotient` and `Iterate`):
  - sound: q·f is certified in I; I ⊆ Q;
  - complete: every g of degree ≤ 2 with g·f = Σ aₖiₖ (degrees ≤ deg f + 3)
    is certified in Q. These g come from an integer kernel computed with
    NTL's `LLL`, not `gbA`.
- **`syz`** of 2–3 elements: every syzygy with entries of degree ≤ 3 is
  certified in the image. This is exact, with no degree-bound
  approximation.

Results:

- 100 random trials in ZZ[x,y,z] (coefficients up to 9, all degrees 0–3
  mixed): no failures, no errors, 2 quotient timeouts at 10 s. In these
  trials, 40% of the quotients lay strictly between I and R and GBs had up to
  25 elements, but no I contained an integer.
- So a second batch of 100 was built for torsion: an integer generator, or
  generators with different contents. 60 of the 100 had an integer in
  `gb I`. No failures, no timeouts.

A sanity run confirmed that deliberately wrong answers are rejected.

Engine oddity seen: on inhomogeneous input the columns of `getChangeMatrix`
have different degrees from `gens gb I` ({4},{5} against {2},{3}, perhaps
sugar degrees). The entries agree, so only `==` notices.

Not yet covered: modules (I ⊆ Rʳ), `saturate`, more variables, larger
degree bounds in the completeness check, local orders. Also note: the
elimination GBs over ZZ taking over 10 s on such small inputs is itself a
performance data point for project 16.

---

# New rings

## 18. Polynomial rings with sparse monomials and unboundedly many variables (L)

A polynomial ring over a coefficient ring A (a `Ring` or an aring), with
an unknown or very large number of variables, and monomials stored
sparsely (varpower form: (variable, exponent) pairs). The ring class would
optimize multiplication, substitution and the usual computer algebra
operations, and there would be Gröbner bases for it.

Goal: for polynomials of small degree in 100 or more variables, compute
Gröbner bases quickly up to a degree bound, even when each polynomial has
hundreds of thousands of terms. Sparse monomials cost something for few
variables, but dense exponent vectors are hopeless here.

Representation: like `Polynomial` (`Polynomial.hpp`): one `std::vector`
for the concatenated monomials and another for the coefficients, and allow
module monomials (a component) too. Non-GC storage, owned by the
polynomial (see project 9).

Existing pieces to build on or learn from:
- `Polynomial<CoefficientRingType>` (`Polynomial.hpp`), used by the
  noncommutative algebras (`M2FreeAlgebra`, `NCAlgebras/`, `NCF4`): two
  vectors (coefficients, monomials), with `Monom` and `ModuleMonom`. Today
  it uses `gc_vector`.
- `BasicPoly` (`BasicPoly.hpp`): `mpz_class` coefficients, components,
  and "a concatenated list of varpower monomials". Used by the
  polynomial-list parser and `gb-f4/` (`GBF4Interface`, `PolynomialList`).
- `ExponentList` (`monomials/ExponentList.hpp`): operations on
  `[length, v1, e1, ..., vr, er]` monomials, no allocation.
- `NCF4` (`NCAlgebras/NCF4.hpp`): an F4-style (linear-algebra) GB on
  `Polynomial`, a model for a degree-by-degree GB here.

Possible steps:
1. Design: monomial encoding (varpower with a length prefix, or with the
   degree stored too), monomial order(s) to support first (graded reverse
   lex, by degree), hashing of monomials for the linear algebra.
2. Arithmetic: add, multiply (heap-based, see project 4), substitution,
   with unit tests and benchmarks against `PolyRing` for few variables.
3. Front-end access: how a user creates such a ring and moves polynomials
   in and out.
4. A degree-bounded GB, F4-style, over ZZ/p first (sparse linear algebra,
   see project 8), then other coefficient rings.

---

# Memory management

## 19. Remove finalization cycles (S–M)

**The rule.** libgc never finalizes an object that has a finalizer and can
reach itself through a chain of pointers. The object's direct pointers to
itself don't count when it is registered with
`GC_REGISTER_FINALIZER_IGNORE_SELF`, as rings are (`newdelete.hpp`). The
chain may pass through any GC objects, with or without finalizers. Such an
object is never freed, and neither is anything it points to. When a
collection finds one unreachable, libgc prints

    GC Warning: Finalization cycle involving 0x...

The warning appears only for objects that are already unreachable, and
only if a collection runs afterwards. A test that ends while its ring is
still in a variable shows nothing.

**What is known (2026-12-31).**
- **Weyl algebras.** The cycle is
  `WeylAlgebra -[gb_ring_]-> GBRingWeyl(ZZ) -[weyl]-> WeylAlgebra`. The
  back-pointer is `const WeylAlgebra *weyl` in the `GBRing` base
  (`groebner-computations/gbring.hpp:98`, set in `gbring.cpp:196,205`). It
  is used only in the two `gbvector_mult_by_term` overrides
  (`gbring.cpp:224,235`). Which ring leaks depends on the coefficients
  (`WeylAlgebra::create`, `rings/weylalg.cpp:113–117`):
  - over QQ, the ring creates a second Weyl algebra over ZZ, and its
    `GBRingWeylZZ` points to that one. The user's ring is freed, but the
    ZZ copy is on the cycle and never is;
  - over other coefficient rings, the `GBRing` points to the ring itself,
    and the user's ring is never freed.

  Either way a `WeylAlgebra` leaks, with its `GBRing` and everything they
  point to. First seen in `tests/normal/monoids.m2`, where `RatAnn`
  creates Weyl algebras. In the WeylAlgebras package's 11 tests, all 11
  processes leak, 169 Weyl algebras in all.
- **Solvable algebras** should have the same cycle, through
  `const SolvableAlgebra *solvable` (`gbring.hpp:101`). Not confirmed yet.
- **Startup.** `ZZ`, the trivial monoid and the trivial polynomial ring
  point to each other through their degree rings (`Ring::degree_ring`,
  `Monoid::mDegreeRing`, `Monoid::set_trivial_monoid_degree_ring`). These
  are singletons that live for the whole session, so this does no harm,
  but every process reports it.
- Ordinary polynomial rings, quotients and skew-commutative rings are
  fine: `GBRingPoly` and `GBRingSkew` keep only the coefficient ring and
  the monoid, and a quotient shares its ambient ring's `GBRing`
  (`rings/polyring.cpp:124`).
- The front end registers many finalizers too: `threadRWLockFinalizer` ran
  760,000 times in one test file (`monoids.m2`).

The survey of all package tests (experiment E008 in m2-experiments) will
fill in this list.

**How to find them.** `tools/fincycle` in
[m2-experiments](https://github.com/mikestillman/m2-experiments) is a small
library loaded into M2 with `DYLD_INSERT_LIBRARIES` (macOS, a build with
`--enable-memdebug`). It records every object given a finalizer, and at
exit finds each one that can reach itself, reachable or not. For each, it
prints the shortest path back to itself, with class names and field
positions. Experiment E008 runs it on every package's tests.

**Ways to break a cycle.** A back-pointer from an owned object to its
owner causes all of the cycles found so far.
1. Hide the back-pointer from the collector: store it with
   `GC_HIDE_POINTER` and read it through an accessor. This is the smallest
   change. It is safe because the owner outlives what it owns, as long as
   nothing keeps the owned object (here, a `GBRing`) after its ring is
   gone. Check that first: for example, a GB computation holding the
   `GBRing` but not the ring.
2. Register the owner with `GC_REGISTER_FINALIZER_NO_ORDER`. This breaks
   every cycle through it at once, but it gives up the ordering guarantee
   for that object, which the GC-removal plan relies on.
3. Don't store the back-pointer: pass the ring to the methods that need it
   (for `GBRingWeyl`, the two `gbvector_mult_by_term`). This is the
   cleanest, but means more changes at the call sites.

Option 1 is the suggestion for the Weyl and solvable cases, and option 3
where the calls are few.

Steps:
1. Add finalization counts for rings to `engineMemory()` (`finalize.cpp`
   already has the counters `polyrings_nfinalized`/`_nremoved`, never
   incremented). Then an ordinary test can check that a dropped Weyl
   algebra gets finalized, without the debug tool. Write that test; it
   fails today.
2. Fix `GBRing::weyl` and `GBRing::solvable`, one change each.
3. Rerun E008 and take the next cycle on the list.

**Payoff.** Programs that create Weyl algebras in a loop (D-module
computations do) stop leaking them. And the GC-removal plan needs cycle-free
ownership before engine objects can be freed explicitly.

## 20. Compact, immutable free modules and Schreyer orders (M–L)

**Today.**
- A `FreeModule` (`free-modules/freemod.hpp`) holds a `const Ring*`, a
  `gc_vector<monomial>` of degrees, and a `SchreyerOrder*` or null.
- **Each degree is its own GC allocation** (`Monoid::make_new`). A degree
  is an encoded monomial of the degree monoid, with order
  `{Weights => {n:-1}, GroupLex => n}` (`m2/monoids.m2:375`). So for
  degree rank 1 it is 2 ints, plus the vector's 8-byte pointer to it, plus
  GC overhead. A module of rank n takes n + 2 allocations, even for `R^n`
  with all degrees 0.
- **Free modules are mutable.** Most of the 93 `append` calls build a new
  module before anyone else sees it. Three cases change one that is
  already in use:
  - `MatrixConstructor` sets column degrees with `change_degree` through a
    `const_cast` (`matrices/matrix-con.cpp:76,89`);
  - `matrix.cpp:697` uses `direct_sum_to`;
  - the resolutions grow their free modules with `append_schreyer`. In
    `gb2_comp::schreyer_append` (`resolutions/res-a2-gb.cpp:480`), the
    syzygy module `Fsyz`, reached through a `const_cast`, grows while the
    GB computation is using it. The others are `res-a0.cpp:2046,2066`,
    `res-a1.cpp:1355`, `res-a2.cpp:111` and
    `schreyer-resolutions/res-f4-m2-interface.cpp:176,212`.
- **`SchreyerOrder`** (`free-modules/schreyer-orders.hpp`) is already
  contiguous: one `gc_vector<int>` holding, per component, `compare_num`
  followed by the encoded base monomial. But it is a separate object with
  its own finalizer (`intern_SchreyerOrder`), and that finalizer only
  clears the vector (`SchreyerOrder::remove`), which the collector would
  free anyway. Its destructor calls `abort()`.
- `computeHashValue` and `is_equal` walk every degree.

**What large ranks cost (2026-12-31,** release build, `R = QQ[x,y,z]`,
seconds):

| operation | 10⁴ | 10⁵ | 10⁶ |
|---|---|---|---|
| `rawFreeModule(raw R, N)` | 0.0001 | 0.0008 | 0.007 |
| `R^N` | 0.0001 | 0.0009 | 0.009 |
| `rawFreeModule` with a list of degrees (degree rank 2) | 0.003 | 0.06 | 0.56 |
| `S^{degrees}`, degree rank 2 | 0.011 | 0.12 | 1.6 |
| `rawDirectSum(f,f)` | 0.0002 | 0.002 | 0.034 |
| `F ++ F` | 0.018 | 0.25 | 2.4 |
| `F_0` | 0.003 | 0.058 | 0.49 |
| `id_F` | 0.001 | 0.011 | 0.09 |
| `rawMultiDegree f` | 0.0002 | 0.002 | 0.032 |

Making `R^N` is cheap. The engine operations cost 20–50 ns per component,
and their time is mostly the per-component allocations. The front end
costs 10–100 times more (`F ++ F`, `F_0`, `S^{degrees}`). So "R^N is slow"
is mostly a front-end project (see step 6). The engine part is about memory
and allocations, and about getting free modules ready to leave GC.

**Mike's ideas, with notes:**
1. **Contiguous degrees.** One array of rank × (monomial size) ints,
   allocated atomically: `gc_vector<int>` does that, since `gc_allocator`
   allocates pointer-free types atomically. `degree(i)` returns a pointer
   into it, so its 40 callers don't change. That is 2 allocations instead
   of n + 2, and the collector doesn't scan the array.
2. **Don't store zero degrees.** For `R^N`, store no array, only the rank
   and a flag, and have `degree(i)` return a shared zero monomial.
3. **Compress runs:** "100 0's, then 200 1's" stored as a list of
   (start, degree) runs. Free modules in resolutions are usually sorted by
   degree, so they have as many runs as distinct degrees. The cost is that
   `degree(i)` becomes a binary search over the runs, and it is called
   once per term in `vec_degree`-style loops (`rings/ring-vecs.cpp:773–832`).
   Measure that before choosing it over idea 1.
4. **Exponent vectors instead of encoded monomials.** The encoding is the
   weight followed by the exponents, so an exponent vector saves one int
   per degree. It also makes `rawMultiDegree` (`interface/freemodule.cpp:94`)
   a copy, and the list-of-degrees constructor saves a conversion. But the
   callers use degree-monoid operations (`mult`, `compare`) on the result.
   This fits better as part of a larger change: degrees as plain int
   vectors, with no degree monoid inside the engine.
5. **Immutable.** Build with a `FreeModuleBuilder` (as `MatrixConstructor`
   builds a matrix), and `build()` returns a `const FreeModule*` that never
   changes. The 93 `append` uses mostly become builder calls. The hard
   cases are those that grow a module while it is in use, above all
   `Fsyz` in `res-a2-gb.cpp`. There, the computation could keep its own
   growing builder and publish a new immutable module when one is asked
   for. That module is copied, and the front end can ask at any time, for
   example after an interrupt. Check which of the older resolution
   algorithms (`res-a0`, `res-a1`, `res-a2`) are still used before
   reworking them.
6. **Unique `R^N` for small N.** Once modules are immutable, each ring can
   keep `R^0 .. R^k` with zero degrees and hand out the same pointer. That
   saves allocations, and `is_equal` starts with a pointer comparison.
   More generally, hash-cons every free module by (ring, degrees,
   Schreyer order), but measure first how often equal modules are made.
7. **Schreyer order inside the free module.** Make `SchreyerOrder` a
   member of `FreeModule`, possibly empty, instead of a separate finalized
   object. The finalizer can go first, on its own: it does nothing useful.

**Steps** (each one separately testable):
0. Rename the data members to start with `m`, as in newer engine code:
   - in `FreeModule`, `R` → `mRing`, `components` → `mDegrees` and
     `schreyer` → `mSchreyerOrder`;
   - in `SchreyerOrder`, `M` → `mMonoid`, `_order` → `mOrder`,
     `_nslots` → `mNumSlots` and `_rank` → `mRank`.

   No code outside `freemod.{hpp,cpp}` and `schreyer-orders.{hpp,cpp}` uses
   these members, including the friend classes `Ring` and
   `ResF4toM2Interface`, so it is a pure rename. Do it first, in its own
   commit, so the later diffs show only real changes.
1. Remove the `SchreyerOrder` finalizer (`intern_SchreyerOrder`); `remove`
   only clears a GC vector. Check `engineMemory` and run the resolution
   tests.
2. Store the degrees in one flat array (idea 1), with `degree(i)`
   unchanged. Benchmark `R^N`, `rawDirectSum`, `rawTensor`, and a
   resolution with large free modules (memory and time).
3. Zero degrees stored as a flag (idea 2).
4. A `FreeModuleBuilder`, introduced one caller at a time, then remove
   `append`, `change_degree` and `direct_sum_to` from `FreeModule`. The
   resolution code goes last, and decides whether the growing-`Fsyz` case
   is rewritten or keeps a mutable class of its own.
5. Make the Schreyer order a member (idea 7), and share `R^n` (idea 6).
6. Front end: profile `F ++ F`, `F_0` and `S^{degrees}` at rank 10⁶. The
   engine part of each is 1–10% of the time.

Then decide about runs (idea 3) and exponent vectors (idea 4), with
measurements.

**Connections.** Immutability makes `std::shared_ptr<const FreeModule>` the
natural ownership once `Matrix` leaves GC (GC-removal plan, "Classes" in
m2-experiments). Project 8 (compact sparse matrices) benefits from flat
degrees too.

---

# Free resolutions

The nonminimal free resolution, `freeResolution(M, Strategy => Nonminimal)`
(`res(..., FastNonminimal => true)`, engine Algorithm 4), lives in
`schreyer-resolutions/`. It is relatively fast, and worth making faster. It
works over a polynomial ring, not a quotient, with 0 < char < 2^15
(`packages/Complexes/FreeResolution.m2:677`). `minimalBetti` uses it:
the minimal Betti numbers are the nonminimal ones less the ranks of the
degree-zero parts of the maps.

## 21. Clean up the rank computations in the nonminimal resolution (M)

**Where.**
- `SchreyerFrame::rank` and the three `rankUsing...` functions
  (`schreyer-resolutions/res-f4-m2-interface.cpp:580–706`), with the
  `DegreeZeroMapGenerator` above them.
- `computeRank`, `computeRanks` and `minimalBettiNumbers`
  (`res-schreyer-frame.cpp:141`, `918–986`), and the status table
  `mComputationStatus` (values 0–3, explained only in a comment,
  `res-schreyer-frame.hpp:222–229`).

**Problems.**
- **Three near-copies:** `rankUsingSparseMatrix`, `rankUsingDenseMatrix`
  (FFPACK) and `rankUsingDenseMatrixFlint` repeat the same timing and
  tracing code. The flint one is never called.
- **The choice between sparse and dense is a hard-coded density,**
  `frac_nonzero <= .007`.
- **The sparse path is heavy for a rank.** It builds an engine `Matrix`
  over the polynomial ring, one `R->from_long` ring element per entry,
  then runs a `GaussElimComputation`, a general GB computation, and reads
  off the rank from its initial matrix.
- **The dense path copies** into a `DMat`, through two near-identical
  functions (`setDMatFromSparseMatrixGenerator` and its transposed twin).
- **The rank code sits in the interface file,** although it is
  frame logic. There is leftover code too: the unused `mMinimalizeTODO`, a
  `WARNING` printed to `std::cout` in `minimalBettiNumbers`, and
  commented-out debugging.
- Only the rank is returned, not the pivots, although project 22 needs
  them.

**Steps.**
1. Move the rank code into its own file, `res-schreyer-ranks.cpp`,
   unchanged.
2. Make status a named `enum class` instead of 0–3.
3. Write one rank function, parametrized by the matrix type, with the
   timing and tracing once. Either delete the flint variant, or benchmark
   it against FFPACK and keep the faster one.
4. **Sparse rank without `Matrix` and `GaussElimComputation`:** eliminate
   directly on the columns `DegreeZeroMapGenerator` produces, with mod-p
   coefficients. Look first for an existing sparse mod-p elimination to
   reuse, for example the F4 row reduction in this directory (`res-f4.cpp`)
   or the one in `f4/`. This is where some refactoring of the linear
   algebra may be needed (maybe not).
5. Have the rank function return the pivots (row, column) as well, for
   project 22.
6. Choose sparse or dense from measurements, not a fixed 0.007.

**Testing and benchmarks.** `minimalBetti` must give the same answers on
the test suite and on the examples in `Macaulay2Doc`. For timing, use a set
of resolutions where the ranks matter, for example canonical curves and
random points in P^n. `gbTrace >= 2` already prints the size, density and
time of each rank, and `timeComputeRanks` and `timeComputeSparseRanks`
add them up.

## 22. Minimalize a nonminimal resolution (L, new feature)

**Goal.** From the nonminimal, homogeneous resolution computed in
`schreyer-resolutions/`, compute the minimal free resolution: its free
modules and maps, and optionally the comparison map from the nonminimal
one. Do it in the engine, degree by degree.

**Today.**
- Only the minimal Betti numbers can be computed in the engine.
- The general `minimize Complex` in Complexes
  (`packages/Complexes/ChainComplex.m2:1159`) works for any complex of free
  modules, through `syz`, a pushout and `prune`. Its own comments say "TODO:
  improve the performance" and that `prune` "appears to be overkill".
- `schreyer-resolutions/TODO-branch-res-2018`, item 6: "nonminimal -->
  minimal resolution. How best to do this? e.g. use zig-zag idea of Frank?"

**The idea.** In a homogeneous resolution, the non-minimal part is the
degree-zero part of the maps: the scalar matrices that `rank` already
builds, one for each (slanted degree, level). Each pivot (a unit entry)
pairs a generator of F_i with one of F_(i-1). Each such pair splits off a
trivial complex R(-d) → R(-d), which can be cancelled. Cancelling a block A
of pivots changes the map next to it by D − C·A⁻¹·B. This is Gaussian
elimination on the complex. Done in order of degree, the corrections are
the zig-zag paths through the cancelled pairs. The pieces are in place:
- the frame's levels;
- the syzygies as `ResPolynomial`s, in the frame's Schreyer order;
- the degree-zero maps (`DegreeZeroMapGenerator`), and pivots once project
  21 step 5 is done.

**Steps.**
1. **Decide the interface.** What the engine returns: the matrices of the
   minimal resolution per level, probably through `ResF4toM2Interface`,
   which already makes `Matrix`es from the frame. And how the front end
   gets it, through `minimize` on a nonminimal `freeResolution`, or as a
   new strategy.
2. Pivots from the rank computation (project 21).
3. **Minimalize one pair of adjacent levels in one degree,** and compare
   with `minimize` from Complexes on small examples.
4. **All levels and degrees.** The order matters, since a cancellation
   changes the maps on both sides.
5. **Benchmark** against `minimize` and against computing the minimal
   resolution directly (the default `res`). The goal is to be faster than
   the direct computation on large examples.

**Testing.**
- The result is a complex: `dd^2 == 0`.
- Its Betti numbers equal `minimalBetti`.
- It resolves the same module: the homology is 0 except in degree 0, where
  it is M. Or compare with `res M` up to isomorphism.
- With the comparison map: it is a quasi-isomorphism to the nonminimal
  resolution.

---

## Housekeeping

- Merge branch `fix-missing-override` before starting (see project 11), so
  new warnings are visible.
- The old `TODO` file in this directory dates from 2012 and is mostly
  historical.
