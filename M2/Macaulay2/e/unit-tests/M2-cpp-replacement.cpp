// In the unit tests, system_interrupted() reads this flag (false unless a
// test sets it), so that tests can exercise interrupt handling.
namespace M2::testing {
bool interruptRequested = false;
}
bool system_interrupted() { return M2::testing::interruptRequested; }
// Local Variables:
// compile-command: "make -C $M2BUILDDIR/Macaulay2/e/unit-tests check  "
// indent-tabs-mode: nil
// End:
