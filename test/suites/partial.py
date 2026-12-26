import os


from sailtest import *

_SUITE_DIR = os.path.join(TEST_DIR, "partial")


@suite("partial", _SUITE_DIR)
class PartialTests(SailTest):
    """Partial evaluation of functions that depend on unknown values.

    Each test is a Sail file with a script of :partial commands, which is run
    both with and without inlining. The results must be the same.
    """

    def run(self):
        self.banner("Testing partial evaluation with unknown values")
        self.run_tests("partial", Batcher(_SUITE_DIR), self._test, testdir=_SUITE_DIR)

    def _test(self, filename, basename):
        step(
            f"sed 's/^:partial /:partial_inline /' {basename}.isail > {basename}_inline.isail"
        )
        for script in [basename, f"{basename}_inline"]:
            step(
                f"timeout 30s '{self.sail}' --no-warn -is {script}.isail {filename} > {script}.result"
            )
            step(f"diff {script}.result {basename}.expect")
        if not args.keep_intermediate:
            step(
                f"rm {basename}_inline.isail {basename}.result {basename}_inline.result"
            )
