import os
import sys


from sailtest import *

_SUITE_DIR = os.path.join(TEST_DIR, "lean")
_EXEC_DIR = os.path.join(_SUITE_DIR, "..", "exec")
_EXTERNS_DIR = os.path.join(_SUITE_DIR, "..", "externs")

skip_selftests = {
    "outcome_impl",  # custom outcome types (not expected to work)
    "outcome_impl_int",  # custom outcome types (not expected to work)
    "outcome_impl_bool",  # custom outcome types (not expected to work)
    "real",
    "poly_outcome",
    "string_of_bits",
    "pointer_assign",
    "concurrency_interface",
    "issue429",
    "nexp_simp_euclidian",
    "real_prop",
    "constructor247",
    "deep_poly_nest",
    "newtype",
    "concurrency_interface_v2",
    "concurrency_interface_v2_var",
    "config_map_guard",
    "exists_tuple_order", # needs proper dependent pair
    "exists_union_order", # needs proper dependent pair
    "negative_shifts", # lean-sail does not take a negative start for get_slice_int and set_slice_int, or a negative amount for arith_shiftr
    "assert_sc", # short-circuit second assert operand
    "assert_unit_arg",
}

skip_externs = {
    # externs that we'll probably never need for the Lean backend
    "__WakeupRequest",
    "__SleepRequest",
    # emulator built-ins
    "__read_mem_exclusive_hash",
    "__read_mem_hash",
    "__read_mem_ifetch_hash",
    "__write_mem_exclusive_hash",
    "__write_mem_hash",
    "read_mem_exclusive_hash",
    "read_mem_hash",
    "read_tag_hash",
    "read_mem_ifetch_hash",
    "write_mem_exclusive_hash",
    "write_mem_hash",
    "write_tag_hash",
    # Intended for the C backend
    "append_64",
    # Monomorphisation (could do this for entertainment value, but shouldn't be necessary)
    "bitvector_cast_in",
    "bitvector_cast_out",
    "string_of_bits_subrange",
    # Don't currently support lib/elf.sail
    "elf_entry",
    "elf_tohost",
    # Misc
    "pow_real", # faking reals with floats doesn't quite provide enough accuracy for the comparisons
    "print_real", # not worth implementing
    "undefined_list", # we don't seem to allow undefined lists at the moment, so maybe don't bother?
    "putchar", # Currently declared as pure, so we can't do anything useful
}

@suite("lean", _SUITE_DIR)
class LeanTests(SailTest):
    def run(self):
        self.banner("Preparing the support library")
        support_lib = self._get_support_lib()
        print("...done!")

        self.banner("Testing lean target (sub-directory: lean)")
        self.run_tests(
            "lean",
            Batcher(_SUITE_DIR),
            self._make_test(support_lib, runnable=False),
            testdir=_SUITE_DIR,
        )

        self.banner("Testing lean target (sub-directory: exec)")
        self.run_tests(
            "exec (lean runnable)",
            Batcher(_EXEC_DIR),
            self._make_test(support_lib, runnable=True, skip_list=skip_selftests),
            testdir=_EXEC_DIR,
            skip_fn=self._make_skip_fn(skip_selftests),
        )

        self.banner("Testing lean target (sub-directory: externs)")
        self.run_tests(
            "exec (lean runnable)",
            Batcher(_EXTERNS_DIR),
            self._make_test(support_lib, runnable=True, skip_list=skip_externs),
            testdir=_EXTERNS_DIR,
            skip_fn=self._make_skip_fn(skip_externs),
        )

    def _get_support_lib(self):
        local = args.lean_local_support_library
        if local:
            lib_path = os.path.abspath(local)
        else:
            lib_path = os.path.join(_SUITE_DIR, "support-lib")
            step(f"rm -rf '{lib_path}' || true")
            step(
                f"git clone https://github.com/rems-project/lean-sail.git '{lib_path}'"
            )
        print("Building the support library")
        # Avoid races from parallel tests by prebuilding
        step("lake build Sail:static", cwd=lib_path)
        return lib_path

    def _make_skip_fn(self, skip_list):
        def skip_fn(filename, basename):
            return not args.run_skips and basename in skip_list

        return skip_fn

    def _make_test(self, support_lib, runnable, skip_list=None):
        def fn(filename, basename):
            is_skip = skip_list is not None and basename in skip_list and args.run_skips
            # The forked child's cwd is already set to testdir by run_tests().
            step(f"rm -rf {basename} || true")
            step(f"mkdir -p {basename}")
            extra_flags = (
                [
                    "--splice",
                    "../exec/rocq-print.splice",
                    "--strict-bitvector",
                    # Lean output includes type variables in comments, so we need this for consistent output
                    "--dsequential",
                ]
                if runnable
                else ["--lean-matchbv"]
            )
            extra_flags_str = " ".join(extra_flags)
            step(
                f"'{self.sail}' {extra_flags_str} {filename} --lean --lean-single-file"
                f" --lean-executable --lean-output-dir {basename} --lean-lib-path {support_lib}",
                name=filename,
            )
            step("lake update", cwd=f"{basename}/out", name=filename)
            if runnable:
                expected_status = 1 if basename.startswith("fail") else 0
                step(
                    "timeout 90s lake exe run > expected 2> err_status",
                    cwd=f"{basename}/out",
                    name=filename,
                    expected_status=expected_status,
                    stderr_file=f"{basename}/out/err_status",
                )
            else:
                # NOTE: lake --dir does not behave the same as cd $dir && lake build...
                step("lake build", cwd=f"{basename}/out", name=filename)

            if not runnable:
                output = f"{basename}/output"
                step(f"cat {basename}/out/Out/Defs.lean > {output}")
                step(
                    f'echo >> {output}; echo "XXXXXXXXX" >> {output}; echo >> {output}'
                )
                step(f"cat {basename}/out/Out.lean >> {output}")
                status = step_with_status(
                    f"diff {output} {basename}.expected.lean", name=filename
                )
                if status != 0:
                    if args.update_expected:
                        print(f"Overriding file {basename}.expected.lean")
                        step(f"cp {output} {basename}.expected.lean")
                    else:
                        sys.exit(1)
            else:
                if os.path.exists(f"{basename}.expect"):
                    status = step_with_status(
                        f"diff {basename}/out/expected {basename}.expect", name=filename
                    )
                    if status != 0:
                        sys.exit(1)

            if not args.keep_intermediate:
                step(f"rm -rf {basename}")
            if is_skip:
                print(f"{basename} now passes!")

        return fn
