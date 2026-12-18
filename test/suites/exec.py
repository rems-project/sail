import os
import shutil
import sys


from sailtest import *

_SUITE_DIR = os.path.join(TEST_DIR, "exec")


def _leak_checker():
    """Return a command prefix that runs a binary under a leak checker, or None.

    Prefers valgrind; falls back to the `leaks` tool on macOS, where valgrind
    is generally unavailable. `leaks --atExit` exits non-zero if the process
    leaked any memory.
    """
    if shutil.which("valgrind"):
        return (
            "valgrind --leak-check=full --track-origins=yes"
            " --errors-for-leak-kinds=all --error-exitcode=2"
        )
    if sys.platform == "darwin" and shutil.which("leaks"):
        return "leaks --quiet --atExit --"
    return None


class _ExecCBase(SailTest):
    """Shared helper for the C and C++ exec sub-suites. Not registered."""

    def _run_c_tests(
        self,
        name,
        c_opts,
        sail_opts,
        valgrind,
        compiler="cc",
        actually_cpp=False,
        expected_failures=None,
    ):
        """Run a C/C++ test suite, handling the leak-checker-unavailable case."""
        self.banner(
            f"Testing {name} with C options: {c_opts} Sail options: {sail_opts} leak check: {valgrind}"
        )
        leak_checker = _leak_checker() if valgrind else None
        if valgrind and leak_checker is None:
            print("skipping because no leak checker (valgrind or macOS leaks) found")
            self.add_results(Results(name))
            return
        extension = "cpp" if actually_cpp else "c"
        target_opt = "--cpp" if actually_cpp else "-c"

        def fn(filename, basename):
            step(
                f"'{self.sail}' --no-warn {target_opt} {sail_opts} {filename} -o {basename}"
            )
            step(
                f"{compiler} {c_opts} {basename}.{extension}"
                f" '{self.sail_dir}'/lib/*.c -lgmp -I '{self.sail_dir}'/lib -o {basename}.bin"
            )
            step(
                f"./{basename}.bin > {basename}.result 2> {basename}.err_result",
                expected_status=1 if basename.startswith("fail") else 0,
                stderr_file=f"{basename}.err_result",
            )
            step(f"diff {basename}.result {basename}.expect")
            if os.path.exists(f"{basename}.err_expect"):
                step(f"diff {basename}.err_result {basename}.err_expect")
            if valgrind and not basename.startswith("fail"):
                step(f"{leak_checker} ./{basename}.bin")
            if not args.keep_intermediate:
                step(
                    f"rm {basename}.{extension} {basename}.h {basename}.bin {basename}.result"
                )

        self.run_tests(
            name,
            Batcher(_SUITE_DIR),
            fn,
            testdir=_SUITE_DIR,
            expected_failures=expected_failures,
        )


@suite("exec.c", _SUITE_DIR)
class ExecCTests(_ExecCBase):
    def run(self):
        self._run_c_tests("unoptimized C", "", "--c-no-mangle", False)
        self._run_c_tests("unoptimized C", "", "", True)
        self._run_c_tests("optimized C", "-O2", "-O", True)
        self._run_c_tests("constant folding", "", "-Oconstant_fold", False)
        self._run_c_tests(
            "undefined behavior sanitised", "-O2 -fsanitize=undefined", "-O", False
        )
        self._run_c_tests("address sanitised", "-O2 -fsanitize=address -g", "-O", False)
        self._run_c_tests(
            "__int128 undefined behavior sanitised",
            "-O2 -fsanitize=undefined",
            "-O --c-int128",
            False,
        )
        self._run_c_tests("unoptimized C with __int128", "", "--c-int128", False)


@suite("exec.cpp", _SUITE_DIR)
class ExecCppTests(_ExecCBase):
    _xfails = {
        "cabbrev.sail": "my_pair_in_c is declared in a namespace in C++",
        "xlen_val.sail": "assumes variables are still global",
        # TODO: These use `$c_in_main` to add a call to `sail_set_abstract_xlen(32)` to `main()`
        # but for C++ it needs to go in `model_main()` and be `model.sail_set_abstract_xlen(32)`.
        "abstract_sizeof_no_use.sail": "difficult to call model.sail_set_abstract_... in the right place",
        "abstract_type.sail": "difficult to call model.sail_set_abstract_... in the right place",
        "tl_let_flow_change.sail": "difficult to call model.sail_set_abstract_... in the right place",
    }

    def run(self):
        self._run_c_tests(
            "unoptimized C with C++ compiler", "-xc++", "", False, compiler="c++"
        )
        self._run_c_tests(
            "optimized C with C++ compiler", "-xc++ -O2", "-O", True, compiler="c++"
        )
        self._run_c_tests(
            "unoptimized C++",
            "",
            "",
            False,
            compiler="c++",
            actually_cpp=True,
            expected_failures=self._xfails,
        )
        self._run_c_tests(
            "optimized C++",
            "-O2",
            "-O",
            True,
            compiler="c++",
            actually_cpp=True,
            expected_failures=self._xfails,
        )
        self._run_c_tests(
            "optimized C++ with __int128",
            "-O2",
            "-O --c-int128",
            False,
            compiler="c++",
            actually_cpp=True,
            expected_failures=self._xfails,
        )


@suite("exec.interpreter", _SUITE_DIR)
class ExecInterpreterTests(SailTest):
    def run(self):
        if os.name == "posix":
            self.banner("Testing interpreter")
            self.run_tests(
                "interpreter",
                Batcher(_SUITE_DIR),
                self._test,
                testdir=_SUITE_DIR,
            )
        else:
            print(
                "Skipping interpreter tests because the interpreter is only supported on Unix-like platforms"
            )

    def _test(self, filename, basename):
        step(
            f"timeout 10s '{self.sail}' -undefined_gen -is execute.isail"
            f" -iout {basename}.iresult {filename}"
        )
        step(f"diff {basename}.iresult {basename}.expect")
        if not args.keep_intermediate:
            step(f"rm {basename}.iresult")


@suite("exec.partial", _SUITE_DIR)
class ExecPartialTests(SailTest):
    _inline = False

    def run(self):
        self.banner(f"Testing partial inlining: {self._inline}")
        self.run_tests("partial", Batcher(_SUITE_DIR), self._test, testdir=_SUITE_DIR)

    def _test(self, filename, basename):
        script = "partial_inline.isail" if self._inline else "partial.isail"
        step(
            f"timeout 10s '{self.sail}' -is {script} -iout {basename}.iresult {filename}"
        )
        step(f"diff {basename}.iresult {basename}.expect")
        if not args.keep_intermediate:
            step(f"rm {basename}.iresult")


@suite("exec.partial_inline", _SUITE_DIR)
class ExecPartialInlineTests(ExecPartialTests):
    _inline = True


@suite("exec.ocaml", _SUITE_DIR)
class ExecOcamlTests(SailTest):
    def run(self):
        self.banner("Testing OCaml")
        self.run_tests("OCaml", Batcher(_SUITE_DIR), self._test, testdir=_SUITE_DIR)

    def _test(self, filename, basename):
        step(
            f"'{self.sail}' --ocaml --ocaml-build-dir _sbuild_{basename} -o {basename}_ocaml {filename}"
        )
        step(
            f"dune exec --release {basename}_ocaml 1> ../{basename}.oresult",
            expected_status=1 if basename.startswith("fail") else 0,
            cwd=f"_sbuild_{basename}",
        )
        step(f"diff {basename}.oresult {basename}.expect")
        if not args.keep_intermediate:
            step(f"rm -rf _sbuild_{basename}")
            step(f"rm {basename}.oresult")


# Expected failures shared by the Lem-based targets (Lem via OCaml, and HOL4)
_lem_xfails = {
    "inc_tests.sail": "missing built-in functions for increasing vectors in Lem library",
    "read_write_ram.sail": "uses memory primitives not provided by default in Lem",
    "fail_exception.sail": "try-blocks around pure expressions not supported in Lem (and a little silly)",
    "loop_exception.sail": "try-blocks around pure expressions not supported in Lem (and a little silly)",
    "loop_termination.sail": "try-blocks around pure expressions not supported in Lem (and a little silly)",
    "real.sail": "print_real not available for Lem at present",
    "real_prop.sail": "print_real not available for Lem at present",
    "cycle_count_v2.sail": "cycle count not implemented in Lem",
    "constructor247.sail": "don't attempt to support so many constructors in lem -> ocaml builds",
    "constructor257.sail": "don't attempt to support so many constructors in lem -> ocaml builds",
    "either.sail": "Lem breaks because it has the same name as a library module",
    "poly_outcome.sail": "test doesn't meet Lem library's expectations for the concurrency interface",
    "outcome_impl_int.sail": "unsupported outcome",
    "outcome_impl_bool.sail": "unsupported outcome",
    "remove_e_assign_try.sail": "try-blocks around pure expressions not supported in Lem (and a little silly)",
    "try_leak.sail": "try-blocks around pure expressions",
    "assert_sc.sail": "assert second operand should be lazy",
}


@suite("exec.lem", _SUITE_DIR)
class ExecLemTests(SailTest):
    _mwords_opt = ""
    _mwords_xfails = {}

    def run(self):
        self.banner(f"Testing lem (options: '{self._mwords_opt}')")
        self.run_tests(
            "lem",
            Batcher(_SUITE_DIR),
            self._test,
            testdir=_SUITE_DIR,
            expected_failures={
                **_lem_xfails,
                **self._mwords_xfails
            },
        )

    def _test(self, filename, basename):
        step(
            f"'{self.sail}' -lem {self._mwords_opt} -lem_lib Undefined_override -o {basename} {filename}"
        )
        step(f"mkdir -p _lbuild_{basename}")
        step(f"mv {basename}.lem {basename}_types.lem _lbuild_{basename}")
        step(f"rm {basename.capitalize()}_lemmas.thy")
        step(f"cp lbuild/* _lbuild_{basename}")
        os.chdir(f"_lbuild_{basename}")
        step(
            f"../mk_lem_ocaml_main.sh {basename} {basename.capitalize()} {self.sail_dir}"
        )
        step("lem -lib .. -ocaml *.lem")
        step("ocamlbuild -use-ocamlfind main.native")
        step(
            f"./main.native 1> {basename}.lresult 2> {basename}.lerr",
            expected_status=1 if basename.startswith("fail") else 0,
        )
        step(f"diff ../{basename}.expect {basename}.lresult")
        if os.path.exists(f"../{basename}.err_expect"):
            step(f"diff {basename}.lerr ../{basename}.err_expect")
        os.chdir("..")
        if not args.keep_intermediate:
            step(f"rm -r _lbuild_{basename}")


@suite("exec.lem_mwords", _SUITE_DIR)
class ExecLemMwordsTests(ExecLemTests):
    _mwords_opt = "--auto-mono --lem-mwords"
    _mwords_xfails = {
        "config_abstract_bool.sail": "need to propagate config value further",
        "constrained_args.sail": "outside of --auto-mono's scope (error message could be better, though)",
        "ctz.sail": "need to propagate type abbrev information further",
        "exists_tuple_order.sail": "--auto-mono does not case split in tuples",
        "exists_union_order.sail": "--auto-mono and tuples; presents an internal error we should fix, but unlikely to be a problem",
        "get_slice_int.sail": "need to inline function (or at least propagate the value in the types) to obtain bitvector size",
        "hex_bits_backwards.sail": "function with unknown bitvector size; --auto-mono ought to complain",
        "lib_hex_bits_signed.sail": "function with unknown bitvector size; --auto-mono ought to complain",
        "int128_range.sail": "--auto-mono does not handle a struct with constant range bounds",
        "issue136.sail": "bug: complains about false dependency on recursive call",
        "issue429.sail": "need datatype cast after size test",
        "mini_builtins.sail": "unsupported zero-length bitvector",
        "nexp_simp_euclidian.sail": "type abbrev issue",
        "outcome_impl.sail": "outside of monomorphisation's scope (but gives poor error message)",
        "small_slice.sail": "need to inline function (or at least propagate the value in the types) to obtain bitvector size",
        "test_mono_rewrites.sail": "the tests are outside scope of monomorphisation (would need to be inlined)",
        "tuple_tuple_lexp.sail": "BUG: letbind_effects has name capturing problems",
        "type_fns.sail": "type information propagation required",
        "type_if_bits.sail": "horrible example, check again after fixing other type-level size information issues",
        "vector_example.sail": "currently outside scope of monomorphisation",
        "zero_length_bv.sail": "zero length bitvectors not supported by Lem",
    }


# NB: this is a little sketchy at the moment; in particular, failures might not
# terminate except by running out of memory
@suite("exec.hol4", _SUITE_DIR)
class ExecHol4Tests(SailTest):
    def run(self):
        self.banner("Testing hol4")
        self.run_tests(
            "hol4",
            Batcher(_SUITE_DIR),
            self._test,
            testdir=_SUITE_DIR,
            expected_failures=_lem_xfails,
        )

    def _test(self, filename, basename):
        step(f"'{self.sail}' -lem -lem_lib Undefined_override -o {basename} {filename}")
        step(f"mkdir -p _holbuild_{basename}")
        step(f"mv {basename}.lem {basename}_types.lem _holbuild_{basename}")
        step(f"rm {basename.capitalize()}_lemmas.thy")
        step(f"./mk_lem_hol.sh {basename} {self.sail_dir}")
        os.chdir(f"_holbuild_{basename}")
        step(f"lem -lib {self.sail_dir}/lib/hol -hol *.lem")
        step("LEM_DIR=$(opam var lem:share) Holmake")
        step(
            "LEM_DIR=$(opam var lem:share) hol run main.sml",
            expected_status=1 if basename.startswith("fail") else 0,
        )
        os.chdir("..")
        if not args.keep_intermediate:
            step(f"rm -r _holbuild_{basename}")


@suite("exec.rocq", _SUITE_DIR)
class ExecRocqTests(SailTest):
    def run(self):
        self.banner("Testing rocq")
        self.run_tests(
            "rocq",
            Batcher(_SUITE_DIR),
            self._test,
            testdir=_SUITE_DIR,
            expected_failures={
                "inc_tests.sail": "missing built-in functions for increasing vectors in Coq library",
                "negative_shifts.sail": "coq-sail does not shift the other way for a negative amount, and its set_slice_int is wrong",
                "read_write_ram.sail": "uses memory primitives not provided by default in Coq",
                "fail_exception.sail": "test harness can't produce expected output for uncaught exception",
                "loop_exception.sail": "Loop requiring termination measure with a register read",
                "outcome_impl.sail": "test doesn't meet Coq backend's expectations for the concurrency interface",
                "outcome_impl_int.sail": "test doesn't meet Coq backend's expectations for the concurrency interface",
                "outcome_impl_bool.sail": "test doesn't meet Coq backend's expectations for the concurrency interface",
                "poly_outcome.sail": "test doesn't meet Coq library's expectations for the concurrency interface",
                "poly_mapping.sail": "test requires non-standard hex built-ins",
                "real.sail": "print_real not available for Coq at present",
                "real_prop.sail": "random_real not available for Coq at present",
                "newtype.sail": "Type definition with a parameter that should be merged, inferred, or made explicit",
                "simple_while.sail": "Loop without termination measure",
                "simple_while2.sail": "Loop without termination measure",
                "simple_while3.sail": "Loop without termination measure",
                "tuple_tuple_lexp.sail": "Nested tuple L-expressions",
                "recursive_register.sail": "Test with non-trivial recursion",
                "repeat_loop.sail": "Loop without termination measure",
                "assert_sc.sail": "short-circuiting assert second argument",
            },
        )

    def _test(self, filename, basename):
        step(
            f"'{self.sail}' --rocq --rocq-record-update -D PRINT_EFFECTS"
            f" --splice rocq-print.splice --undefined-gen -o {basename} {filename}"
        )
        step(f"mkdir -p _rocqbuild_{basename}")
        step(f"mv {basename}.v _rocqbuild_{basename}")
        step(f"mv {basename}_types.v _rocqbuild_{basename}")
        step(f"./mk_rocq_main.sh {basename} {basename.capitalize()}")
        os.chdir(f"_rocqbuild_{basename}")
        step(f"coqc {basename}_types.v")
        step(f"coqc {basename}.v")
        step(
            f"coqtop -require-import {basename}_types -require-import {basename}"
            f" -l main.v -batch | tee /dev/stderr | grep -q OK",
            expected_status=1 if basename.startswith("fail") else 0,
        )
        filter_command = "ocaml ../rocq_output_filter.ml < "
        step(f"{filter_command} output.out | diff - ../{basename}.expect")
        if os.path.exists(f"../{basename}.err_expect"):
            step(f"{filter_command} error.out | diff - ../{basename}.err_expect")
        os.chdir("..")
        if not args.keep_intermediate:
            step(f"rm -r _rocqbuild_{basename}")
