import os
import sys


from sailtest import *

_SUITE_DIR = os.path.join(TEST_DIR, "sv")
_EXEC_DIR = os.path.join(_SUITE_DIR, "..", "exec")

skip_tests = {
    "all_even_vector_length",  # loops
    "for_shadow",  # loops
    "loop_exception",  # loops
    "loop_termination",  # loops
    "read_write_ram",  # memory
    "real",  # reals
    "real_prop",  # reals
    "split",  # loops
    "vector_example",  # loops
    "nexp_simp_euclidian",  # division
    "concurrency_interface",  # memory
    "ediv_from_tdiv",  # loops
    "lib_hex_bits_signed",  # verilator bug (in CI, works with latest)
    "hex_bits_backwards",  # verilator bug (in CI, works with latest)
    "lib_dec_bits",  # todo
    "config_vec_list",  # unknown length vectors
    "simple_while",  # loops
    "simple_while2",  # loops
    "simple_while3",  # loops
    "repeat_loop",  # loops
    "concurrency_interface_v2",
    "concurrency_interface_v2_var",
    "cycle_count_v2",
    "mini_builtins",  # unsupported builtins
    "test_mono_rewrites",  # verilator bug (in CI, works with latest)
    "const_prop_mut_rec",  # loops
    "register_tuples",
    "top_let_bind",
    "variant_general",  # verilator: wrong element type for a queue of bitvectors
    "variant_register_field",  # a register reference in a union is used before its declaration
    "extend_sbits",  # unsupported builtins
    "bits_int_add",  # bits plus integer is not truncated to a variable length
}


@suite("sv", _SUITE_DIR)
class SvTests(SailTest):
    def run(self):
        opts = ""
        self.banner(f"Testing SystemVerilog with options: {opts}")
        self.run_tests(
            "SystemVerilog",
            Batcher(_EXEC_DIR),
            self._make_test(opts, just_check=False),
            testdir=_SUITE_DIR,
            skip_set=skip_tests,
        )

        opts = "--sv-no-strings"
        self.banner(f"Testing SystemVerilog (nostrings) with options: {opts}")
        self.run_tests(
            "SystemVerilog (nostrings)",
            Batcher(_EXEC_DIR),
            self._make_test(f" {opts}", just_check=True),
            testdir=_SUITE_DIR,
            skip_set=skip_tests,
        )

    def _make_test(self, opts, just_check):
        def fn(filename, basename):
            step(f"rm -rf {basename}_obj_dir")
            if basename.startswith("fail") or just_check:
                step(
                    f"'{self.sail}' --no-warn --sv ../exec/{filename} -o {basename}"
                    f" --sv-verilate compile{opts} --sv-verilate-jobs 1 > {basename}.out"
                )
            else:
                step(
                    f"'{self.sail}' --no-warn --sv ../exec/{filename} -o {basename}"
                    f" --sv-verilate run{opts} --sv-verilate-jobs 1 > {basename}.out"
                )
                step(
                    f"awk '/SAIL START/{{flag=1;next}}/SAIL END/{{flag=0}}flag'"
                    f" {basename}.out > {basename}.result"
                )
                step(f"diff ../exec/{basename}.expect {basename}.result")

        return fn
