default Order dec
$include <prelude.sail>

// Test a scattered execute function where the argument type has a parameter

// For some backends, the execute function will be split up, and the correct types need to be
// provided for each new function.

scattered union instr ('operand : Type)
val execute : instr(bits(8)) -> unit
scattered function execute

union clause instr = Foo : ('operand, bool)
function clause execute Foo(v,b) = assert(b == (v == 0x00))

union clause instr = Bar : int
function clause execute Bar(i) = assert(i == 42)

end instr
end execute

function main() -> unit = {
  execute(Foo(0x00, true));
  execute(Foo(0x12, false));
  execute(Bar(42))
}