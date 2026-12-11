// The C backend's try expression leaks its result: the variable holding it
// is copied out but never cleared (jib_compile.ml, AE_try). With a string
// result, the string's buffer leaks.
default Order dec
$include <prelude.sail>

union exception = { Bad : unit }

val f : unit -> string
function f() = "1"

val main : unit -> unit
function main() = {
  let x : string = try f() catch { Bad() => "0" };
  print_endline(x)
}
