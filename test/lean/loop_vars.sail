default Order dec

$include <prelude.sail>

// TODO: Consecutive loops where the first runs inside a derived context
// (created by `let 'k = ...`) should not reuse the same `loop_vars` name.
function consecutive_loops(n : nat) -> nat = {
  var acc : nat = 0;
  {
    let 'k = n;
    foreach (i from 0 to k) {
      acc = acc + i;
    };
  };
  foreach (j from 0 to n) {
    acc = acc + j;
  };
  acc
}
