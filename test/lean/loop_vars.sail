default Order dec

$include <prelude.sail>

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
