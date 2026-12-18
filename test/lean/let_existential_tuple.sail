default Order dec

$include <prelude.sail>

val split_pair : forall 'n, 'n >= 2. int('n) -> {'w0 'w1, 'w0 > 0 & 'w1 > 0 & 'w0 + 'w1 == 'n. (int('w0), int('w1))}
function split_pair(n) = (1, n - 1)

val make_bits : forall 'w, 'w > 0. int('w) -> bits(8 * 'w)
function make_bits(w) = sail_zeros(8 * w)

// TODO: `w0 as int('w0)` and `w1 as int('w1)` inside a tuple let-pattern do not
// record kid-to-id renames in update_ctx_pat, so subsequent type annotations
// emit unbound `k_w0` and `k_w1` instead of `w0` and `w1`.
val test_split : forall 'n, 'n >= 2. (bool, int('n)) -> bits(8 * 'n)
function test_split(flag, n) = {
  let (w0 as int('w0), w1 as int('w1)) = split_pair(n);
  let b0 : bits(8 * 'w0) = if flag then return sail_zeros(8 * n) else make_bits(w0);
  let b1 : bits(8 * 'w1) = if flag then return sail_zeros(8 * n) else make_bits(w1);
  b1 @ b0
}

val main : unit -> unit
function main() = {
  let _ = test_split(false, 4);
  ()
}
