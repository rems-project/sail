default Order dec

$include <prelude.sail>

/* set_slice_int with negative, small and large starts (large enough to
   overflow, which must be flagged), and with a variable-width slice. */
$property
function prop(mb : bits(12), sb : bits(5), lb : bits(9), y : bits(4), a : bits(2)) -> bool = {
  let m = signed(mb);
  let s = signed(sb);
  let x = sail_zero_extend(y, 4 + unsigned(a));
  let M = sail_sign_extend(mb, 64);
  let X = sail_zero_extend(x, 64);
  let F = sail_shiftleft(0x0000000000000001, length(x)) - 1;
  let expected = signed((M & not_vec(sail_shiftleft(F, s))) | sail_shiftleft(X, s));
  let p1 = set_slice_int(length(x), m, s, x) == expected;
  let t = 12 + unsigned(lb);
  let fill = if m < 0 then 15 else 0;
  let p2 = set_slice_int(4, m, t, y) == m + (unsigned(y) - fill) * pow2(t);
  p1 & p2
}
