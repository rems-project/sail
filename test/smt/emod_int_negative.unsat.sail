default Order dec
$include <prelude.sail>

$property
function prop(x : int) -> bool = if x == -1 then emod_int(x, 256) == 255 else true
