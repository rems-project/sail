[@@@warning "-a"]

type ctyp =
| CT_lint
| CT_fint of Big_int_Z.big_int
| CT_constant of Big_int_Z.big_int
| CT_lbits
| CT_sbits of Big_int_Z.big_int
| CT_fbits of Big_int_Z.big_int
| CT_bool

(** val ctyp_rect :
    'a1 -> (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 ->
    (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 -> ctyp
    -> 'a1 **)

let ctyp_rect f f0 f1 f2 f3 f4 f5 = function
| CT_lint -> f
| CT_fint n -> f0 n
| CT_constant c0 -> f1 c0
| CT_lbits -> f2
| CT_sbits n -> f3 n
| CT_fbits n -> f4 n
| CT_bool -> f5

(** val ctyp_rec :
    'a1 -> (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 ->
    (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 -> ctyp
    -> 'a1 **)

let ctyp_rec f f0 f1 f2 f3 f4 f5 = function
| CT_lint -> f
| CT_fint n -> f0 n
| CT_constant c0 -> f1 c0
| CT_lbits -> f2
| CT_sbits n -> f3 n
| CT_fbits n -> f4 n
| CT_bool -> f5

type config = { cfg_lint_width : Big_int_Z.big_int;
                cfg_lbits_width : Big_int_Z.big_int }

(** val cfg_lint_width : config -> Big_int_Z.big_int **)

let cfg_lint_width c =
  c.cfg_lint_width

(** val cfg_lbits_width : config -> Big_int_Z.big_int **)

let cfg_lbits_width c =
  c.cfg_lbits_width

(** val is_bits : ctyp -> bool **)

let is_bits = function
| CT_lbits -> true
| CT_sbits _ -> true
| CT_fbits _ -> true
| _ -> false
