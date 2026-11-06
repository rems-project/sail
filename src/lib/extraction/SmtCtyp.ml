[@@@warning "-a"]
open BinInt
open BinNat
open SmtExp
open Definitions

type styp =
| ST_int
| ST_bits
| ST_bit
| ST_bool

(** val styp_rect : 'a1 -> 'a1 -> 'a1 -> 'a1 -> styp -> 'a1 **)

let styp_rect f f0 f1 f2 = function
| ST_int -> f
| ST_bits -> f0
| ST_bit -> f1
| ST_bool -> f2

(** val styp_rec : 'a1 -> 'a1 -> 'a1 -> 'a1 -> styp -> 'a1 **)

let styp_rec f f0 f1 f2 = function
| ST_int -> f
| ST_bits -> f0
| ST_bit -> f1
| ST_bool -> f2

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

(** val in_signed_range_b : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

let in_signed_range_b n i =
  (&&) (Z.leb (Z.opp (bv_half_modulus n)) i) (Z.ltb i (bv_half_modulus n))

(** val signed_width : Big_int_Z.big_int -> Big_int_Z.big_int **)

let signed_width c =
  N.add (N.size (Z.abs_N c)) Big_int_Z.unit_big_int

(** val ctyp_sort : config -> ctyp -> sort **)

let ctyp_sort cfg = function
| CT_lint -> SBitVec cfg.cfg_lint_width
| CT_fint n -> SBitVec n
| CT_constant c -> SBitVec (signed_width c)
| CT_lbits -> SSbv cfg.cfg_lbits_width
| CT_sbits n -> SSbv n
| CT_fbits n -> SBitVec n
| CT_bool -> SBool
