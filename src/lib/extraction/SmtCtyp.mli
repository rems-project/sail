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

val styp_rect : 'a1 -> 'a1 -> 'a1 -> 'a1 -> styp -> 'a1

val styp_rec : 'a1 -> 'a1 -> 'a1 -> 'a1 -> styp -> 'a1

type ctyp =
| CT_lint
| CT_fint of Big_int_Z.big_int
| CT_constant of Big_int_Z.big_int
| CT_lbits
| CT_sbits of Big_int_Z.big_int
| CT_fbits of Big_int_Z.big_int
| CT_bool

val ctyp_rect :
  'a1 -> (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 ->
  (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 -> ctyp ->
  'a1

val ctyp_rec :
  'a1 -> (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 ->
  (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 -> ctyp ->
  'a1

type config = { cfg_lint_width : Big_int_Z.big_int;
                cfg_lbits_width : Big_int_Z.big_int }

val cfg_lint_width : config -> Big_int_Z.big_int

val cfg_lbits_width : config -> Big_int_Z.big_int

val is_bits : ctyp -> bool

val in_signed_range_b : Big_int_Z.big_int -> Big_int_Z.big_int -> bool

val signed_width : Big_int_Z.big_int -> Big_int_Z.big_int

val ctyp_sort : config -> ctyp -> sort
