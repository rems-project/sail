[@@@warning "-a"]
open BinInt
open SmtExp
open Definitions

type styp =
| ST_int
| ST_bits
| ST_bool

(** val styp_rect : 'a1 -> 'a1 -> 'a1 -> styp -> 'a1 **)

let styp_rect sT_int sT_bits sT_bool = function
| ST_int -> sT_int
| ST_bits -> sT_bits
| ST_bool -> sT_bool

(** val styp_rec : 'a1 -> 'a1 -> 'a1 -> styp -> 'a1 **)

let styp_rec sT_int sT_bits sT_bool = function
| ST_int -> sT_int
| ST_bits -> sT_bits
| ST_bool -> sT_bool

type ctyp =
| CT_fint of Big_int_Z.big_int
| CT_constant of Big_int_Z.big_int
| CT_sbits of Big_int_Z.big_int
| CT_fbits of Big_int_Z.big_int
| CT_bool

(** val ctyp_rect :
    (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) ->
    (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 -> ctyp
    -> 'a1 **)

let ctyp_rect cT_fint cT_constant cT_sbits cT_fbits cT_bool = function
| CT_fint n -> cT_fint n
| CT_constant c0 -> cT_constant c0
| CT_sbits n -> cT_sbits n
| CT_fbits n -> cT_fbits n
| CT_bool -> cT_bool

(** val ctyp_rec :
    (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) ->
    (Big_int_Z.big_int -> 'a1) -> (Big_int_Z.big_int -> 'a1) -> 'a1 -> ctyp
    -> 'a1 **)

let ctyp_rec cT_fint cT_constant cT_sbits cT_fbits cT_bool = function
| CT_fint n -> cT_fint n
| CT_constant c0 -> cT_constant c0
| CT_sbits n -> cT_sbits n
| CT_fbits n -> cT_fbits n
| CT_bool -> cT_bool

(** val is_bits : ctyp -> bool **)

let is_bits = function
| CT_sbits _ -> true
| CT_fbits _ -> true
| _ -> false

(** val in_signed_range_b : Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

let in_signed_range_b n i =
  (&&) (Z.leb (Z.opp (bv_half_modulus n)) i) (Z.ltb i (bv_half_modulus n))

(** val signed_width : Big_int_Z.big_int -> Big_int_Z.big_int **)

let signed_width c =
  required_width (Z.abs_N c)

(** val ctyp_sort : ctyp -> sort **)

let ctyp_sort = function
| CT_fint n -> SBitVec n
| CT_constant c -> SBitVec (signed_width c)
| CT_sbits n -> SSbv n
| CT_fbits n -> SBitVec n
| CT_bool -> SBool
