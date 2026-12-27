[@@@warning "-a"]
open BinInt
open BinNat
open Datatypes
open PrimInt
open SmtCtyp
open SmtExp
open SmtGen
open SmtResize

val cast_int : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp

val gen_int2 :
  (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int) ->
  (Big_int_Z.big_int -> exp -> exp -> exp) -> (Big_int_Z.big_int ->
  Big_int_Z.big_int -> Big_int_Z.big_int) -> bool -> generator

val gen_int1 :
  (Big_int_Z.big_int -> Big_int_Z.big_int) -> (Big_int_Z.big_int -> exp ->
  exp) -> (Big_int_Z.big_int -> Big_int_Z.big_int) -> bool -> generator

val gen_int_cmp :
  (Big_int_Z.big_int -> Big_int_Z.big_int -> bool) -> (exp -> exp -> exp) ->
  generator

val gen_add_int : generator

val gen_sub_int : generator

val gen_neg_int : generator

val gen_eq_int : generator

val gen_lt : generator

val gen_lteq : generator

val gen_gt : generator

val gen_gteq : generator

val abs_op : Big_int_Z.big_int -> exp -> exp

val max_op : Big_int_Z.big_int -> exp -> exp -> exp

val min_op : Big_int_Z.big_int -> exp -> exp -> exp

val sub_nat_op : Big_int_Z.big_int -> exp -> exp -> exp

val gen_mult_int : generator

val gen_abs_int : generator

val gen_max_int : generator

val gen_min_int : generator

val gen_sub_nat : generator

val tdiv_op : Big_int_Z.big_int -> exp -> exp -> exp

val tmod_op : Big_int_Z.big_int -> exp -> exp -> exp

val ediv_op : Big_int_Z.big_int -> exp -> exp -> exp

val emod_op : Big_int_Z.big_int -> exp -> exp -> exp

val gen_tdiv_int : generator

val gen_tmod_int : generator

val gen_ediv_int : generator

val gen_emod_int : generator

val clamp :
  Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp

val shl_core :
  Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp -> Big_int_Z.big_int
  -> exp

val shr_core : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp -> exp

val gen_shl_int : generator

val gen_shr_int : generator

val pow2_body : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp

val gen_pow2 : generator
