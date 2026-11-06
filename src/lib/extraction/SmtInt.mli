[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open SmtResize

val cast_int : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp

val gen_int2 :
  (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int) -> (exp ->
  exp -> exp) -> (Big_int_Z.big_int -> Big_int_Z.big_int ->
  Big_int_Z.big_int) -> bool -> generator

val gen_int1 :
  (Big_int_Z.big_int -> Big_int_Z.big_int) -> (exp -> exp) ->
  (Big_int_Z.big_int -> Big_int_Z.big_int) -> bool -> generator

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
