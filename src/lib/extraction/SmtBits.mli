[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open SmtInt
open SmtResize
open SmtView

val bits2_body : binop -> Big_int_Z.big_int -> exp -> exp -> exp

val gen_bits2 : binop -> generator

val bits1_body : unop -> Big_int_Z.big_int -> exp -> exp

val gen_bits1 : unop -> generator

val gen_and_bits : generator

val gen_or_bits : generator

val gen_xor_bits : generator

val gen_add_bits : generator

val gen_sub_bits : generator

val gen_not_bits : generator

val bits_int_body :
  binop -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp

val gen_bits_int : binop -> generator

val gen_add_bits_int : generator

val gen_sub_bits_int : generator

val eq_result : bool -> exp -> exp

val sbv_eq : exp -> exp -> exp

val gen_eq_bits_gen : bool -> generator

val gen_eq_bits : generator

val gen_neq_bits : generator

val gen_length : generator
