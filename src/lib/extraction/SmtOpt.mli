[@@@warning "-a"]
open BinInt
open BinNat
open ListDef
open SmtExp
open SmtGen
open Definitions

val is_ones : Big_int_Z.big_int -> bv -> bool

val covers :
  Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool

val step : exp -> exp

val closed : exp -> bool

val small_shifts : exp -> bool

val fold : exp -> exp

val steps : Big_int_Z.big_int -> exp -> exp

val opt : exp -> exp

val optimize : generator -> generator
