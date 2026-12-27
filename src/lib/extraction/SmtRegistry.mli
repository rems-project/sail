[@@@warning "-a"]
open List0
open SmtBits
open SmtConv
open SmtCtyp
open SmtExp
open SmtExtend
open SmtGen
open SmtIndex
open SmtInt
open SmtOpt
open SmtShift

val gen_eq_bool : generator

type entry = { entry_name : string; entry_gen : generator }

val entry_name : entry -> string

val entry_gen : entry -> generator

val mk_entry : string -> generator -> entry

val registry : entry list

val lookup : string -> generator option
