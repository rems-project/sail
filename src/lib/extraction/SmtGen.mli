[@@@warning "-a"]
open Ast
open Datatypes
open SmtCtyp
open SmtExp

type 'a result =
| Ok of 'a
| Error of string

val result_rect : ('a1 -> 'a2) -> (string -> 'a2) -> 'a1 result -> 'a2

val result_rec : ('a1 -> 'a2) -> (string -> 'a2) -> 'a1 result -> 'a2

type 'a gen = ('a * exp list) result

val ret : 'a1 -> 'a1 gen

val fail : string -> 'a1 gen

val check : exp -> unit gen

val bind : 'a1 gen -> ('a1 -> 'a2 gen) -> 'a2 gen

type prim = { prim_name : string; prim_args : styp list; prim_ret : styp;
              prim_sem : (value list -> value option) }

val prim_name : prim -> string

val prim_args : prim -> styp list

val prim_ret : prim -> styp

val prim_sem : prim -> value list -> value option

type generator = bool -> ctyp list -> ctyp -> exp list -> exp gen

val lift1 : (bool -> ctyp -> ctyp -> exp -> exp gen) -> generator

val lift2 :
  (bool -> ctyp -> ctyp -> ctyp -> exp -> exp -> exp gen) -> generator

val lift3 :
  (bool -> ctyp -> ctyp -> ctyp -> ctyp -> exp -> exp -> exp -> exp gen) ->
  generator

val lift4 :
  (bool -> ctyp -> ctyp -> ctyp -> ctyp -> ctyp -> exp -> exp -> exp -> exp
  -> exp gen) -> generator

val lift5 :
  (bool -> ctyp -> ctyp -> ctyp -> ctyp -> ctyp -> ctyp -> exp -> exp -> exp
  -> exp -> exp -> exp gen) -> generator
