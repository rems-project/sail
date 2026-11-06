[@@@warning "-a"]
open Ast
open Datatypes
open SmtCtyp
open SmtExp

type 'a result =
| Ok of 'a
| Error of string

(** val result_rect : ('a1 -> 'a2) -> (string -> 'a2) -> 'a1 result -> 'a2 **)

let result_rect f f0 = function
| Ok a -> f a
| Error msg -> f0 msg

(** val result_rec : ('a1 -> 'a2) -> (string -> 'a2) -> 'a1 result -> 'a2 **)

let result_rec f f0 = function
| Ok a -> f a
| Error msg -> f0 msg

type 'a gen = ('a * exp list) result

(** val ret : 'a1 -> 'a1 gen **)

let ret x =
  Ok (x, [])

(** val fail : string -> 'a1 gen **)

let fail msg =
  Error msg

(** val check : exp -> unit gen **)

let check c =
  Ok ((), (c :: []))

(** val bind : 'a1 gen -> ('a1 -> 'a2 gen) -> 'a2 gen **)

let bind m f =
  match m with
  | Ok a ->
    let (x, cs1) = a in
    (match f x with
     | Ok a0 -> let (y, cs2) = a0 in Ok (y, (app cs1 cs2))
     | Error msg -> Error msg)
  | Error msg -> Error msg

type prim = { prim_name : string; prim_args : styp list; prim_ret : styp;
              prim_sem : (value list -> value option) }

(** val prim_name : prim -> string **)

let prim_name p =
  p.prim_name

(** val prim_args : prim -> styp list **)

let prim_args p =
  p.prim_args

(** val prim_ret : prim -> styp **)

let prim_ret p =
  p.prim_ret

(** val prim_sem : prim -> value list -> value option **)

let prim_sem p =
  p.prim_sem

type generator = config -> ctyp list -> ctyp -> exp list -> exp gen
