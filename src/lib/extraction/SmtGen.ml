[@@@warning "-a"]
open Ast
open Datatypes
open SmtCtyp
open SmtExp

type 'a result =
| Ok of 'a
| Error of string

(** val result_rect : ('a1 -> 'a2) -> (string -> 'a2) -> 'a1 result -> 'a2 **)

let result_rect ok error = function
| Ok a -> ok a
| Error msg -> error msg

(** val result_rec : ('a1 -> 'a2) -> (string -> 'a2) -> 'a1 result -> 'a2 **)

let result_rec ok error = function
| Ok a -> ok a
| Error msg -> error msg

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

type generator = bool -> ctyp list -> ctyp -> exp list -> exp gen

(** val lift1 : (bool -> ctyp -> ctyp -> exp -> exp gen) -> generator **)

let lift1 g chk cts rt es =
  match cts with
  | [] -> fail "arity"
  | ct1 :: l ->
    (match l with
     | [] ->
       (match es with
        | [] -> fail "arity"
        | e1 :: l0 ->
          (match l0 with
           | [] -> g chk ct1 rt e1
           | _ :: _ -> fail "arity"))
     | _ :: _ -> fail "arity")

(** val lift2 :
    (bool -> ctyp -> ctyp -> ctyp -> exp -> exp -> exp gen) -> generator **)

let lift2 g chk cts rt es =
  match cts with
  | [] -> fail "arity"
  | ct1 :: l ->
    (match l with
     | [] -> fail "arity"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "arity"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "arity"
              | e2 :: l2 ->
                (match l2 with
                 | [] -> g chk ct1 ct2 rt e1 e2
                 | _ :: _ -> fail "arity")))
        | _ :: _ -> fail "arity"))

(** val lift3 :
    (bool -> ctyp -> ctyp -> ctyp -> ctyp -> exp -> exp -> exp -> exp gen) ->
    generator **)

let lift3 g chk cts rt es =
  match cts with
  | [] -> fail "arity"
  | ct1 :: l ->
    (match l with
     | [] -> fail "arity"
     | ct2 :: l0 ->
       (match l0 with
        | [] -> fail "arity"
        | ct3 :: l1 ->
          (match l1 with
           | [] ->
             (match es with
              | [] -> fail "arity"
              | e1 :: l2 ->
                (match l2 with
                 | [] -> fail "arity"
                 | e2 :: l3 ->
                   (match l3 with
                    | [] -> fail "arity"
                    | e3 :: l4 ->
                      (match l4 with
                       | [] -> g chk ct1 ct2 ct3 rt e1 e2 e3
                       | _ :: _ -> fail "arity"))))
           | _ :: _ -> fail "arity")))

(** val lift4 :
    (bool -> ctyp -> ctyp -> ctyp -> ctyp -> ctyp -> exp -> exp -> exp -> exp
    -> exp gen) -> generator **)

let lift4 g chk cts rt es =
  match cts with
  | [] -> fail "arity"
  | ct1 :: l ->
    (match l with
     | [] -> fail "arity"
     | ct2 :: l0 ->
       (match l0 with
        | [] -> fail "arity"
        | ct3 :: l1 ->
          (match l1 with
           | [] -> fail "arity"
           | ct4 :: l2 ->
             (match l2 with
              | [] ->
                (match es with
                 | [] -> fail "arity"
                 | e1 :: l3 ->
                   (match l3 with
                    | [] -> fail "arity"
                    | e2 :: l4 ->
                      (match l4 with
                       | [] -> fail "arity"
                       | e3 :: l5 ->
                         (match l5 with
                          | [] -> fail "arity"
                          | e4 :: l6 ->
                            (match l6 with
                             | [] -> g chk ct1 ct2 ct3 ct4 rt e1 e2 e3 e4
                             | _ :: _ -> fail "arity")))))
              | _ :: _ -> fail "arity"))))

(** val lift5 :
    (bool -> ctyp -> ctyp -> ctyp -> ctyp -> ctyp -> ctyp -> exp -> exp ->
    exp -> exp -> exp -> exp gen) -> generator **)

let lift5 g chk cts rt es =
  match cts with
  | [] -> fail "arity"
  | ct1 :: l ->
    (match l with
     | [] -> fail "arity"
     | ct2 :: l0 ->
       (match l0 with
        | [] -> fail "arity"
        | ct3 :: l1 ->
          (match l1 with
           | [] -> fail "arity"
           | ct4 :: l2 ->
             (match l2 with
              | [] -> fail "arity"
              | ct5 :: l3 ->
                (match l3 with
                 | [] ->
                   (match es with
                    | [] -> fail "arity"
                    | e1 :: l4 ->
                      (match l4 with
                       | [] -> fail "arity"
                       | e2 :: l5 ->
                         (match l5 with
                          | [] -> fail "arity"
                          | e3 :: l6 ->
                            (match l6 with
                             | [] -> fail "arity"
                             | e4 :: l7 ->
                               (match l7 with
                                | [] -> fail "arity"
                                | e5 :: l8 ->
                                  (match l8 with
                                   | [] ->
                                     g chk ct1 ct2 ct3 ct4 ct5 rt e1 e2 e3 e4
                                       e5
                                   | _ :: _ -> fail "arity"))))))
                 | _ :: _ -> fail "arity")))))
