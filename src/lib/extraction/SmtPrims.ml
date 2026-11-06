[@@@warning "-a"]
open Ast
open PrimBits
open SmtCtyp
open SmtExp
open SmtGen

(** val eq_bool_prim : prim **)

let eq_bool_prim =
  { prim_name = "eq_bool"; prim_args = (ST_bool :: (ST_bool :: []));
    prim_ret = ST_bool; prim_sem = (fun vs ->
    match vs with
    | [] -> None
    | v :: l ->
      (match v with
       | V_bool x ->
         (match l with
          | [] -> None
          | v0 :: l0 ->
            (match v0 with
             | V_bool y ->
               (match l0 with
                | [] -> Some (V_bool (eq_bool x y))
                | _ :: _ -> None)
             | _ -> None))
       | _ -> None)) }

(** val gen_eq_bool : generator **)

let gen_eq_bool _ cts rt es =
  match cts with
  | [] -> fail "eq_bool"
  | c :: l ->
    (match c with
     | CT_bool ->
       (match l with
        | [] -> fail "eq_bool"
        | c0 :: l0 ->
          (match c0 with
           | CT_bool ->
             (match l0 with
              | [] ->
                (match rt with
                 | CT_bool ->
                   (match es with
                    | [] -> fail "eq_bool"
                    | e1 :: l1 ->
                      (match l1 with
                       | [] -> fail "eq_bool"
                       | e2 :: l2 ->
                         (match l2 with
                          | [] -> ret (Eq (e1, e2))
                          | _ :: _ -> fail "eq_bool")))
                 | _ -> fail "eq_bool")
              | _ :: _ -> fail "eq_bool")
           | _ -> fail "eq_bool"))
     | _ -> fail "eq_bool")
