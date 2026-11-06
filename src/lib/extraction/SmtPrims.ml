[@@@warning "-a"]
open SmtCtyp
open SmtExp
open SmtGen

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
