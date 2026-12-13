[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open SmtInt
open SmtResize
open SmtView

(** val bits2_body : binop -> Big_int_Z.big_int -> exp -> exp -> exp **)

let bits2_body op k v1 v2 =
  Sbv_mk ((Sbv_len v1), (Binop (Bvand, (Binop (op, (Sbv_contents v1),
    (Sbv_contents v2))), (mask k (Sbv_len v1)))))

(** val gen_bits2 : binop -> generator **)

let gen_bits2 op cfg cts rt es =
  match cts with
  | [] -> fail "gen_bits2"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_bits2"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_bits2"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_bits2"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match ct1 with
                    | CT_fbits n1 ->
                      (match ct2 with
                       | CT_fbits n2 ->
                         (match rt with
                          | CT_fbits n3 ->
                            if (&&) (N.eqb n1 n3) (N.eqb n2 n3)
                            then ret (Binop (op, e1, e2))
                            else ret (lit n3 Big_int_Z.zero_big_int)
                          | _ ->
                            (match bits_max cfg ct1 with
                             | Some k1 ->
                               (match bits_max cfg ct2 with
                                | Some k2 ->
                                  let k = N.max k1 k2 in
                                  bind (view cfg ct1 k e1) (fun v1 ->
                                    bind (view cfg ct2 k e2) (fun v2 ->
                                      project cfg k rt (bits2_body op k v1 v2)))
                                | None -> fail "gen_bits2")
                             | None -> fail "gen_bits2"))
                       | _ ->
                         (match bits_max cfg ct1 with
                          | Some k1 ->
                            (match bits_max cfg ct2 with
                             | Some k2 ->
                               let k = N.max k1 k2 in
                               bind (view cfg ct1 k e1) (fun v1 ->
                                 bind (view cfg ct2 k e2) (fun v2 ->
                                   project cfg k rt (bits2_body op k v1 v2)))
                             | None -> fail "gen_bits2")
                          | None -> fail "gen_bits2"))
                    | _ ->
                      (match bits_max cfg ct1 with
                       | Some k1 ->
                         (match bits_max cfg ct2 with
                          | Some k2 ->
                            let k = N.max k1 k2 in
                            bind (view cfg ct1 k e1) (fun v1 ->
                              bind (view cfg ct2 k e2) (fun v2 ->
                                project cfg k rt (bits2_body op k v1 v2)))
                          | None -> fail "gen_bits2")
                       | None -> fail "gen_bits2"))
                 | _ :: _ -> fail "gen_bits2")))
        | _ :: _ -> fail "gen_bits2"))

(** val bits1_body : unop -> Big_int_Z.big_int -> exp -> exp **)

let bits1_body op k v1 =
  Sbv_mk ((Sbv_len v1), (Binop (Bvand, (Unop (op, (Sbv_contents v1))),
    (mask k (Sbv_len v1)))))

(** val gen_bits1 : unop -> generator **)

let gen_bits1 op cfg cts rt es =
  match cts with
  | [] -> fail "gen_bits1"
  | ct1 :: l ->
    (match l with
     | [] ->
       (match es with
        | [] -> fail "gen_bits1"
        | e1 :: l0 ->
          (match l0 with
           | [] ->
             (match ct1 with
              | CT_fbits n1 ->
                (match rt with
                 | CT_fbits n3 ->
                   if N.eqb n1 n3
                   then ret (Unop (op, e1))
                   else ret (lit n3 Big_int_Z.zero_big_int)
                 | _ ->
                   (match bits_max cfg ct1 with
                    | Some k ->
                      bind (view cfg ct1 k e1) (fun v1 ->
                        project cfg k rt (bits1_body op k v1))
                    | None -> fail "gen_bits1"))
              | _ ->
                (match bits_max cfg ct1 with
                 | Some k ->
                   bind (view cfg ct1 k e1) (fun v1 ->
                     project cfg k rt (bits1_body op k v1))
                 | None -> fail "gen_bits1"))
           | _ :: _ -> fail "gen_bits1"))
     | _ :: _ -> fail "gen_bits1")

(** val gen_and_bits : generator **)

let gen_and_bits =
  gen_bits2 Bvand

(** val gen_or_bits : generator **)

let gen_or_bits =
  gen_bits2 Bvor

(** val gen_xor_bits : generator **)

let gen_xor_bits =
  gen_bits2 Bvxor

(** val gen_add_bits : generator **)

let gen_add_bits =
  gen_bits2 Bvadd

(** val gen_sub_bits : generator **)

let gen_sub_bits =
  gen_bits2 Bvsub

(** val gen_not_bits : generator **)

let gen_not_bits =
  gen_bits1 Bvnot

(** val bits_int_body :
    binop -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp **)

let bits_int_body op k m v1 e2 =
  Sbv_mk ((Sbv_len v1), (Binop (Bvand, (Binop (op, (Sbv_contents v1),
    (cast_int m k e2))), (mask k (Sbv_len v1)))))

(** val gen_bits_int : binop -> generator **)

let gen_bits_int op cfg cts rt es =
  match cts with
  | [] -> fail "gen_bits_int"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_bits_int"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_bits_int"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_bits_int"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match int_width cfg ct2 with
                    | Some m ->
                      (match ct1 with
                       | CT_fbits n1 ->
                         (match rt with
                          | CT_fbits n3 ->
                            if N.eqb n1 n3
                            then ret (Binop (op, e1, (cast_int m n1 e2)))
                            else ret (lit n3 Big_int_Z.zero_big_int)
                          | _ ->
                            (match bits_max cfg ct1 with
                             | Some k ->
                               bind (view cfg ct1 k e1) (fun v1 ->
                                 project cfg k rt (bits_int_body op k m v1 e2))
                             | None -> fail "gen_bits_int"))
                       | _ ->
                         (match bits_max cfg ct1 with
                          | Some k ->
                            bind (view cfg ct1 k e1) (fun v1 ->
                              project cfg k rt (bits_int_body op k m v1 e2))
                          | None -> fail "gen_bits_int"))
                    | None -> fail "gen_bits_int")
                 | _ :: _ -> fail "gen_bits_int")))
        | _ :: _ -> fail "gen_bits_int"))

(** val gen_add_bits_int : generator **)

let gen_add_bits_int =
  gen_bits_int Bvadd

(** val gen_sub_bits_int : generator **)

let gen_sub_bits_int =
  gen_bits_int Bvsub

(** val eq_result : bool -> exp -> exp **)

let eq_result neg e =
  if neg then Not e else e

(** val gen_eq_bits_gen : bool -> generator **)

let gen_eq_bits_gen neg cfg cts _ es =
  match cts with
  | [] -> fail "gen_eq_bits"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_eq_bits"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_eq_bits"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_eq_bits"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match ct1 with
                    | CT_fbits n1 ->
                      (match ct2 with
                       | CT_fbits n2 ->
                         if N.eqb n1 n2
                         then ret (eq_result neg (Eq (e1, e2)))
                         else ret (Bool_lit neg)
                       | _ ->
                         (match bits_max cfg ct1 with
                          | Some k1 ->
                            (match bits_max cfg ct2 with
                             | Some k2 ->
                               let k = N.max k1 k2 in
                               bind (view cfg ct1 k e1) (fun v1 ->
                                 bind (view cfg ct2 k e2) (fun v2 ->
                                   ret (eq_result neg (Eq (v1, v2)))))
                             | None -> fail "gen_eq_bits")
                          | None -> fail "gen_eq_bits"))
                    | _ ->
                      (match bits_max cfg ct1 with
                       | Some k1 ->
                         (match bits_max cfg ct2 with
                          | Some k2 ->
                            let k = N.max k1 k2 in
                            bind (view cfg ct1 k e1) (fun v1 ->
                              bind (view cfg ct2 k e2) (fun v2 ->
                                ret (eq_result neg (Eq (v1, v2)))))
                          | None -> fail "gen_eq_bits")
                       | None -> fail "gen_eq_bits"))
                 | _ :: _ -> fail "gen_eq_bits")))
        | _ :: _ -> fail "gen_eq_bits"))

(** val gen_eq_bits : generator **)

let gen_eq_bits =
  gen_eq_bits_gen false

(** val gen_neq_bits : generator **)

let gen_neq_bits =
  gen_eq_bits_gen true

(** val gen_length : generator **)

let gen_length cfg cts rt es =
  match cts with
  | [] -> fail "gen_length"
  | ct1 :: l ->
    (match l with
     | [] ->
       (match es with
        | [] -> fail "gen_length"
        | e1 :: l0 ->
          (match l0 with
           | [] ->
             (match ct1 with
              | CT_fbits n ->
                let r = Z.of_N n in
                resize cfg (CT_constant r) rt (lit (signed_width r) r)
              | _ ->
                (match bits_max cfg ct1 with
                 | Some k ->
                   bind (view cfg ct1 k e1) (fun v1 ->
                     resize cfg (CT_fint (required_width k)) rt (Sbv_len v1))
                 | None -> fail "gen_length"))
           | _ :: _ -> fail "gen_length"))
     | _ :: _ -> fail "gen_length")
