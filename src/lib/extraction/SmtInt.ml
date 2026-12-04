[@@@warning "-a"]
open BinInt
open BinNat
open PrimInt
open SmtCtyp
open SmtExp
open SmtGen
open SmtResize

(** val cast_int : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp **)

let cast_int m n e =
  if N.eqb m n
  then e
  else if N.ltb m n
       then SignExtend (n, (N.sub n m), e)
       else if N.eqb n Big_int_Z.zero_big_int
            then lit Big_int_Z.zero_big_int Big_int_Z.zero_big_int
            else Extract ((N.sub n Big_int_Z.unit_big_int),
                   Big_int_Z.zero_big_int, m, e)

(** val gen_int2 :
    (Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int) ->
    (Big_int_Z.big_int -> exp -> exp -> exp) -> (Big_int_Z.big_int ->
    Big_int_Z.big_int -> Big_int_Z.big_int) -> bool -> generator **)

let gen_int2 f op wfn ring cfg cts rt es =
  match cts with
  | [] -> fail "gen_int2"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_int2"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_int2"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_int2"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match int_width cfg ct1 with
                    | Some m1 ->
                      (match int_width cfg ct2 with
                       | Some m2 ->
                         (match ct1 with
                          | CT_constant c1 ->
                            (match ct2 with
                             | CT_constant c2 ->
                               let r = f c1 c2 in
                               resize cfg (CT_constant r) rt
                                 (lit (signed_width r) r)
                             | _ ->
                               (match rt with
                                | CT_fint n ->
                                  if ring
                                  then ret
                                         (op n (cast_int m1 n e1)
                                           (cast_int m2 n e2))
                                  else let w = wfn m1 m2 in
                                       resize cfg (CT_fint w) rt
                                         (op w (cast_int m1 w e1)
                                           (cast_int m2 w e2))
                                | _ ->
                                  let w = wfn m1 m2 in
                                  resize cfg (CT_fint w) rt
                                    (op w (cast_int m1 w e1)
                                      (cast_int m2 w e2))))
                          | _ ->
                            (match rt with
                             | CT_fint n ->
                               if ring
                               then ret
                                      (op n (cast_int m1 n e1)
                                        (cast_int m2 n e2))
                               else let w = wfn m1 m2 in
                                    resize cfg (CT_fint w) rt
                                      (op w (cast_int m1 w e1)
                                        (cast_int m2 w e2))
                             | _ ->
                               let w = wfn m1 m2 in
                               resize cfg (CT_fint w) rt
                                 (op w (cast_int m1 w e1) (cast_int m2 w e2))))
                       | None -> fail "gen_int2")
                    | None -> fail "gen_int2")
                 | _ :: _ -> fail "gen_int2")))
        | _ :: _ -> fail "gen_int2"))

(** val gen_int1 :
    (Big_int_Z.big_int -> Big_int_Z.big_int) -> (Big_int_Z.big_int -> exp ->
    exp) -> (Big_int_Z.big_int -> Big_int_Z.big_int) -> bool -> generator **)

let gen_int1 f op wfn ring cfg cts rt es =
  match cts with
  | [] -> fail "gen_int1"
  | ct1 :: l ->
    (match l with
     | [] ->
       (match es with
        | [] -> fail "gen_int1"
        | e1 :: l0 ->
          (match l0 with
           | [] ->
             (match int_width cfg ct1 with
              | Some m ->
                (match ct1 with
                 | CT_constant c ->
                   let r = f c in
                   resize cfg (CT_constant r) rt (lit (signed_width r) r)
                 | _ ->
                   (match rt with
                    | CT_fint n ->
                      if ring
                      then ret (op n (cast_int m n e1))
                      else let w = wfn m in
                           resize cfg (CT_fint w) rt (op w (cast_int m w e1))
                    | _ ->
                      let w = wfn m in
                      resize cfg (CT_fint w) rt (op w (cast_int m w e1))))
              | None -> fail "gen_int1")
           | _ :: _ -> fail "gen_int1"))
     | _ :: _ -> fail "gen_int1")

(** val gen_int_cmp :
    (Big_int_Z.big_int -> Big_int_Z.big_int -> bool) -> (exp -> exp -> exp)
    -> generator **)

let gen_int_cmp f op cfg cts _ es =
  match cts with
  | [] -> fail "gen_int_cmp"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_int_cmp"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_int_cmp"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_int_cmp"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match int_width cfg ct1 with
                    | Some m1 ->
                      (match int_width cfg ct2 with
                       | Some m2 ->
                         (match ct1 with
                          | CT_constant c1 ->
                            (match ct2 with
                             | CT_constant c2 -> ret (Bool_lit (f c1 c2))
                             | _ ->
                               let w = N.max m1 m2 in
                               ret (op (cast_int m1 w e1) (cast_int m2 w e2)))
                          | _ ->
                            let w = N.max m1 m2 in
                            ret (op (cast_int m1 w e1) (cast_int m2 w e2)))
                       | None -> fail "gen_int_cmp")
                    | None -> fail "gen_int_cmp")
                 | _ :: _ -> fail "gen_int_cmp")))
        | _ :: _ -> fail "gen_int_cmp"))

(** val gen_add_int : generator **)

let gen_add_int =
  gen_int2 Z.add (fun _ x x0 -> Binop (Bvadd, x, x0)) (fun m1 m2 ->
    N.add (N.max m1 m2) Big_int_Z.unit_big_int) true

(** val gen_sub_int : generator **)

let gen_sub_int =
  gen_int2 Z.sub (fun _ x x0 -> Binop (Bvsub, x, x0)) (fun m1 m2 ->
    N.add (N.max m1 m2) Big_int_Z.unit_big_int) true

(** val gen_neg_int : generator **)

let gen_neg_int =
  gen_int1 Z.opp (fun _ x -> Unop (Bvneg, x)) (fun m ->
    N.add m Big_int_Z.unit_big_int) true

(** val gen_eq_int : generator **)

let gen_eq_int =
  gen_int_cmp Z.eqb (fun x x0 -> Eq (x, x0))

(** val gen_lt : generator **)

let gen_lt =
  gen_int_cmp Z.ltb (fun x x0 -> Cmp (Bvslt, x, x0))

(** val gen_lteq : generator **)

let gen_lteq =
  gen_int_cmp Z.leb (fun x x0 -> Cmp (Bvsle, x, x0))

(** val gen_gt : generator **)

let gen_gt =
  gen_int_cmp Z.gtb (fun e1 e2 -> Cmp (Bvslt, e2, e1))

(** val gen_gteq : generator **)

let gen_gteq =
  gen_int_cmp Z.geb (fun e1 e2 -> Cmp (Bvsle, e2, e1))

(** val abs_op : Big_int_Z.big_int -> exp -> exp **)

let abs_op w e =
  Ite ((Cmp (Bvslt, e, (lit w Big_int_Z.zero_big_int))), (Unop (Bvneg, e)), e)

(** val max_op : Big_int_Z.big_int -> exp -> exp -> exp **)

let max_op _ e1 e2 =
  Ite ((Cmp (Bvslt, e1, e2)), e2, e1)

(** val min_op : Big_int_Z.big_int -> exp -> exp -> exp **)

let min_op _ e1 e2 =
  Ite ((Cmp (Bvslt, e1, e2)), e1, e2)

(** val sub_nat_op : Big_int_Z.big_int -> exp -> exp -> exp **)

let sub_nat_op w e1 e2 =
  Ite ((Cmp (Bvslt, e2, e1)), (Binop (Bvsub, e1, e2)),
    (lit w Big_int_Z.zero_big_int))

(** val gen_mult_int : generator **)

let gen_mult_int =
  gen_int2 Z.mul (fun _ x x0 -> Binop (Bvmul, x, x0)) N.add true

(** val gen_abs_int : generator **)

let gen_abs_int =
  gen_int1 Z.abs abs_op (fun m -> N.add m Big_int_Z.unit_big_int) false

(** val gen_max_int : generator **)

let gen_max_int =
  gen_int2 max_int max_op N.max false

(** val gen_min_int : generator **)

let gen_min_int =
  gen_int2 min_int min_op N.max false

(** val gen_sub_nat : generator **)

let gen_sub_nat =
  gen_int2 sub_nat sub_nat_op (fun m1 m2 ->
    N.add (N.max m1 m2) Big_int_Z.unit_big_int) false

(** val tdiv_op : Big_int_Z.big_int -> exp -> exp -> exp **)

let tdiv_op w e1 e2 =
  Ite ((Eq (e2, (lit w Big_int_Z.zero_big_int))),
    (lit w Big_int_Z.zero_big_int), (Binop (Bvsdiv, e1, e2)))

(** val tmod_op : Big_int_Z.big_int -> exp -> exp -> exp **)

let tmod_op _ e1 e2 =
  Binop (Bvsrem, e1, e2)

(** val ediv_op : Big_int_Z.big_int -> exp -> exp -> exp **)

let ediv_op w e1 e2 =
  let q = Binop (Bvsdiv, e1, e2) in
  let r = Binop (Bvsrem, e1, e2) in
  Ite ((Eq (e2, (lit w Big_int_Z.zero_big_int))),
  (lit w Big_int_Z.zero_big_int), (Ite ((Cmp (Bvslt, r,
  (lit w Big_int_Z.zero_big_int))), (Ite ((Cmp (Bvslt,
  (lit w Big_int_Z.zero_big_int), e2)), (Binop (Bvsub, q,
  (lit w Big_int_Z.unit_big_int))), (Binop (Bvadd, q,
  (lit w Big_int_Z.unit_big_int))))), q)))

(** val emod_op : Big_int_Z.big_int -> exp -> exp -> exp **)

let emod_op w e1 e2 =
  let r = Binop (Bvsrem, e1, e2) in
  Ite ((Cmp (Bvslt, r, (lit w Big_int_Z.zero_big_int))), (Ite ((Cmp (Bvslt,
  e2, (lit w Big_int_Z.zero_big_int))), (Binop (Bvsub, r, e2)), (Binop
  (Bvadd, r, e2)))), r)

(** val gen_tdiv_int : generator **)

let gen_tdiv_int =
  gen_int2 tdiv_int tdiv_op (fun m1 m2 ->
    N.add (N.max m1 m2) Big_int_Z.unit_big_int) false

(** val gen_tmod_int : generator **)

let gen_tmod_int =
  gen_int2 tmod_int tmod_op N.max false

(** val gen_ediv_int : generator **)

let gen_ediv_int =
  gen_int2 ediv_int ediv_op (fun m1 m2 ->
    N.add (N.max m1 m2) Big_int_Z.unit_big_int) false

(** val gen_emod_int : generator **)

let gen_emod_int =
  gen_int2 emod_int emod_op N.max false

(** val clamp :
    Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp **)

let clamp m e b k =
  let j = N.max m (signed_width b) in
  Ite ((Cmp (Bvsle, (lit j b), (cast_int m j e))), (lit k b),
  (cast_int m k e))

(** val shl_core :
    Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp -> Big_int_Z.big_int
    -> exp **)

let shl_core m1 e1 m2 e2 n =
  let k = N.add (N.add m1 n) Big_int_Z.unit_big_int in
  Binop (Bvshl, (cast_int m1 k e1), (clamp m2 e2 (Z.of_N n) k))

(** val shr_core :
    Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp -> exp **)

let shr_core m1 e1 m2 e2 =
  let k = N.add m1 Big_int_Z.unit_big_int in
  Binop (Bvashr, (cast_int m1 k e1), (clamp m2 e2 (Z.of_N m1) k))

(** val gen_shl_int : generator **)

let gen_shl_int cfg cts rt es =
  match cts with
  | [] -> fail "gen_shl_int"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_shl_int"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_shl_int"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_shl_int"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match int_width cfg ct1 with
                    | Some m1 ->
                      (match int_width cfg ct2 with
                       | Some m2 ->
                         (match int_width cfg rt with
                          | Some n ->
                            (match ct1 with
                             | CT_constant c1 ->
                               (match ct2 with
                                | CT_constant c2 ->
                                  let r = Z.shiftl c1 c2 in
                                  resize cfg (CT_constant r) rt
                                    (lit (signed_width r) r)
                                | _ ->
                                  resize cfg (CT_fint
                                    (N.add (N.add m1 n)
                                      Big_int_Z.unit_big_int))
                                    rt (shl_core m1 e1 m2 e2 n))
                             | _ ->
                               resize cfg (CT_fint
                                 (N.add (N.add m1 n) Big_int_Z.unit_big_int))
                                 rt (shl_core m1 e1 m2 e2 n))
                          | None -> fail "gen_shl_int")
                       | None -> fail "gen_shl_int")
                    | None -> fail "gen_shl_int")
                 | _ :: _ -> fail "gen_shl_int")))
        | _ :: _ -> fail "gen_shl_int"))

(** val gen_shr_int : generator **)

let gen_shr_int cfg cts rt es =
  match cts with
  | [] -> fail "gen_shr_int"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_shr_int"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_shr_int"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_shr_int"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match int_width cfg ct1 with
                    | Some m1 ->
                      (match int_width cfg ct2 with
                       | Some m2 ->
                         (match ct1 with
                          | CT_constant c1 ->
                            (match ct2 with
                             | CT_constant c2 ->
                               let r = Z.shiftr c1 c2 in
                               resize cfg (CT_constant r) rt
                                 (lit (signed_width r) r)
                             | _ ->
                               resize cfg (CT_fint
                                 (N.add m1 Big_int_Z.unit_big_int)) rt
                                 (shr_core m1 e1 m2 e2))
                          | _ ->
                            resize cfg (CT_fint
                              (N.add m1 Big_int_Z.unit_big_int)) rt
                              (shr_core m1 e1 m2 e2))
                       | None -> fail "gen_shr_int")
                    | None -> fail "gen_shr_int")
                 | _ :: _ -> fail "gen_shr_int")))
        | _ :: _ -> fail "gen_shr_int"))

(** val pow2_body : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp **)

let pow2_body m1 e1 n =
  Ite ((Cmp (Bvslt, e1, (lit m1 Big_int_Z.zero_big_int))),
    (lit
      (N.add (N.add (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int) n)
        Big_int_Z.unit_big_int)
      Big_int_Z.zero_big_int),
    (shl_core (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
      (lit (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
        Big_int_Z.unit_big_int)
      m1 e1 n))

(** val gen_pow2 : generator **)

let gen_pow2 cfg cts rt es =
  match cts with
  | [] -> fail "gen_pow2"
  | ct1 :: l ->
    (match l with
     | [] ->
       (match es with
        | [] -> fail "gen_pow2"
        | e1 :: l0 ->
          (match l0 with
           | [] ->
             (match int_width cfg ct1 with
              | Some m1 ->
                (match int_width cfg rt with
                 | Some n ->
                   (match ct1 with
                    | CT_constant c ->
                      let r = pow2 c in
                      resize cfg (CT_constant r) rt (lit (signed_width r) r)
                    | _ ->
                      resize cfg (CT_fint
                        (N.add
                          (N.add (Big_int_Z.mult_int_big_int 2
                            Big_int_Z.unit_big_int) n)
                          Big_int_Z.unit_big_int))
                        rt (pow2_body m1 e1 n))
                 | None -> fail "gen_pow2")
              | None -> fail "gen_pow2")
           | _ :: _ -> fail "gen_pow2"))
     | _ :: _ -> fail "gen_pow2")
