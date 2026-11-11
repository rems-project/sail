[@@@warning "-a"]
open BinInt
open BinNat
open PrimBits
open SmtCtyp
open SmtExp
open SmtGen
open SmtInt
open SmtResize
open SmtView
open Definitions

(** val int_len_result :
    config -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp ->
    exp gen **)

let int_len_result cfg rt k m elen c =
  bind (overflow_if (may_overflow rt) (Not (len_le m elen (Z.of_N k))))
    (fun _ -> project cfg k rt (Sbv_mk ((len_from_int m elen k), c)))

(** val rt_max : config -> ctyp -> Big_int_Z.big_int **)

let rt_max cfg rt =
  match bits_max cfg rt with
  | Some n -> n
  | None -> Big_int_Z.zero_big_int

(** val gen_ext :
    (Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp) ->
    (Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp) -> generator **)

let gen_ext fast body cfg cts rt es =
  match cts with
  | [] -> fail "gen_ext"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_ext"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_ext"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_ext"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match ct1 with
                    | CT_fbits a ->
                      (match rt with
                       | CT_fbits n -> ret (fast a e1 n)
                       | _ ->
                         (match bits_max cfg ct1 with
                          | Some kx ->
                            (match int_width cfg ct2 with
                             | Some m ->
                               let k = N.max kx (rt_max cfg rt) in
                               bind (view cfg ct1 k e1) (fun v ->
                                 int_len_result cfg rt k m e2 (body k v e2 m))
                             | None -> fail "gen_ext")
                          | None -> fail "gen_ext"))
                    | _ ->
                      (match bits_max cfg ct1 with
                       | Some kx ->
                         (match int_width cfg ct2 with
                          | Some m ->
                            let k = N.max kx (rt_max cfg rt) in
                            bind (view cfg ct1 k e1) (fun v ->
                              int_len_result cfg rt k m e2 (body k v e2 m))
                          | None -> fail "gen_ext")
                       | None -> fail "gen_ext"))
                 | _ :: _ -> fail "gen_ext")))
        | _ :: _ -> fail "gen_ext"))

(** val ze_fast : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp **)

let ze_fast a e n =
  ucast_int a n e

(** val ze_body :
    Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp **)

let ze_body _ v _ _ =
  Sbv_contents v

(** val gen_zero_extend : generator **)

let gen_zero_extend =
  gen_ext ze_fast ze_body

(** val truncate_body :
    Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp **)

let truncate_body k v elen m =
  Binop (Bvand, (Sbv_contents v), (mask k (len_from_int m elen k)))

(** val gen_truncate : generator **)

let gen_truncate =
  gen_ext ze_fast truncate_body

(** val se_fast : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp **)

let se_fast a e n =
  cast_int a n e

(** val se_top : Big_int_Z.big_int -> exp -> exp **)

let se_top k v =
  let l = Sbv_len v in
  Ite ((Eq (l, (lit (required_width k) Big_int_Z.zero_big_int))), (Bool_lit
  false), (Not (Cmp (Bvult, (Sbv_contents v), (Binop (Bvshl,
  (lit k Big_int_Z.unit_big_int),
  (ucast_int (required_width k) k (Binop (Bvsub, l,
    (lit (required_width k) Big_int_Z.unit_big_int))))))))))

(** val se_body :
    Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp **)

let se_body k v elen m =
  Binop (Bvadd, (Sbv_contents v), (Ite ((se_top k v), (Binop (Bvsub,
    (mask k (len_from_int m elen k)), (mask k (Sbv_len v)))),
    (lit k Big_int_Z.zero_big_int))))

(** val gen_sign_extend : generator **)

let gen_sign_extend =
  gen_ext se_fast se_body

(** val tlsb_fast : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp **)

let tlsb_fast a e n =
  if N.eqb n Big_int_Z.zero_big_int
  then lit Big_int_Z.zero_big_int Big_int_Z.zero_big_int
  else if N.leb n a
       then Extract ((N.sub a Big_int_Z.unit_big_int), (N.sub a n), a, e)
       else lit n Big_int_Z.zero_big_int

(** val tlsb_body :
    Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp **)

let tlsb_body k v elen m =
  Binop (Bvlshr, (Sbv_contents v),
    (ucast_int (required_width k) k (Binop (Bvsub, (Sbv_len v),
      (len_from_int m elen k)))))

(** val gen_truncateLSB : generator **)

let gen_truncateLSB =
  gen_ext tlsb_fast tlsb_body

(** val fill_body :
    bool -> Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp **)

let fill_body ones0 k e m =
  if ones0 then mask k (len_from_int m e k) else lit k Big_int_Z.zero_big_int

(** val gen_fill : bool -> generator **)

let gen_fill ones0 cfg cts rt es =
  match cts with
  | [] -> fail "gen_fill"
  | ct :: l ->
    (match l with
     | [] ->
       (match es with
        | [] -> fail "gen_fill"
        | e :: l0 ->
          (match l0 with
           | [] ->
             (match rt with
              | CT_fbits n ->
                ret
                  (lit n
                    (if ones0
                     then Big_int_Z.minus_big_int Big_int_Z.unit_big_int
                     else Big_int_Z.zero_big_int))
              | _ ->
                (match int_width cfg ct with
                 | Some m ->
                   (match bits_max cfg rt with
                    | Some k ->
                      int_len_result cfg rt k m e (fill_body ones0 k e m)
                    | None -> fail "gen_fill")
                 | None -> fail "gen_fill"))
           | _ :: _ -> fail "gen_fill"))
     | _ :: _ -> fail "gen_fill")

(** val fill_spec : bool -> Big_int_Z.big_int -> bvn **)

let fill_spec ones0 i =
  if ones0 then ones i else zeros i

(** val gen_zeros : generator **)

let gen_zeros =
  gen_fill false

(** val gen_ones : generator **)

let gen_ones =
  gen_fill true

(** val append_body : Big_int_Z.big_int -> exp -> exp -> exp **)

let append_body k v1 v2 =
  Sbv_mk ((Binop (Bvadd, (Sbv_len v1), (Sbv_len v2))), (Binop (Bvor, (Binop
    (Bvshl, (Sbv_contents v1),
    (ucast_int (required_width k) k (Sbv_len v2)))), (Sbv_contents v2))))

(** val gen_append : generator **)

let gen_append cfg cts rt es =
  match cts with
  | [] -> fail "gen_append"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_append"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_append"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_append"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match ct1 with
                    | CT_fbits a ->
                      (match ct2 with
                       | CT_fbits b ->
                         (match rt with
                          | CT_fbits n ->
                            if N.eqb (N.add a b) n
                            then ret (Concat (e1, e2))
                            else ret (lit n Big_int_Z.zero_big_int)
                          | _ ->
                            (match bits_max cfg ct1 with
                             | Some k1 ->
                               (match bits_max cfg ct2 with
                                | Some k2 ->
                                  let k = N.add k1 k2 in
                                  bind (view cfg ct1 k e1) (fun v1 ->
                                    bind (view cfg ct2 k e2) (fun v2 ->
                                      project cfg k rt (append_body k v1 v2)))
                                | None -> fail "gen_append")
                             | None -> fail "gen_append"))
                       | _ ->
                         (match bits_max cfg ct1 with
                          | Some k1 ->
                            (match bits_max cfg ct2 with
                             | Some k2 ->
                               let k = N.add k1 k2 in
                               bind (view cfg ct1 k e1) (fun v1 ->
                                 bind (view cfg ct2 k e2) (fun v2 ->
                                   project cfg k rt (append_body k v1 v2)))
                             | None -> fail "gen_append")
                          | None -> fail "gen_append"))
                    | _ ->
                      (match bits_max cfg ct1 with
                       | Some k1 ->
                         (match bits_max cfg ct2 with
                          | Some k2 ->
                            let k = N.add k1 k2 in
                            bind (view cfg ct1 k e1) (fun v1 ->
                              bind (view cfg ct2 k e2) (fun v2 ->
                                project cfg k rt (append_body k v1 v2)))
                          | None -> fail "gen_append")
                       | None -> fail "gen_append"))
                 | _ :: _ -> fail "gen_append")))
        | _ :: _ -> fail "gen_append"))
