[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtExtend
open SmtGen
open SmtInt
open SmtResize
open SmtView

(** val signed_of :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let signed_of l u =
  if N.eqb l Big_int_Z.zero_big_int
  then Big_int_Z.zero_big_int
  else if Z.ltb u
            (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
              (Z.sub (Z.of_N l) Big_int_Z.unit_big_int))
       then u
       else Z.sub u
              (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
                (Z.of_N l))

(** val sext_K : Big_int_Z.big_int -> exp -> exp -> exp **)

let sext_K k le ce =
  Binop (Bvadd, ce, (Ite ((se_top k (Sbv_mk (le, ce))), (Binop (Bvsub,
    (lit k (Big_int_Z.minus_big_int Big_int_Z.unit_big_int)), (mask k le))),
    (lit k Big_int_Z.zero_big_int))))

type shift_kind =
| Shl
| Lshr
| Ashr

(** val shift_kind_rect : 'a1 -> 'a1 -> 'a1 -> shift_kind -> 'a1 **)

let shift_kind_rect f f0 f1 = function
| Shl -> f
| Lshr -> f0
| Ashr -> f1

(** val shift_kind_rec : 'a1 -> 'a1 -> 'a1 -> shift_kind -> 'a1 **)

let shift_kind_rec f f0 f1 = function
| Shl -> f
| Lshr -> f0
| Ashr -> f1

(** val kind_spec :
    shift_kind -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int
    -> Big_int_Z.big_int **)

let kind_spec k l u j =
  match k with
  | Shl -> Z.shiftl u j
  | Lshr -> Z.shiftr u j
  | Ashr -> Z.shiftr (signed_of l u) j

(** val shl_part : Big_int_Z.big_int -> exp -> exp -> exp -> exp **)

let shl_part k le ce amt =
  Binop (Bvand, (Binop (Bvshl, ce, amt)), (mask k le))

(** val pos_amt : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp **)

let pos_amt k m ea =
  clamp m ea (Z.of_N k) k

(** val neg_amt : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp **)

let neg_amt k m ea =
  clamp (N.add m Big_int_Z.unit_big_int) (Unop (Bvneg,
    (cast_int m (N.add m Big_int_Z.unit_big_int) ea))) (Z.of_N k) k

(** val sh_body :
    shift_kind -> Big_int_Z.big_int -> exp -> exp -> Big_int_Z.big_int -> exp
    -> exp **)

let sh_body k k0 le ce m ea =
  let neg = Cmp (Bvslt, ea, (lit m Big_int_Z.zero_big_int)) in
  (match k with
   | Shl ->
     Ite (neg, (Binop (Bvlshr, ce, (neg_amt k0 m ea))),
       (shl_part k0 le ce (pos_amt k0 m ea)))
   | Lshr ->
     Ite (neg, (shl_part k0 le ce (neg_amt k0 m ea)), (Binop (Bvlshr, ce,
       (pos_amt k0 m ea))))
   | Ashr ->
     Ite (neg, (shl_part k0 le ce (neg_amt k0 m ea)), (Binop (Bvand, (Binop
       (Bvashr, (sext_K k0 le ce), (pos_amt k0 m ea))), (mask k0 le)))))

(** val gen_shift_int : shift_kind -> generator **)

let gen_shift_int k cfg cts rt es =
  match cts with
  | [] -> fail "gen_shift_int"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_shift_int"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_shift_int"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_shift_int"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match int_width cfg ct2 with
                    | Some m ->
                      (match ct1 with
                       | CT_fbits a ->
                         (match rt with
                          | CT_fbits n ->
                            if N.eqb a n
                            then ret
                                   (sh_body k a
                                     (lit (required_width a) (Z.of_N a)) e1 m
                                     e2)
                            else ret (lit n Big_int_Z.zero_big_int)
                          | _ ->
                            (match bits_max cfg ct1 with
                             | Some k0 ->
                               bind (view cfg ct1 k0 e1) (fun v ->
                                 project cfg k0 rt (Sbv_mk ((Sbv_len v),
                                   (sh_body k k0 (Sbv_len v) (Sbv_contents v)
                                     m e2))))
                             | None -> fail "gen_shift_int"))
                       | _ ->
                         (match bits_max cfg ct1 with
                          | Some k0 ->
                            bind (view cfg ct1 k0 e1) (fun v ->
                              project cfg k0 rt (Sbv_mk ((Sbv_len v),
                                (sh_body k k0 (Sbv_len v) (Sbv_contents v) m
                                  e2))))
                          | None -> fail "gen_shift_int"))
                    | None -> fail "gen_shift_int")
                 | _ :: _ -> fail "gen_shift_int")))
        | _ :: _ -> fail "gen_shift_int"))

(** val gen_shiftl : generator **)

let gen_shiftl =
  gen_shift_int Shl

(** val gen_shiftr : generator **)

let gen_shiftr =
  gen_shift_int Lshr

(** val gen_arith_shiftr : generator **)

let gen_arith_shiftr =
  gen_shift_int Ashr

(** val uint_of : Big_int_Z.big_int -> exp -> exp **)

let uint_of ky c =
  ZeroExtend ((N.add ky Big_int_Z.unit_big_int), Big_int_Z.unit_big_int, c)

(** val gen_shift_bits : shift_kind -> generator **)

let gen_shift_bits k cfg cts rt es =
  match cts with
  | [] -> fail "gen_shift_bits"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_shift_bits"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_shift_bits"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_shift_bits"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match ct1 with
                    | CT_fbits a ->
                      (match ct2 with
                       | CT_fbits b ->
                         (match rt with
                          | CT_fbits n ->
                            if N.eqb a n
                            then ret
                                   (sh_body k a
                                     (lit (required_width a) (Z.of_N a)) e1
                                     (N.add b Big_int_Z.unit_big_int)
                                     (uint_of b e2))
                            else ret (lit n Big_int_Z.zero_big_int)
                          | _ ->
                            (match bits_max cfg ct1 with
                             | Some k0 ->
                               (match bits_max cfg ct2 with
                                | Some ky ->
                                  bind (view cfg ct1 k0 e1) (fun v ->
                                    bind (view cfg ct2 ky e2) (fun w ->
                                      project cfg k0 rt (Sbv_mk ((Sbv_len v),
                                        (sh_body k k0 (Sbv_len v)
                                          (Sbv_contents v)
                                          (N.add ky Big_int_Z.unit_big_int)
                                          (uint_of ky (Sbv_contents w)))))))
                                | None -> fail "gen_shift_bits")
                             | None -> fail "gen_shift_bits"))
                       | _ ->
                         (match bits_max cfg ct1 with
                          | Some k0 ->
                            (match bits_max cfg ct2 with
                             | Some ky ->
                               bind (view cfg ct1 k0 e1) (fun v ->
                                 bind (view cfg ct2 ky e2) (fun w ->
                                   project cfg k0 rt (Sbv_mk ((Sbv_len v),
                                     (sh_body k k0 (Sbv_len v) (Sbv_contents
                                       v) (N.add ky Big_int_Z.unit_big_int)
                                       (uint_of ky (Sbv_contents w)))))))
                             | None -> fail "gen_shift_bits")
                          | None -> fail "gen_shift_bits"))
                    | _ ->
                      (match bits_max cfg ct1 with
                       | Some k0 ->
                         (match bits_max cfg ct2 with
                          | Some ky ->
                            bind (view cfg ct1 k0 e1) (fun v ->
                              bind (view cfg ct2 ky e2) (fun w ->
                                project cfg k0 rt (Sbv_mk ((Sbv_len v),
                                  (sh_body k k0 (Sbv_len v) (Sbv_contents v)
                                    (N.add ky Big_int_Z.unit_big_int)
                                    (uint_of ky (Sbv_contents w)))))))
                          | None -> fail "gen_shift_bits")
                       | None -> fail "gen_shift_bits"))
                 | _ :: _ -> fail "gen_shift_bits")))
        | _ :: _ -> fail "gen_shift_bits"))

(** val gen_shift_bits_left : generator **)

let gen_shift_bits_left =
  gen_shift_bits Shl

(** val gen_shift_bits_right : generator **)

let gen_shift_bits_right =
  gen_shift_bits Lshr
