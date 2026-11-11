[@@@warning "-a"]
open BinInt
open BinNat
open Nat0
open SmtCtyp
open SmtExp
open SmtExtend
open SmtGen
open SmtInt
open SmtResize
open SmtShift
open SmtView

type lin =
| LLen
| LArg1
| LArg2
| LConst of Big_int_Z.big_int
| LAdd of lin * lin
| LSub of lin * lin

(** val lin_rect :
    'a1 -> 'a1 -> 'a1 -> (Big_int_Z.big_int -> 'a1) -> (lin -> 'a1 -> lin ->
    'a1 -> 'a1) -> (lin -> 'a1 -> lin -> 'a1 -> 'a1) -> lin -> 'a1 **)

let rec lin_rect f f0 f1 f2 f3 f4 = function
| LLen -> f
| LArg1 -> f0
| LArg2 -> f1
| LConst z -> f2 z
| LAdd (a, b) ->
  f3 a (lin_rect f f0 f1 f2 f3 f4 a) b (lin_rect f f0 f1 f2 f3 f4 b)
| LSub (a, b) ->
  f4 a (lin_rect f f0 f1 f2 f3 f4 a) b (lin_rect f f0 f1 f2 f3 f4 b)

(** val lin_rec :
    'a1 -> 'a1 -> 'a1 -> (Big_int_Z.big_int -> 'a1) -> (lin -> 'a1 -> lin ->
    'a1 -> 'a1) -> (lin -> 'a1 -> lin -> 'a1 -> 'a1) -> lin -> 'a1 **)

let rec lin_rec f f0 f1 f2 f3 f4 = function
| LLen -> f
| LArg1 -> f0
| LArg2 -> f1
| LConst z -> f2 z
| LAdd (a, b) ->
  f3 a (lin_rec f f0 f1 f2 f3 f4 a) b (lin_rec f f0 f1 f2 f3 f4 b)
| LSub (a, b) ->
  f4 a (lin_rec f f0 f1 f2 f3 f4 a) b (lin_rec f f0 f1 f2 f3 f4 b)

(** val lin_eval :
    lin -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let rec lin_eval e l i j =
  match e with
  | LLen -> l
  | LArg1 -> i
  | LArg2 -> j
  | LConst z -> z
  | LAdd (a, b) -> Z.add (lin_eval a l i j) (lin_eval b l i j)
  | LSub (a, b) -> Z.sub (lin_eval a l i j) (lin_eval b l i j)

(** val lin_exp :
    lin -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> Big_int_Z.big_int
    -> exp -> Big_int_Z.big_int -> exp -> exp **)

let rec lin_exp e j w le m1 e1 m2 e2 =
  match e with
  | LLen -> ucast_int w j le
  | LArg1 -> cast_int m1 j e1
  | LArg2 -> cast_int m2 j e2
  | LConst z -> lit j z
  | LAdd (a, b) ->
    Binop (Bvadd, (lin_exp a j w le m1 e1 m2 e2),
      (lin_exp b j w le m1 e1 m2 e2))
  | LSub (a, b) ->
    Binop (Bvsub, (lin_exp a j w le m1 e1 m2 e2),
      (lin_exp b j w le m1 e1 m2 e2))

(** val nonneg_amt : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp **)

let nonneg_amt k m e =
  Ite ((Cmp (Bvslt, e, (lit m Big_int_Z.zero_big_int))),
    (lit k Big_int_Z.zero_big_int), (pos_amt k m e))

(** val extract_contents :
    Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp -> exp **)

let extract_contents k j c es en =
  Binop (Bvand, (Binop (Bvlshr, c, (nonneg_amt k j es))),
    (mask k (len_from_int j en k)))

(** val leaves : lin -> Big_int_Z.big_int **)

let rec leaves = function
| LAdd (a, b) -> add (leaves a) (leaves b)
| LSub (a, b) -> add (leaves a) (leaves b)
| _ -> Big_int_Z.succ_big_int Big_int_Z.zero_big_int

(** val small_consts : lin -> bool **)

let rec small_consts = function
| LConst z -> Z.leb (Z.abs z) Big_int_Z.unit_big_int
| LAdd (a, b) -> (&&) (small_consts a) (small_consts b)
| LSub (a, b) -> (&&) (small_consts a) (small_consts b)
| _ -> true

(** val idx_width :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let idx_width k m1 m2 =
  N.add (N.max (required_width k) (N.max m1 m2))
    (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)

(** val gen_extract2 : lin -> lin -> generator **)

let gen_extract2 start len cfg cts rt es =
  match cts with
  | [] -> fail "gen_extract2"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_extract2"
     | ct2 :: l0 ->
       (match l0 with
        | [] -> fail "gen_extract2"
        | ct3 :: l1 ->
          (match l1 with
           | [] ->
             (match es with
              | [] -> fail "gen_extract2"
              | e1 :: l2 ->
                (match l2 with
                 | [] -> fail "gen_extract2"
                 | e2 :: l3 ->
                   (match l3 with
                    | [] -> fail "gen_extract2"
                    | e3 :: l4 ->
                      (match l4 with
                       | [] ->
                         (match bits_max cfg ct1 with
                          | Some kx ->
                            (match int_width cfg ct2 with
                             | Some m1 ->
                               (match int_width cfg ct3 with
                                | Some m2 ->
                                  let k = N.max kx (rt_max cfg rt) in
                                  let j = idx_width k m1 m2 in
                                  bind (view cfg ct1 k e1) (fun v ->
                                    let es0 =
                                      lin_exp start j (required_width k)
                                        (Sbv_len v) m1 e2 m2 e3
                                    in
                                    let en =
                                      lin_exp len j (required_width k)
                                        (Sbv_len v) m1 e2 m2 e3
                                    in
                                    int_len_result cfg rt k j en
                                      (extract_contents k j (Sbv_contents v)
                                        es0 en))
                                | None -> fail "gen_extract2")
                             | None -> fail "gen_extract2")
                          | None -> fail "gen_extract2")
                       | _ :: _ -> fail "gen_extract2"))))
           | _ :: _ -> fail "gen_extract2")))

(** val gen_vector_subrange : generator **)

let gen_vector_subrange =
  gen_extract2 LArg2 (LAdd ((LSub (LArg1, LArg2)), (LConst
    Big_int_Z.unit_big_int)))

(** val gen_vector_subrange_inc : generator **)

let gen_vector_subrange_inc =
  gen_extract2 (LSub ((LSub (LLen, (LConst Big_int_Z.unit_big_int))), LArg2))
    (LAdd ((LSub (LArg2, LArg1)), (LConst Big_int_Z.unit_big_int)))

(** val gen_slice : generator **)

let gen_slice =
  gen_extract2 LArg1 LArg2

(** val gen_slice_inc : generator **)

let gen_slice_inc =
  gen_extract2 (LSub ((LSub (LLen, LArg2)), LArg1)) LArg2

(** val gen_access : lin -> generator **)

let gen_access idx cfg cts _ es =
  match cts with
  | [] -> fail "gen_access"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_access"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_access"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_access"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match bits_max cfg ct1 with
                    | Some kx ->
                      (match int_width cfg ct2 with
                       | Some m ->
                         let k = N.max kx Big_int_Z.unit_big_int in
                         let j = idx_width k m m in
                         bind (view cfg ct1 k e1) (fun v ->
                           ret (Extract (Big_int_Z.zero_big_int,
                             Big_int_Z.zero_big_int, k, (Binop (Bvlshr,
                             (Sbv_contents v),
                             (nonneg_amt k j
                               (lin_exp idx j (required_width k) (Sbv_len v)
                                 m e2 m e2)))))))
                       | None -> fail "gen_access")
                    | None -> fail "gen_access")
                 | _ :: _ -> fail "gen_access")))
        | _ :: _ -> fail "gen_access"))

(** val gen_vector_access : generator **)

let gen_vector_access =
  gen_access LArg1

(** val gen_vector_access_inc : generator **)

let gen_vector_access_inc =
  gen_access (LSub ((LSub (LLen, (LConst Big_int_Z.unit_big_int))), LArg1))

(** val upd_body :
    Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp -> exp -> exp
    -> exp **)

let upd_body k j lx cx ly cy s =
  let amt = nonneg_amt k j s in
  Binop (Bvand, (Binop (Bvor, (Binop (Bvand, cx, (Unop (Bvnot, (Binop (Bvshl,
  (mask k ly), amt)))))), (Binop (Bvshl, cy, amt)))), (mask k lx))

(** val update_core :
    lin -> config -> ctyp -> ctyp -> ctyp -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> exp -> exp -> exp -> exp -> exp gen **)

let update_core low cfg rt ct1 ct4 m1 m2 e1 e2 e3 e4 =
  match bits_max cfg ct1 with
  | Some kx ->
    (match bits_max cfg ct4 with
     | Some ky ->
       let k = N.max kx (N.max ky (rt_max cfg rt)) in
       let j = idx_width k m1 m2 in
       bind (view cfg ct1 k e1) (fun vx ->
         bind (view cfg ct4 k e4) (fun vy ->
           let se = lin_exp low j (required_width k) (Sbv_len vx) m1 e2 m2 e3
           in
           project cfg k rt (Sbv_mk ((Sbv_len vx),
             (upd_body k j (Sbv_len vx) (Sbv_contents vx) (Sbv_len vy)
               (Sbv_contents vy) se)))))
     | None -> fail "update_core")
  | None -> fail "update_core"

(** val gen_update_subrange_gen : lin -> generator **)

let gen_update_subrange_gen low cfg cts rt es =
  match cts with
  | [] -> fail "gen_update_subrange"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_update_subrange"
     | ct2 :: l0 ->
       (match l0 with
        | [] -> fail "gen_update_subrange"
        | ct3 :: l1 ->
          (match l1 with
           | [] -> fail "gen_update_subrange"
           | ct4 :: l2 ->
             (match l2 with
              | [] ->
                (match es with
                 | [] -> fail "gen_update_subrange"
                 | e1 :: l3 ->
                   (match l3 with
                    | [] -> fail "gen_update_subrange"
                    | e2 :: l4 ->
                      (match l4 with
                       | [] -> fail "gen_update_subrange"
                       | e3 :: l5 ->
                         (match l5 with
                          | [] -> fail "gen_update_subrange"
                          | e4 :: l6 ->
                            (match l6 with
                             | [] ->
                               (match int_width cfg ct2 with
                                | Some m1 ->
                                  (match int_width cfg ct3 with
                                   | Some m2 ->
                                     update_core low cfg rt ct1 ct4 m1 m2 e1
                                       e2 e3 e4
                                   | None -> fail "gen_update_subrange")
                                | None -> fail "gen_update_subrange")
                             | _ :: _ -> fail "gen_update_subrange")))))
              | _ :: _ -> fail "gen_update_subrange"))))

(** val gen_update_bit_gen : lin -> generator **)

let gen_update_bit_gen low cfg cts rt es =
  match cts with
  | [] -> fail "gen_update_bit"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_update_bit"
     | ct2 :: l0 ->
       (match l0 with
        | [] -> fail "gen_update_bit"
        | ct3 :: l1 ->
          (match l1 with
           | [] ->
             (match es with
              | [] -> fail "gen_update_bit"
              | e1 :: l2 ->
                (match l2 with
                 | [] -> fail "gen_update_bit"
                 | e2 :: l3 ->
                   (match l3 with
                    | [] -> fail "gen_update_bit"
                    | e3 :: l4 ->
                      (match l4 with
                       | [] ->
                         (match int_width cfg ct2 with
                          | Some m ->
                            update_core low cfg rt ct1 ct3 m m e1 e2 e2 e3
                          | None -> fail "gen_update_bit")
                       | _ :: _ -> fail "gen_update_bit"))))
           | _ :: _ -> fail "gen_update_bit")))

(** val low_inc : lin -> lin **)

let low_inc a =
  LSub ((LSub (LLen, (LConst Big_int_Z.unit_big_int))), a)

(** val gen_vector_update_subrange : generator **)

let gen_vector_update_subrange =
  gen_update_subrange_gen LArg2

(** val gen_vector_update_subrange_inc : generator **)

let gen_vector_update_subrange_inc =
  gen_update_subrange_gen (low_inc LArg2)

(** val gen_vector_update : generator **)

let gen_vector_update =
  gen_update_bit_gen LArg1

(** val gen_vector_update_inc : generator **)

let gen_vector_update_inc =
  gen_update_bit_gen (low_inc LArg1)

(** val rep_val :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int **)

let rec rep_val l u k =
  (fun fO fS n -> if Big_int_Z.sign_big_int n <= 0 then fO ()
  else fS (Big_int_Z.pred_big_int n))
    (fun _ -> Big_int_Z.zero_big_int)
    (fun k0 ->
    Z.add
      (Z.mul (rep_val l u k0)
        (Z.pow (Big_int_Z.mult_int_big_int 2 Big_int_Z.unit_big_int)
          (Z.of_N l)))
      u)
    k

(** val rep_loop :
    Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp **)

let rec rep_loop r k amt c =
  (fun fO fS n -> if Big_int_Z.sign_big_int n <= 0 then fO ()
  else fS (Big_int_Z.pred_big_int n))
    (fun _ -> lit k Big_int_Z.zero_big_int)
    (fun r0 -> Binop (Bvadd, (Binop (Bvshl, (rep_loop r0 k amt c), amt)), c))
    r

(** val rep_width :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let rep_width k m =
  N.add (N.add (required_width k) m) Big_int_Z.unit_big_int

(** val gen_replicate_bits : generator **)

let gen_replicate_bits cfg cts rt es =
  match cts with
  | [] -> fail "gen_replicate_bits"
  | ct1 :: l ->
    (match l with
     | [] -> fail "gen_replicate_bits"
     | ct2 :: l0 ->
       (match l0 with
        | [] ->
          (match es with
           | [] -> fail "gen_replicate_bits"
           | e1 :: l1 ->
             (match l1 with
              | [] -> fail "gen_replicate_bits"
              | e2 :: l2 ->
                (match l2 with
                 | [] ->
                   (match bits_max cfg ct1 with
                    | Some kx ->
                      (match int_width cfg ct2 with
                       | Some m ->
                         let k = N.max kx (rt_max cfg rt) in
                         let j = rep_width k m in
                         bind (view cfg ct1 k e1) (fun v ->
                           let amt =
                             ucast_int (required_width k) k (Sbv_len v)
                           in
                           let elen = Binop (Bvmul,
                             (ucast_int (required_width k) j (Sbv_len v)),
                             (cast_int m j e2))
                           in
                           int_len_result cfg rt k j elen (Binop (Bvand,
                             (rep_loop (N.to_nat k) k amt (Sbv_contents v)),
                             (mask k (len_from_int j elen k)))))
                       | None -> fail "gen_replicate_bits")
                    | None -> fail "gen_replicate_bits")
                 | _ :: _ -> fail "gen_replicate_bits")))
        | _ :: _ -> fail "gen_replicate_bits"))
