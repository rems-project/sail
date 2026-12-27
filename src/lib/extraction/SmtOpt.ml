[@@@warning "-a"]
open BinInt
open BinNat
open ListDef
open SmtExp
open SmtGen
open Definitions

(** val is_ones : Big_int_Z.big_int -> bv -> bool **)

let is_ones n b =
  Z.eqb b.bv_unsigned (Z.ones (Z.of_N n))

(** val covers :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int -> bool **)

let covers m hi lo =
  let l = Z.of_N (N.add (N.sub hi lo) Big_int_Z.unit_big_int) in
  Z.eqb (Z.coq_land (Z.shiftr m (Z.of_N lo)) (Z.ones l)) (Z.ones l)

(** val step : exp -> exp **)

let step e = match e with
| Eq (e1, e2) ->
  (match e1 with
   | Sbv_mk (l1, c1) ->
     (match e2 with
      | Sbv_mk (l2, c2) -> And ((Eq (l1, l2)), (Eq (c1, c2)))
      | _ -> e)
   | _ -> e)
| Ite (c, t, f) -> (match c with
                    | Bool_lit b -> if b then t else f
                    | _ -> e)
| Binop (op, e1, e2) ->
  (match op with
   | Bvand ->
     (match e1 with
      | Bitvec_lit (n, m) ->
        (match e2 with
         | Bitvec_lit (n0, m0) -> if is_ones n0 m0 then e1 else e
         | _ -> if is_ones n m then e2 else e)
      | _ ->
        (match e2 with
         | Bitvec_lit (n, m) -> if is_ones n m then e1 else e
         | _ -> e))
   | _ -> e)
| Extract (hi, lo, w, e1) ->
  if (&&) (N.eqb lo Big_int_Z.zero_big_int)
       (N.eqb (N.add hi Big_int_Z.unit_big_int) w)
  then e1
  else (match e1 with
        | Binop (op, e2, e0) ->
          (match op with
           | Bvand ->
             (match e0 with
              | Bitvec_lit (_, m) ->
                if covers m.bv_unsigned hi lo
                then Extract (hi, lo, w, e2)
                else e
              | _ -> e)
           | Bvlshr ->
             (match e0 with
              | Bitvec_lit (_, k) ->
                if Z.ltb (Z.add (Z.of_N hi) k.bv_unsigned) (Z.of_N w)
                then Extract ((N.add hi (Z.to_N k.bv_unsigned)),
                       (N.add lo (Z.to_N k.bv_unsigned)), w, e2)
                else e
              | _ -> e)
           | _ -> e)
        | ZeroExtend (w', k, e2) ->
          if (&&) (N.eqb w' w) (N.ltb hi (N.sub w k))
          then Extract (hi, lo, (N.sub w k), e2)
          else e
        | SignExtend (w', k, e2) ->
          if (&&) (N.eqb w' w) (N.ltb hi (N.sub w k))
          then Extract (hi, lo, (N.sub w k), e2)
          else e
        | _ -> e)
| SignExtend (w, k, e0) ->
  (match e0 with
   | ZeroExtend (w', k', e1) ->
     if (&&) (N.ltb Big_int_Z.zero_big_int k') (N.eqb w' (N.sub w k))
     then ZeroExtend (w, (N.add k k'), e1)
     else e
   | _ -> e)
| Sbv_len e0 -> (match e0 with
                 | Sbv_mk (l, _) -> l
                 | _ -> e)
| Sbv_contents e0 -> (match e0 with
                      | Sbv_mk (_, c) -> c
                      | _ -> e)
| _ -> e

(** val closed : exp -> bool **)

let rec closed = function
| Var _ -> false
| Not e0 -> closed e0
| And (e1, e2) -> (&&) (closed e1) (closed e2)
| Or (e1, e2) -> (&&) (closed e1) (closed e2)
| Eq (e1, e2) -> (&&) (closed e1) (closed e2)
| Ite (c, t, f) -> (&&) ((&&) (closed c) (closed t)) (closed f)
| Unop (_, e0) -> closed e0
| Binop (_, e1, e2) -> (&&) (closed e1) (closed e2)
| Cmp (_, e1, e2) -> (&&) (closed e1) (closed e2)
| Concat (e1, e2) -> (&&) (closed e1) (closed e2)
| Extract (_, _, _, e0) -> closed e0
| ZeroExtend (_, _, e0) -> closed e0
| SignExtend (_, _, e0) -> closed e0
| Sbv_mk (e1, e2) -> (&&) (closed e1) (closed e2)
| Sbv_len e0 -> closed e0
| Sbv_contents e0 -> closed e0
| _ -> true

(** val small_shifts : exp -> bool **)

let rec small_shifts = function
| Not e0 -> small_shifts e0
| And (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Or (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Eq (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Ite (c, t, f) ->
  (&&) ((&&) (small_shifts c) (small_shifts t)) (small_shifts f)
| Unop (_, e0) -> small_shifts e0
| Binop (op, e1, e2) ->
  (match op with
   | Bvshl ->
     (&&) (small_shifts e1)
       (match e2 with
        | Bitvec_lit (n, k) -> Z.leb k.bv_unsigned (Z.of_N n)
        | _ -> false)
   | Bvlshr ->
     (&&) (small_shifts e1)
       (match e2 with
        | Bitvec_lit (n, k) -> Z.leb k.bv_unsigned (Z.of_N n)
        | _ -> false)
   | Bvashr ->
     (&&) (small_shifts e1)
       (match e2 with
        | Bitvec_lit (n, k) -> Z.leb k.bv_unsigned (Z.of_N n)
        | _ -> false)
   | _ -> (&&) (small_shifts e1) (small_shifts e2))
| Cmp (_, e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Concat (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Extract (_, _, _, e0) -> small_shifts e0
| ZeroExtend (_, _, e0) -> small_shifts e0
| SignExtend (_, _, e0) -> small_shifts e0
| Sbv_mk (e1, e2) -> (&&) (small_shifts e1) (small_shifts e2)
| Sbv_len e0 -> small_shifts e0
| Sbv_contents e0 -> small_shifts e0
| _ -> true

(** val fold : exp -> exp **)

let fold e = match e with
| Bool_lit _ -> e
| Bitvec_lit (_, _) -> e
| Var _ -> e
| _ ->
  if (&&) (closed e) (small_shifts e)
  then (match eval [] e with
        | Some s ->
          (match s with
           | Bool b -> Bool_lit b
           | Bv (n, x) -> Bitvec_lit (n, x)
           | Sbv (_, _, _) -> e)
        | None -> e)
  else e

(** val steps : Big_int_Z.big_int -> exp -> exp **)

let rec steps fuel e =
  (fun fO fS n -> if Big_int_Z.sign_big_int n <= 0 then fO ()
  else fS (Big_int_Z.pred_big_int n))
    (fun _ -> e)
    (fun fuel0 -> steps fuel0 (step (fold e)))
    fuel

(** val opt : exp -> exp **)

let rec opt e =
  steps (Big_int_Z.succ_big_int (Big_int_Z.succ_big_int
    (Big_int_Z.succ_big_int (Big_int_Z.succ_big_int
    Big_int_Z.zero_big_int))))
    (match e with
     | Not e0 -> Not (opt e0)
     | And (e1, e2) -> And ((opt e1), (opt e2))
     | Or (e1, e2) -> Or ((opt e1), (opt e2))
     | Eq (e1, e2) -> Eq ((opt e1), (opt e2))
     | Ite (c, t, f) -> Ite ((opt c), (opt t), (opt f))
     | Unop (op, e0) -> Unop (op, (opt e0))
     | Binop (op, e1, e2) -> Binop (op, (opt e1), (opt e2))
     | Cmp (op, e1, e2) -> Cmp (op, (opt e1), (opt e2))
     | Concat (e1, e2) -> Concat ((opt e1), (opt e2))
     | Extract (hi, lo, w, e0) -> Extract (hi, lo, w, (opt e0))
     | ZeroExtend (w, k, e0) -> ZeroExtend (w, k, (opt e0))
     | SignExtend (w, k, e0) -> SignExtend (w, k, (opt e0))
     | Sbv_mk (l, c) -> Sbv_mk ((opt l), (opt c))
     | Sbv_len e0 -> Sbv_len (opt e0)
     | Sbv_contents e0 -> Sbv_contents (opt e0)
     | _ -> e)

(** val optimize : generator -> generator **)

let optimize g chk cts rt es =
  match g chk cts rt es with
  | Ok a -> let (e, cs) = a in Ok ((opt e), (map opt cs))
  | Error msg -> Error msg
