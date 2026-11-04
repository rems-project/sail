[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open Definitions

(** val may_overflow : bool -> ctyp -> bool **)

let may_overflow chk = function
| CT_fint _ -> chk
| CT_sbits _ -> chk
| _ -> false

(** val int_width : ctyp -> Big_int_Z.big_int option **)

let int_width = function
| CT_fint n -> Some n
| CT_constant c -> Some (signed_width c)
| _ -> None

(** val var_width : ctyp -> Big_int_Z.big_int option **)

let var_width = function
| CT_sbits n -> Some n
| _ -> None

(** val lit : Big_int_Z.big_int -> Big_int_Z.big_int -> exp **)

let lit n z =
  Bitvec_lit (n, (coq_Z_to_bv n z))

(** val overflow_if : bool -> exp -> unit gen **)

let overflow_if b c =
  if b then check c else ret ()

(** val resize_int_const :
    bool -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp gen **)

let resize_int_const chk to0 n c =
  if in_signed_range_b n c
  then ret (lit n c)
  else bind (overflow_if (may_overflow chk to0) (Bool_lit true)) (fun _ ->
         ret (lit n Big_int_Z.zero_big_int))

(** val resize_int_var :
    bool -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen **)

let resize_int_var chk to0 m n e =
  if N.eqb m n
  then ret e
  else if N.ltb m n
       then ret (SignExtend (n, (N.sub n m), e))
       else if N.eqb n Big_int_Z.zero_big_int
            then bind (overflow_if (may_overflow chk to0) (Bool_lit true))
                   (fun _ ->
                   ret (lit Big_int_Z.zero_big_int Big_int_Z.zero_big_int))
            else let t = Extract ((N.sub n Big_int_Z.unit_big_int),
                   Big_int_Z.zero_big_int, m, e)
                 in
                 bind
                   (overflow_if (may_overflow chk to0) (Not (Eq (e,
                     (SignExtend (m, (N.sub m n), t))))))
                   (fun _ -> ret t)

(** val resize_int : bool -> ctyp -> ctyp -> exp -> exp gen **)

let resize_int chk from to0 e =
  match int_width from with
  | Some m ->
    (match int_width to0 with
     | Some n ->
       (match to0 with
        | CT_constant c -> ret (lit n c)
        | _ ->
          (match from with
           | CT_constant c -> resize_int_const chk to0 n c
           | _ -> resize_int_var chk to0 m n e))
     | None -> fail "resize_int")
  | None -> fail "resize_int"

(** val resize_fbits_var :
    bool -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen **)

let resize_fbits_var chk to0 m w e =
  if N.leb m w
  then ret (Sbv_mk ((lit (required_width w) (Z.of_N m)), (ZeroExtend (w,
         (N.sub w m), e))))
  else bind (overflow_if (may_overflow chk to0) (Bool_lit true)) (fun _ ->
         ret (Sbv_mk ((lit (required_width w) Big_int_Z.zero_big_int),
           (lit w Big_int_Z.zero_big_int))))

(** val resize_var_fbits :
    Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen **)

let resize_var_fbits w n e =
  if N.eqb n Big_int_Z.zero_big_int
  then ret (lit Big_int_Z.zero_big_int Big_int_Z.zero_big_int)
  else if N.leb n w
       then ret (Extract ((N.sub n Big_int_Z.unit_big_int),
              Big_int_Z.zero_big_int, w, (Sbv_contents e)))
       else ret (ZeroExtend (n, (N.sub n w), (Sbv_contents e)))

(** val resize_var_var :
    bool -> ctyp -> Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp gen **)

let resize_var_var chk to0 w1 w2 e =
  let iw1 = required_width w1 in
  let iw2 = required_width w2 in
  if N.eqb w1 w2
  then ret e
  else if N.ltb w1 w2
       then ret (Sbv_mk ((ZeroExtend (iw2, (N.sub iw2 iw1), (Sbv_len e))),
              (ZeroExtend (w2, (N.sub w2 w1), (Sbv_contents e)))))
       else bind
              (overflow_if (may_overflow chk to0) (Cmp (Bvult,
                (lit iw1 (Z.of_N w2)), (Sbv_len e))))
              (fun _ ->
              ret (Sbv_mk ((Extract ((N.sub iw2 Big_int_Z.unit_big_int),
                Big_int_Z.zero_big_int, iw1, (Sbv_len e))),
                (if N.eqb w2 Big_int_Z.zero_big_int
                 then lit Big_int_Z.zero_big_int Big_int_Z.zero_big_int
                 else Extract ((N.sub w2 Big_int_Z.unit_big_int),
                        Big_int_Z.zero_big_int, w1, (Sbv_contents e))))))

(** val resize_bits : bool -> ctyp -> ctyp -> exp -> exp gen **)

let resize_bits chk from to0 e =
  match from with
  | CT_fbits m ->
    (match to0 with
     | CT_fbits n ->
       if N.eqb m n then ret e else ret (lit n Big_int_Z.zero_big_int)
     | _ ->
       (match var_width to0 with
        | Some w -> resize_fbits_var chk to0 m w e
        | None -> fail "resize_bits"))
  | _ ->
    (match to0 with
     | CT_fbits n ->
       (match var_width from with
        | Some w -> resize_var_fbits w n e
        | None -> fail "resize_bits")
     | _ ->
       (match var_width from with
        | Some w1 ->
          (match var_width to0 with
           | Some w2 -> resize_var_var chk to0 w1 w2 e
           | None -> fail "resize_bits")
        | None -> fail "resize_bits"))

(** val resize : bool -> ctyp -> ctyp -> exp -> exp gen **)

let resize chk from to0 e =
  match from with
  | CT_bool ->
    (match to0 with
     | CT_bool -> ret e
     | _ ->
       if (&&) (is_bits from) (is_bits to0)
       then resize_bits chk from to0 e
       else resize_int chk from to0 e)
  | _ ->
    if (&&) (is_bits from) (is_bits to0)
    then resize_bits chk from to0 e
    else resize_int chk from to0 e

(** val ret_const : bool -> ctyp -> Big_int_Z.big_int -> exp gen **)

let ret_const chk to0 r =
  resize chk (CT_constant r) to0 (lit (signed_width r) r)
