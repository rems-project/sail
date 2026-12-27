[@@@warning "-a"]
open BinInt
open BinNat
open SmtCtyp
open SmtExp
open SmtExtend
open SmtGen
open SmtInt
open SmtResize
open SmtShift
open SmtView

(** val gen_unsigned : generator **)

let gen_unsigned =
  lift1 (fun chk ct1 rt e1 ->
    match bits_max ct1 with
    | Some k ->
      bind (view ct1 k e1) (fun v1 ->
        resize chk (CT_fint (N.add k Big_int_Z.unit_big_int)) rt
          (uint_of k (Sbv_contents v1)))
    | None -> fail "gen_unsigned")

(** val gen_signed : generator **)

let gen_signed =
  lift1 (fun chk ct1 rt e1 ->
    match ct1 with
    | CT_fbits n -> resize chk (CT_fint n) rt e1
    | _ ->
      (match bits_max ct1 with
       | Some k ->
         bind (view ct1 k e1) (fun v1 ->
           resize chk (CT_fint k) rt (sext_K k (Sbv_len v1) (Sbv_contents v1)))
       | None -> fail "gen_signed"))

(** val count_spec :
    bool -> Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int **)

let count_spec lead l u =
  if Z.eqb u Big_int_Z.zero_big_int
  then Z.of_N l
  else if lead
       then Z.sub (Z.of_N l) (Z.add (Z.log2 u) Big_int_Z.unit_big_int)
       else Z.log2 (Z.coq_land u (Z.opp u))

(** val count_body : bool -> Big_int_Z.big_int -> exp -> exp -> exp **)

let count_body lead k le ce =
  let len = ucast_int (required_width k) k le in
  if lead
  then Binop (Bvsub, (Unop (Bvclz, ce)), (Binop (Bvsub, (lit k (Z.of_N k)),
         len)))
  else Ite ((Eq (ce, (lit k Big_int_Z.zero_big_int))), len, (Unop (Bvctz,
         ce)))

(** val gen_count : bool -> generator **)

let gen_count lead =
  lift1 (fun chk ct1 rt e1 ->
    match ct1 with
    | CT_fbits n ->
      resize chk (CT_fint (N.add n Big_int_Z.unit_big_int)) rt
        (uint_of n (Unop ((if lead then Bvclz else Bvctz), e1)))
    | _ ->
      (match bits_max ct1 with
       | Some k ->
         bind (view ct1 k e1) (fun v1 ->
           resize chk (CT_fint (N.add k Big_int_Z.unit_big_int)) rt
             (uint_of k (count_body lead k (Sbv_len v1) (Sbv_contents v1))))
       | None -> fail "gen_count"))

(** val gen_count_leading_zeros : generator **)

let gen_count_leading_zeros =
  gen_count true

(** val gen_count_trailing_zeros : generator **)

let gen_count_trailing_zeros =
  gen_count false

(** val gs_body :
    Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp
    -> exp **)

let gs_body k km em ko eo =
  let j = N.max km k in
  ucast_int j k
    (sh_body Ashr j (lit (required_width j) (Z.of_N j)) (cast_int km j em) ko
      eo)

(** val gen_get_slice_int : generator **)

let gen_get_slice_int =
  lift3 (fun chk ct1 ct2 ct3 rt e1 e2 e3 ->
    match int_width ct1 with
    | Some kw ->
      (match int_width ct2 with
       | Some km ->
         (match int_width ct3 with
          | Some ko ->
            (match rt with
             | CT_fbits n -> ret (gs_body n km e2 ko e3)
             | _ ->
               (match bits_max rt with
                | Some k ->
                  int_len_result chk rt k kw e1 (Binop (Bvand,
                    (gs_body k km e2 ko e3), (mask k (len_from_int kw e1 k))))
                | None -> fail "gen_get_slice_int"))
          | None -> fail "gen_get_slice_int")
       | None -> fail "gen_get_slice_int")
    | None -> fail "gen_get_slice_int")

(** val set_body :
    Big_int_Z.big_int -> exp -> exp -> exp -> exp -> Big_int_Z.big_int -> exp
    -> exp **)

let set_body k lx cx ly cy ms es =
  let lK = lit (required_width k) (Z.of_N k) in
  Binop (Bvand, (Binop (Bvor, (Binop (Bvand, cx, (Unop (Bvnot,
  (sh_body Shl k lK (mask k ly) ms es))))), (sh_body Shl k lK cy ms es))),
  (mask k lx))

(** val gen_set_slice : generator **)

let gen_set_slice =
  lift5 (fun chk _ _ ct3 ct4 ct5 rt _ _ e3 e4 e5 ->
    match bits_max ct3 with
    | Some kx ->
      (match bits_max ct5 with
       | Some ky ->
         (match int_width ct4 with
          | Some ms ->
            let k = N.max kx (N.max ky (rt_max rt)) in
            bind (view ct3 k e3) (fun vx ->
              bind (view ct5 k e5) (fun vy ->
                project chk k rt (Sbv_mk ((Sbv_len vx),
                  (set_body k (Sbv_len vx) (Sbv_contents vx) (Sbv_len vy)
                    (Sbv_contents vy) ms e4)))))
          | None -> fail "gen_set_slice")
       | None -> fail "gen_set_slice")
    | None -> fail "gen_set_slice")

(** val ssi :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> Big_int_Z.big_int **)

let ssi w m s u =
  Z.coq_lor (Z.coq_land m (Z.lnot (Z.shiftl (Z.ones w) s))) (Z.shiftl u s)

(** val clamp_hi : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp **)

let clamp_hi ks es l =
  let m = N.max ks (signed_width l) in
  let sc = cast_int ks m es in
  Ite ((Cmp (Bvsle, sc, (lit m l))), sc, (lit m l))

(** val ssi_body :
    Big_int_Z.big_int -> Big_int_Z.big_int -> Big_int_Z.big_int ->
    Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp -> exp -> exp -> exp **)

let ssi_body k l j km ks lx cx em es =
  let m = N.max ks (signed_width (Z.of_N l)) in
  let s' = clamp_hi ks es (Z.of_N l) in
  let lJ = lit (required_width j) (Z.of_N j) in
  let mk = sh_body Shl j lJ (ucast_int k j (mask k lx)) m s' in
  let xs = sh_body Shl j lJ (ucast_int k j cx) m s' in
  Binop (Bvor, (Binop (Bvand, (cast_int km j em), (Unop (Bvnot, mk)))), xs)

(** val gen_set_slice_int : generator **)

let gen_set_slice_int =
  lift4 (fun chk _ ct2 ct3 ct4 rt _ e2 e3 e4 ->
    match int_width ct2 with
    | Some km ->
      (match int_width ct3 with
       | Some ks ->
         (match bits_max ct4 with
          | Some k ->
            (match int_width rt with
             | Some r ->
               let l = N.max (N.max km r) Big_int_Z.unit_big_int in
               let j = N.add (N.add l k) Big_int_Z.unit_big_int in
               bind (view ct4 k e4) (fun vx ->
                 resize chk (CT_fint j) rt
                   (ssi_body k l j km ks (Sbv_len vx) (Sbv_contents vx) e2 e3))
             | None -> fail "gen_set_slice_int")
          | None -> fail "gen_set_slice_int")
       | None -> fail "gen_set_slice_int")
    | None -> fail "gen_set_slice_int")
