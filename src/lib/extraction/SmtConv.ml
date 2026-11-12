[@@@warning "-a"]
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open SmtResize
open SmtShift
open SmtView

(** val gen_unsigned : generator **)

let gen_unsigned cfg cts rt es =
  match cts with
  | [] -> fail "gen_unsigned"
  | ct1 :: l ->
    (match l with
     | [] ->
       (match es with
        | [] -> fail "gen_unsigned"
        | e1 :: l0 ->
          (match l0 with
           | [] ->
             (match bits_max cfg ct1 with
              | Some k ->
                bind (view cfg ct1 k e1) (fun v1 ->
                  resize cfg (CT_fint (N.add k Big_int_Z.unit_big_int)) rt
                    (uint_of k (Sbv_contents v1)))
              | None -> fail "gen_unsigned")
           | _ :: _ -> fail "gen_unsigned"))
     | _ :: _ -> fail "gen_unsigned")

(** val gen_signed : generator **)

let gen_signed cfg cts rt es =
  match cts with
  | [] -> fail "gen_signed"
  | ct1 :: l ->
    (match l with
     | [] ->
       (match es with
        | [] -> fail "gen_signed"
        | e1 :: l0 ->
          (match l0 with
           | [] ->
             (match ct1 with
              | CT_fbits n -> resize cfg (CT_fint n) rt e1
              | _ ->
                (match bits_max cfg ct1 with
                 | Some k ->
                   bind (view cfg ct1 k e1) (fun v1 ->
                     resize cfg (CT_fint k) rt
                       (sext_K k (Sbv_len v1) (Sbv_contents v1)))
                 | None -> fail "gen_signed"))
           | _ :: _ -> fail "gen_signed"))
     | _ :: _ -> fail "gen_signed")
