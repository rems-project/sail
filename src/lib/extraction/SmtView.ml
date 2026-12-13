[@@@warning "-a"]
open BinNat
open SmtCtyp
open SmtExp
open SmtGen
open SmtInt
open SmtResize

(** val bits_max : config -> ctyp -> Big_int_Z.big_int option **)

let bits_max cfg = function
| CT_lbits -> Some cfg.cfg_lbits_width
| CT_sbits n -> Some n
| CT_fbits n -> Some n
| _ -> None

(** val rt_max : config -> ctyp -> Big_int_Z.big_int **)

let rt_max cfg rt =
  match bits_max cfg rt with
  | Some n -> n
  | None -> Big_int_Z.zero_big_int

(** val view : config -> ctyp -> Big_int_Z.big_int -> exp -> exp gen **)

let view cfg ct k e =
  resize cfg ct (CT_sbits k) e

(** val project : config -> Big_int_Z.big_int -> ctyp -> exp -> exp gen **)

let project cfg k rt e =
  resize cfg (CT_sbits k) rt e

(** val ucast_int : Big_int_Z.big_int -> Big_int_Z.big_int -> exp -> exp **)

let ucast_int m n e =
  if N.eqb m n
  then e
  else if N.ltb m n
       then ZeroExtend (n, (N.sub n m), e)
       else if N.eqb n Big_int_Z.zero_big_int
            then lit Big_int_Z.zero_big_int Big_int_Z.zero_big_int
            else Extract ((N.sub n Big_int_Z.unit_big_int),
                   Big_int_Z.zero_big_int, m, e)

(** val mask : Big_int_Z.big_int -> exp -> exp **)

let mask k l =
  Binop (Bvsub, (Binop (Bvshl, (lit k Big_int_Z.unit_big_int),
    (ucast_int (required_width k) k l))), (lit k Big_int_Z.unit_big_int))

(** val len_from_int :
    Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp **)

let len_from_int m e k =
  cast_int m (required_width k) e

(** val len_le : Big_int_Z.big_int -> exp -> Big_int_Z.big_int -> exp **)

let len_le m e k =
  let j = N.max m (signed_width k) in Cmp (Bvsle, (cast_int m j e), (lit j k))
