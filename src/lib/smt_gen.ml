(****************************************************************************)
(*     Sail                                                                 *)
(*                                                                          *)
(*  Sail and the Sail architecture models here, comprising all files and    *)
(*  directories except the ASL-derived Sail code in the aarch64 directory,  *)
(*  are subject to the BSD two-clause licence below.                        *)
(*                                                                          *)
(*  The ASL derived parts of the ARMv8.3 specification in                   *)
(*  aarch64/no_vector and aarch64/full are copyright ARM Ltd.               *)
(*                                                                          *)
(*  Copyright (c) 2013-2023                                                 *)
(*    Kathyrn Gray                                                          *)
(*    Shaked Flur                                                           *)
(*    Stephen Kell                                                          *)
(*    Gabriel Kerneis                                                       *)
(*    Robert Norton-Wright                                                  *)
(*    Christopher Pulte                                                     *)
(*    Peter Sewell                                                          *)
(*    Alasdair Armstrong                                                    *)
(*    Brian Campbell                                                        *)
(*    Thomas Bauereiss                                                      *)
(*    Anthony Fox                                                           *)
(*    Jon French                                                            *)
(*    Dominic Mulligan                                                      *)
(*    Stephen Kell                                                          *)
(*    Mark Wassell                                                          *)
(*    Alastair Reid (Arm Ltd)                                               *)
(*                                                                          *)
(*  All rights reserved.                                                    *)
(*                                                                          *)
(*  This work was partially supported by EPSRC grant EP/K008528/1 <a        *)
(*  href="http://www.cl.cam.ac.uk/users/pes20/rems">REMS: Rigorous          *)
(*  Engineering for Mainstream Systems</a>, an ARM iCASE award, EPSRC IAA   *)
(*  KTF funding, and donations from Arm.  This project has received         *)
(*  funding from the European Research Council (ERC) under the European     *)
(*  Union’s Horizon 2020 research and innovation programme (grant           *)
(*  agreement No 789108, ELVER).                                            *)
(*                                                                          *)
(*  This software was developed by SRI International and the University of  *)
(*  Cambridge Computer Laboratory (Department of Computer Science and       *)
(*  Technology) under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV")        *)
(*  and FA8750-10-C-0237 ("CTSRD").                                         *)
(*                                                                          *)
(*  SPDX-License-Identifier: BSD-2-Clause                                   *)
(****************************************************************************)

open Ast_compare
open Ast_util
open Jib
open Jib_util
open Smt_exp

(* Generate SMT definitions in a writer monad that keeps tracks of any
   overflow checks needed. *)

type checks = { overflows : smt_exp list; strings_used : bool; reals_used : bool }

let get_overflows c = c.overflows

let empty_checks = { overflows = []; strings_used = false; reals_used = false }

let append_checks c1 c2 =
  {
    overflows = c1.overflows @ c2.overflows;
    strings_used = c1.strings_used || c2.strings_used;
    reals_used = c1.reals_used || c2.reals_used;
  }

type 'a check_writer_state = { value : 'a; checks : checks }

type 'a check_writer = Parse_ast.l -> Jib_compile.ctx -> 'a check_writer_state

let return x _ _ = { value = x; checks = empty_checks }

let current_location l _ = { value = l; checks = empty_checks }

let get_context _ ctx = { value = ctx; checks = empty_checks }

let bind m f l ctx =
  let state = m l ctx in
  let state' = f state.value l ctx in
  { value = state'.value; checks = append_checks state.checks state'.checks }

let fmap f m l ctx =
  let state = m l ctx in
  let value = f state.value in
  { value; checks = state.checks }

let ( let* ) = bind

let ( let+ ) m f = fmap f m

let rec mapM f = function
  | [] -> return []
  | x :: xs ->
      let* x = f x in
      let* xs = mapM f xs in
      return (x :: xs)

let rec sequence = function
  | [] -> return []
  | x :: xs ->
      let* x = x in
      let* xs = sequence xs in
      return (x :: xs)

let rec iterM f = function
  | [] -> return ()
  | x :: xs ->
      let* _ = f x in
      iterM f xs

let run m l ctx =
  let state = m l ctx in
  (state.value, state.checks)

let mk_check_writer f l ctx =
  let value, checks = f l ctx in
  { value; checks }

let overflow_check check _ _ = { value = (); checks = { empty_checks with overflows = [check] } }

let string_used _ _ = { value = (); checks = { empty_checks with strings_used = true } }

let real_used _ _ = { value = (); checks = { empty_checks with reals_used = true } }

(* [signed_size n m exp] takes a smt expression assumed to be a
   integer (signed bitvector) of length m and forces it to be length n
   by either sign extending it or truncating it as required *)
let signed_size ?(checked = true) ~into:n ~from:m smt =
  if n = m then return smt
  else if n > m then return (SignExtend (n, n - m, smt))
  else (
    let check =
      (* If the top bit of the truncated number is one *)
      Ite
        ( Fn ("=", [Extract (n - 1, n - 1, m, smt); bvone 1]),
          (* Then we have an overflow, unless all bits we truncated were also one *)
          Fn ("not", [Fn ("=", [Extract (m - 1, n, m, smt); bvones (m - n)])]),
          (* Otherwise, all the top bits must be zero *)
          Fn ("not", [Fn ("=", [Extract (m - 1, n, m, smt); bvzero (m - n)])])
        )
    in
    let* _ = if checked then overflow_check check else return () in
    return (Extract (n - 1, 0, m, smt))
  )

(* [unsigned_size n m exp] is much like signed_size, but it assumes
   that the bitvector is unsigned, so it either zero extends or
   truncates as required. *)
let unsigned_size ?max_value ?(checked = true) ~into:n ~from:m smt =
  if n = m then return smt
  else if n > m then return (Fn ("concat", [bvzero (n - m); smt]))
  else
    (* Ensure we don't overwrite any high bits when truncating *)
    let* _ =
      if checked then overflow_check (Fn ("not", [Fn ("=", [Extract (m - 1, n, m, smt); bvzero (m - n)])]))
      else return ()
    in
    return (Extract (n - 1, 0, m, smt))

(* We often need to create a SMT bitvector of a length sz with integer
   value x. [bvpint sz x] does this for positive integers, and [bvint sz x]
   does this for all integers. It's quite awkward because we
   don't have a very good way to get the binary representation of
   either an OCaml integer or a big integer. *)
let bvpint ?(loc = Parse_ast.Unknown) sz x =
  if Z.lt x Z.zero then Reporting.unreachable loc __POS__ "bvpint called on non-positive integer"
  else if Z.geq x (Z.shift_left (Z.of_int 1) sz) then
    raise
      (Reporting.err_general loc
         (Printf.sprintf "Could not create a %d-bit integer with value %s.\nTry increasing the maximum integer size." sz
            (Z.to_string x)
         )
      )
  else Bitvec_lit (Sail_lib.to_bits (Z.of_int sz) x)

let bvint sz x =
  if Z.lt x Z.zero then Fn ("bvadd", [Fn ("bvnot", [bvpint sz (Z.abs x)]); bvpint sz (Z.of_int 1)]) else bvpint sz x

(* [required_width n] is the required number of bits to losslessly
   represent an integer n *)
let required_width n =
  let rec required_width' n = if Z.equal n Z.zero then 1 else 1 + required_width' (Z.shift_right n 1) in
  required_width' (Z.abs n)

module type CONFIG = sig
  val max_unknown_integer_width : int
  val max_unknown_bitvector_width : int
  val max_unknown_generic_vector_length : int
  val union_ctyp_classify : Jib_compile.ctx -> ctyp -> bool
  val register_ref : string -> smt_exp
end

module type PRIMOP_GEN = sig
  val print_bits : Parse_ast.l -> ctyp -> string
  val string_of_bits : Parse_ast.l -> ctyp -> string
  val dec_str : Parse_ast.l -> ctyp -> string
  val hex_str : Parse_ast.l -> ctyp -> string
  val hex_str_upper : Parse_ast.l -> ctyp -> string
  val count_leading_zeros : Parse_ast.l -> int -> string
  val count_trailing_zeros : Parse_ast.l -> int -> string
  val fvector_store : Parse_ast.l -> int -> ctyp -> string
  val is_empty : Parse_ast.l -> ctyp -> string
  val hd : Parse_ast.l -> ctyp -> string
  val tl : Parse_ast.l -> ctyp -> string
  val eq_list : Parse_ast.l -> (cval -> cval -> smt_exp check_writer) -> ctyp -> ctyp -> string check_writer
end

let builtin_type_error fn cvals ret_ctyp_opt =
  let* l = current_location in
  let args = Util.string_of_list ", " (fun cval -> string_of_ctyp (cval_ctyp cval)) cvals in
  match ret_ctyp_opt with
  | Some ret_ctyp ->
      let message = Printf.sprintf "%s : (%s) -> %s" fn args (string_of_ctyp ret_ctyp) in
      raise (Reporting.err_todo l message)
  | None -> raise (Reporting.err_todo l (Printf.sprintf "%s : (%s)" fn args))

(* Bridge to the verified generators extracted from
   src/rocq/lib/Smt. Generators produce terms in the small language of
   SmtExp.v, which we lower here into [smt_exp].

   The Rocq term language allows zero-width bitvectors, which SMT-LIB
   does not, so the lowering removes them. It also lowers the
   non-SMT-LIB operations [Bvclz] and [Bvctz]. This lowering is not
   verified. *)
module Verified = struct
  module V = Extraction.SmtExp
  module VC = Extraction.SmtCtyp
  module VG = Extraction.SmtGen

  (* Jib types that the verified generators understand. [CT_sbits] is
     widened to [CT_lbits], as [jib_smt.ml] represents both the same
     way. *)
  let ctyp : ctyp -> VC.ctyp option = function
    | CT_lint -> Some VC.CT_lint
    | CT_fint n -> Some (VC.CT_fint (Z.of_int n))
    | CT_constant c -> Some (VC.CT_constant c)
    | CT_lbits | CT_sbits _ -> Some VC.CT_lbits
    | CT_fbits n -> Some (VC.CT_fbits (Z.of_int n))
    | CT_bool -> Some VC.CT_bool
    | _ -> None

  (* Count leading and trailing zeros by binary search, for widths
     that are a power of two. The result has width [ret_sz]. *)
  let rec lzcnt ret_sz sz smt =
    if sz = 1 then Ite (Fn ("=", [Extract (0, 0, sz, smt); bvzero 1]), bvint ret_sz Z.one, bvint ret_sz Z.zero)
    else (
      let hsz = sz / 2 in
      Ite
        ( Fn ("=", [Extract (sz - 1, hsz, sz, smt); bvzero hsz]),
          Fn ("bvadd", [bvint ret_sz (Z.of_int hsz); lzcnt ret_sz hsz (Extract (hsz - 1, 0, sz, smt))]),
          lzcnt ret_sz hsz (Extract (sz - 1, hsz, sz, smt))
        )
    )

  let rec tzcnt ret_sz sz smt =
    if sz = 1 then Ite (Fn ("=", [smt; bvzero 1]), bvint ret_sz Z.one, bvint ret_sz Z.zero)
    else (
      let hsz = sz / 2 in
      Ite
        ( Fn ("=", [Extract (hsz - 1, 0, sz, smt); bvzero hsz]),
          Fn ("bvadd", [bvint ret_sz (Z.of_int hsz); tzcnt ret_sz hsz (Extract (sz - 1, hsz, sz, smt))]),
          tzcnt ret_sz hsz (Extract (hsz - 1, 0, sz, smt))
        )
    )

  let rec next_power_of_two m n = if m >= n then m else next_power_of_two (2 * m) n

  (* The semantics of [Bvclz] and [Bvctz] in SmtExp.v: the count, as a
     bitvector of the same width [n > 0] as the argument. *)
  let clz n smt =
    let p = next_power_of_two 1 n in
    if p = n then lzcnt n n smt
    else Fn ("bvsub", [lzcnt n p (Fn ("concat", [bvzero (p - n); smt])); bvint n (Z.of_int (p - n))])

  let ctz n smt =
    let p = next_power_of_two 1 n in
    if p = n then tzcnt n n smt else tzcnt n p (Fn ("concat", [bvones (p - n); smt]))

  let binop_name = function
    | V.Bvadd -> "bvadd"
    | V.Bvsub -> "bvsub"
    | V.Bvmul -> "bvmul"
    | V.Bvand -> "bvand"
    | V.Bvor -> "bvor"
    | V.Bvxor -> "bvxor"
    | V.Bvshl -> "bvshl"
    | V.Bvlshr -> "bvlshr"
    | V.Bvashr -> "bvashr"
    | V.Bvudiv -> "bvudiv"
    | V.Bvurem -> "bvurem"
    | V.Bvsdiv -> "bvsdiv"
    | V.Bvsrem -> "bvsrem"

  let cmpop_name = function V.Bvult -> "bvult" | V.Bvule -> "bvule" | V.Bvslt -> "bvslt" | V.Bvsle -> "bvsle"

  (* Comparisons between zero-width bitvectors, which are all equal. *)
  let cmpop_empty = function V.Bvult | V.Bvslt -> false | V.Bvule | V.Bvsle -> true

  type sort = Bool | Bv of int | Sbv of int

  let sort_of_v : V.sort -> sort = function
    | V.SBool -> Bool
    | V.SBitVec n -> Bv (Z.to_int n)
    | V.SSbv n -> Sbv (Z.to_int n)

  let ill_sorted () = Reporting.unreachable Parse_ast.Unknown __POS__ "Verified SMT generator produced ill-sorted term"

  let width = function Bv n -> n | _ -> ill_sorted ()

  (* [lower args exp] returns the sort of [exp] together with its
     lowering. The lowering is [None] exactly when [exp] is a zero-width
     bitvector. [args] gives the sort and lowering of each variable. *)
  (* Raised when a term contains a variable-width bitvector whose maximum
     length is not the [CT_lbits] width, which has no SMT representation. *)
  exception Unsupported_sbv of int

  (* Generators build intermediate variable-width bitvectors of any
     maximum length, but only take them apart again, so we remove them:
     the length and contents of [Sbv_mk len contents] are [len] and
     [contents], and two such values are equal when their lengths and
     contents are (as the generators keep contents canonical). *)
  let rec simplify (exp : V.exp) : V.exp =
    match exp with
    | V.Bool_lit _ | V.Bitvec_lit _ | V.Var _ -> exp
    | V.Not e -> V.Not (simplify e)
    | V.And (e1, e2) -> V.And (simplify e1, simplify e2)
    | V.Or (e1, e2) -> V.Or (simplify e1, simplify e2)
    | V.Eq (e1, e2) -> (
        match (simplify e1, simplify e2) with
        | V.Sbv_mk (l1, c1), V.Sbv_mk (l2, c2) -> V.And (V.Eq (l1, l2), V.Eq (c1, c2))
        | e1, e2 -> V.Eq (e1, e2)
      )
    | V.Ite (c, t, e) -> V.Ite (simplify c, simplify t, simplify e)
    | V.Unop (op, e) -> V.Unop (op, simplify e)
    | V.Binop (op, e1, e2) -> V.Binop (op, simplify e1, simplify e2)
    | V.Cmp (op, e1, e2) -> V.Cmp (op, simplify e1, simplify e2)
    | V.Concat (e1, e2) -> V.Concat (simplify e1, simplify e2)
    | V.Extract (hi, lo, w, e) -> V.Extract (hi, lo, w, simplify e)
    | V.ZeroExtend (w, k, e) -> V.ZeroExtend (w, k, simplify e)
    | V.SignExtend (w, k, e) -> V.SignExtend (w, k, simplify e)
    | V.Sbv_mk (len, contents) -> V.Sbv_mk (simplify len, simplify contents)
    | V.Sbv_len e -> (
        match simplify e with V.Sbv_mk (len, _) -> len | e -> V.Sbv_len e
      )
    | V.Sbv_contents e -> (
        match simplify e with V.Sbv_mk (_, contents) -> contents | e -> V.Sbv_contents e
      )

  let rec lower ~lbits (args : (sort * smt_exp option) array) (exp : V.exp) : sort * smt_exp option =
    let lw e = lower ~lbits args e in
    let some e = match e with Some e -> e | None -> ill_sorted () in
    let bool e = match lw e with Bool, Some e -> e | _ -> ill_sorted () in
    match exp with
    | V.Bool_lit b -> (Bool, Some (Bool_lit b))
    | V.Bitvec_lit (n, b) ->
        let n = Z.to_int n in
        ( Bv n,
          if n = 0 then None else Some (Bitvec_lit (Sail_lib.to_bits (Z.of_int n) b.Extraction.Definitions.bv_unsigned))
        )
    | V.Var x -> args.(Z.to_int x)
    | V.Not e -> (Bool, Some (Fn ("not", [bool e])))
    | V.And (e1, e2) -> (Bool, Some (Fn ("and", [bool e1; bool e2])))
    | V.Or (e1, e2) -> (Bool, Some (Fn ("or", [bool e1; bool e2])))
    | V.Eq (e1, e2) -> (
        match (lw e1, lw e2) with
        | (_, None), (_, None) -> (Bool, Some (Bool_lit true))
        | (_, Some e1), (_, Some e2) -> (Bool, Some (Fn ("=", [e1; e2])))
        | _ -> ill_sorted ()
      )
    | V.Ite (c, t, e) -> (
        let c = bool c in
        match (lw t, lw e) with
        | (s, None), (_, None) -> (s, None)
        | (s, Some t), (_, Some e) -> (s, Some (Ite (c, t, e)))
        | _ -> ill_sorted ()
      )
    | V.Unop (op, e) -> (
        match lw e with
        | s, None -> (s, None)
        | s, Some e ->
            let n = width s in
            ( s,
              Some
                ( match op with
                | V.Bvnot -> Fn ("bvnot", [e])
                | V.Bvneg -> Fn ("bvneg", [e])
                | V.Bvclz -> clz n e
                | V.Bvctz -> ctz n e
                )
            )
      )
    | V.Binop (op, e1, e2) -> (
        match (lw e1, lw e2) with
        | (s, None), (_, None) -> (s, None)
        | (s, Some e1), (_, Some e2) -> (s, Some (Fn (binop_name op, [e1; e2])))
        | _ -> ill_sorted ()
      )
    | V.Cmp (op, e1, e2) -> (
        match (lw e1, lw e2) with
        | (_, None), (_, None) -> (Bool, Some (Bool_lit (cmpop_empty op)))
        | (_, Some e1), (_, Some e2) -> (Bool, Some (Fn (cmpop_name op, [e1; e2])))
        | _ -> ill_sorted ()
      )
    | V.Concat (e1, e2) -> (
        let s1, e1 = lw e1 in
        let s2, e2 = lw e2 in
        let s = Bv (width s1 + width s2) in
        match (e1, e2) with None, e | e, None -> (s, e) | Some e1, Some e2 -> (s, Some (Fn ("concat", [e1; e2])))
      )
    | V.Extract (hi, lo, w, e) ->
        let hi = Z.to_int hi and lo = Z.to_int lo and w = Z.to_int w in
        (Bv (hi - lo + 1), Some (Extract (hi, lo, w, some (snd (lw e)))))
    | V.ZeroExtend (w, k, e) | V.SignExtend (w, k, e) -> (
        let w = Z.to_int w and k = Z.to_int k in
        let signed = match exp with V.SignExtend _ -> true | _ -> false in
        match snd (lw e) with
        | _ when w = 0 -> (Bv 0, None)
        (* Both extensions of a zero-width bitvector are zero *)
        | None -> (Bv w, Some (bvzero w))
        | Some e when k = 0 -> (Bv w, Some e)
        | Some e -> (Bv w, Some (if signed then SignExtend (w, k, e) else ZeroExtend (w, k, e)))
      )
    | V.Sbv_mk (len, contents) ->
        let s, contents = lw contents in
        if width s <> lbits then raise (Unsupported_sbv (width s));
        (Sbv (width s), Some (Fn ("Bits", [some (snd (lw len)); some contents])))
    | V.Sbv_len e -> (
        match lw e with
        | Sbv n, Some e -> (Bv (Z.to_int (V.required_width (Z.of_int n))), Some (Fn ("len", [e])))
        | _ -> ill_sorted ()
      )
    | V.Sbv_contents e -> (
        match lw e with Sbv n, Some e -> (Bv n, Some (Fn ("contents", [e]))) | _ -> ill_sorted ()
      )
end

type undefined_mode = Undefined_zeros | Undefined_bits | Undefined_disable

module Make (Config : CONFIG) (Primop_gen : PRIMOP_GEN) = struct
  let lint_size = Config.max_unknown_integer_width
  let lbits_size = Config.max_unknown_bitvector_width
  let lbits_index = required_width (Z.of_int lbits_size)

  let int_size = function
    | CT_constant n -> required_width n
    | CT_fint sz -> sz
    | CT_lint -> lint_size
    | _ -> Reporting.unreachable Parse_ast.Unknown __POS__ "Argument to int_size must be an integer type"

  let bv_size = function
    | CT_fbits sz | CT_sbits sz -> sz
    | CT_lbits -> lbits_size
    | _ -> Reporting.unreachable Parse_ast.Unknown __POS__ "Argument to bv_size must be a bitvector type"

  let generic_vector_length = function
    | CT_fvector (n, _) -> n
    | CT_vector _ -> Config.max_unknown_generic_vector_length
    | _ ->
        Reporting.unreachable Parse_ast.Unknown __POS__
          "Argument to generic_vector_length must be a generic vector type"

  let literal vl ctyp =
    let open Ast in
    match (vl, ctyp) with
    | V_bitvector bv, CT_fbits n -> unsigned_size ~into:n ~from:(bv_length bv) (Bitvec_lit bv)
    | V_member id, _ -> return (Member id)
    | V_bool b, _ -> return (Bool_lit b)
    | V_int n, CT_constant m -> return (bvint (required_width n) n)
    | V_int n, CT_fint sz -> return (bvint sz n)
    | V_int n, CT_lint -> return (bvint Config.max_unknown_integer_width n)
    | V_unit, _ -> return Unit
    | V_string str, _ ->
        let* _ = string_used in
        return (String_lit str)
    | V_real q, _ ->
        let* _ = real_used in
        let str = Q.to_string (Util.Rational.from_rocq q) in
        return (if str.[0] = '-' then Fn ("-", [Real_lit (String.sub str 1 (String.length str - 1))]) else Real_lit str)
    | V_ref id, _ -> return (Config.register_ref (string_of_id id))
    | _ ->
        let* l = current_location in
        Reporting.unreachable l __POS__
          ("Cannot translate literal to SMT: " ^ string_of_value vl ^ " : " ^ string_of_ctyp ctyp)

  let smt_cval_call op args =
    match (op, args) with
    | Bnot, [arg] -> Fn ("not", [arg])
    | Bor, [arg] -> arg
    | Bor, args -> smt_disj args
    | Band, [arg] -> arg
    | Band, args -> smt_conj args
    | Eq, args -> Fn ("=", args)
    | Neq, args -> Fn ("not", [Fn ("=", args)])
    | Ilt, [lhs; rhs] -> Fn ("bvslt", [lhs; rhs])
    | Ilteq, [lhs; rhs] -> Fn ("bvsle", [lhs; rhs])
    | Igt, [lhs; rhs] -> Fn ("bvsgt", [lhs; rhs])
    | Igteq, [lhs; rhs] -> Fn ("bvsge", [lhs; rhs])
    | Iadd, args -> Fn ("bvadd", args)
    | Isub, args -> Fn ("bvsub", args)
    | Imul, args -> Fn ("bvmul", args)
    | Itdiv, args -> Fn ("bvsdiv", args)
    | Itmod, args -> Fn ("bvsrem", args)
    | Bvnot, args -> Fn ("bvnot", args)
    | Bvor, args -> Fn ("bvor", args)
    | Bvand, args -> Fn ("bvand", args)
    | Bvxor, args -> Fn ("bvxor", args)
    | Bvadd, args -> Fn ("bvadd", args)
    | Bvsub, args -> Fn ("bvsub", args)
    | Concat, args -> Fn ("concat", args)
    | Ite, [i; t; e] -> Ite (i, t, e)
    | Zero_extend _, _ -> failwith "ZE"
    | Sign_extend _, _ -> failwith "SE"
    | Slice _, _ -> failwith "slice"
    | Sslice _, _ -> failwith "sslice"
    | Set_slice, _ -> failwith "set_slice"
    | Replicate _, _ -> failwith "replicate"
    | List_hd, [arg] -> Fn ("hd", [arg])
    | op, _ -> failwith (string_of_op op)

  let smt_conversion ~into:to_ctyp ~from:from_ctyp x =
    match (from_ctyp, to_ctyp) with
    | _, _ when ctyp_equal from_ctyp to_ctyp -> return x
    | _, CT_constant c -> return (bvint (required_width c) c)
    | CT_constant c, CT_fint sz -> return (bvint sz c)
    | CT_constant c, CT_lint -> return (bvint lint_size c)
    | CT_fint sz, CT_lint -> signed_size ~into:lint_size ~from:sz x
    | CT_lint, CT_fint sz -> signed_size ~into:sz ~from:lint_size x
    | CT_lint, CT_fbits n -> signed_size ~into:n ~from:lint_size x
    | CT_lint, CT_lbits ->
        let* x = signed_size ~into:lbits_size ~from:lint_size x in
        return (Fn ("Bits", [bvint lbits_index (Z.of_int lint_size); x]))
    | CT_fint n, CT_lbits ->
        let* x = signed_size ~into:lbits_size ~from:n x in
        return (Fn ("Bits", [bvint lbits_index (Z.of_int n); x]))
    | CT_fint n, CT_fint m -> signed_size ~into:m ~from:n x
    | CT_lbits, CT_fbits n -> unsigned_size ~into:n ~from:lbits_size (Fn ("contents", [x]))
    | CT_fbits n, CT_fbits m -> unsigned_size ~into:m ~from:n x
    | CT_fbits n, CT_lbits ->
        let* x = unsigned_size ~into:lbits_size ~from:n x in
        return (Fn ("Bits", [bvint lbits_index (Z.of_int n); x]))
    | CT_fvector _, CT_vector _ -> return x
    | CT_vector _, CT_fvector _ -> return x
    | _, _ ->
        let* l = current_location in
        Reporting.unreachable l __POS__
          (Printf.sprintf "Cannot perform conversion from %s to %s" (string_of_ctyp from_ctyp) (string_of_ctyp to_ctyp))

  let rec smt_cval cval =
    match cval_ctyp cval with
    | CT_constant n -> return (bvint (required_width n) n)
    | _ -> (
        match cval with
        | V_lit (vl, ctyp) -> literal vl ctyp
        | V_undef ctyp ->
            let* l = current_location in
            Reporting.unreachable l __POS__
              ("Cannot translate undefined value of type " ^ string_of_ctyp ctyp ^ " to SMT")
        | V_id (id, _) -> return (Var id)
        | V_call (List_hd, [arg]) ->
            let* l = current_location in
            let op = Primop_gen.hd l (cval_ctyp arg) in
            let* arg = smt_cval arg in
            return (Hd (op, arg))
        | V_call (List_tl, [arg]) ->
            let* l = current_location in
            let op = Primop_gen.tl l (cval_ctyp arg) in
            let* arg = smt_cval arg in
            return (Tl (op, arg))
        | V_call (List_is_empty, [arg]) ->
            let* l = current_location in
            let op = Primop_gen.is_empty l (cval_ctyp arg) in
            let* arg = smt_cval arg in
            return (Fn (op, [arg]))
        | V_call (Index i, [vec]) -> (
            let* l = current_location in
            match cval_ctyp vec with
            | CT_fvector (len, _) ->
                let* vec = smt_cval vec in
                let* i =
                  bind
                    (smt_cval (V_lit (V_int (Z.of_int i), CT_fint 64)))
                    (unsigned_size ~checked:false ~into:(required_width (Z.of_int (len - 1)) - 1) ~from:64)
                in
                return (Fn ("select", [vec; i]))
            | _ -> Reporting.unreachable l __POS__ "Index for non-fixed-vector type found"
          )
        | V_call (op, args) -> (
            match (op, args) with
            | Slice width, [vec; offset] ->
                let* vec_smt = smt_cval vec in
                let sz = bv_size (cval_ctyp vec) in
                let* offset_smt = smt_cval offset in
                let* offset_ext = unsigned_size ~into:sz ~from:(int_size (cval_ctyp offset)) offset_smt in
                return (Extract (width - 1, 0, sz, bvlshr vec_smt offset_ext))
            | _ ->
                let* args = mapM smt_cval args in
                return (smt_cval_call op args)
          )
        | V_ctor_kind (union, (ctor, _)) ->
            let* union = smt_cval union in
            return (Fn ("not", [Tester (ctor, union)]))
        | V_ctor_unwrap (union, (ctor, _), ctyp) ->
            let union_ctyp = cval_ctyp union in
            let* union = smt_cval union in
            let* ctx = get_context in
            return (Unwrap (ctor, Config.union_ctyp_classify ctx union_ctyp, union))
        | V_field (record, field, _) -> (
            match cval_ctyp record with
            | CT_struct (struct_id, _) ->
                let* record = smt_cval record in
                return (Field (struct_id, field, record))
            | _ ->
                let* l = current_location in
                Reporting.unreachable l __POS__ "Field for non-struct type found"
          )
        | V_struct (fields, ctyp) ->
            let* l = current_location in
            let* ctx = get_context in
            let struct_id, field_ctyp = Jib_compile.struct_fields l ctx ctyp in
            let* fields =
              mapM
                (fun (field_id, field) ->
                  let* smt = smt_cval field in
                  let* smt = smt_conversion ~into:(field_ctyp field_id) ~from:(cval_ctyp field) smt in
                  return (field_id, smt)
                )
                fields
            in
            return (Struct (struct_id, fields))
        | V_tuple _ | V_tuple_member _ ->
            let* l = current_location in
            Reporting.unreachable l __POS__ "Found tuple value, which should have been removed before SMT generation"
      )

  let verified_config =
    { Verified.VC.cfg_lint_width = Z.of_int lint_size; Verified.VC.cfg_lbits_width = Z.of_int lbits_size }

  (* Run a verified generator from src/rocq/lib/Smt. Returns [None]
     if the argument or return types are not supported, or if the
     generator returns [Error], so the caller can fall back to another
     implementation. Overflow checks from the generator are added with
     [overflow_check]. *)
  let verified_primop (gen : Extraction.SmtGen.generator) args ret_ctyp =
    let open Verified in
    match (Util.option_all (List.map (fun v -> ctyp (cval_ctyp v)) args), ctyp ret_ctyp) with
    | Some ctyps, Some ret_vctyp -> (
        let vars = List.mapi (fun i _ -> V.Var (Z.of_int i)) args in
        match gen verified_config ctyps ret_vctyp vars with
        | VG.Ok (exp, checks) ->
            let exp = simplify exp in
            let checks = List.map simplify checks in
            let arg_sorts = List.map (fun vctyp -> sort_of_v (VC.ctyp_sort verified_config vctyp)) ctyps in
            (* Check that the result can be lowered, using placeholders for the arguments *)
            let dummy_args =
              Array.of_list (List.map (fun sort -> (sort, match sort with Bv 0 -> None | _ -> Some Unit)) arg_sorts)
            in
            let lowerable =
              try
                List.iter (fun e -> ignore (lower ~lbits:lbits_size dummy_args e)) (exp :: checks);
                true
              with Unsupported_sbv _ -> false
            in
            if not lowerable then None
            else
              Some
                (let* smt_args =
                   mapM
                     (fun (arg, vctyp) ->
                       match sort_of_v (VC.ctyp_sort verified_config vctyp) with
                       | Bv 0 -> return (Bv 0, None)
                       | sort ->
                           let* smt = smt_cval arg in
                           return (sort, Some smt)
                     )
                     (List.combine args ctyps)
                 in
                 let smt_args = Array.of_list smt_args in
                 let* _ =
                   iterM
                     (fun check ->
                       match lower ~lbits:lbits_size smt_args check with
                       | Bool, Some check -> overflow_check check
                       | _ -> ill_sorted ()
                     )
                     checks
                 in
                 match lower ~lbits:lbits_size smt_args exp with
                 | _, Some smt -> return smt
                 | _, None -> return (Bitvec_lit (Sail_lib.zeros Z.zero))
                )
        | VG.Error _ -> None
      )
    | _ -> None

  let verified gen fallback args ret_ctyp =
    match verified_primop gen args ret_ctyp with Some m -> m | None -> fallback args ret_ctyp

  let verified_builtin gen fallback = Some (verified gen fallback)

  (* Every bitvector and integer lowering is handled by a verified
     generator, so failing to use one is a type error. *)
  let verified_only name gen = verified_builtin gen (fun args ret_ctyp -> builtin_type_error name args (Some ret_ctyp))

  let verified_arity () = Reporting.unreachable Parse_ast.Unknown __POS__ "Verified primitive with incorrect arity"

  let verified1 gen fallback v ret_ctyp =
    verified gen
      (fun args ret_ctyp -> match args with [v] -> fallback v ret_ctyp | _ -> verified_arity ())
      [v] ret_ctyp

  let verified2 gen fallback v1 v2 ret_ctyp =
    verified gen
      (fun args ret_ctyp -> match args with [v1; v2] -> fallback v1 v2 ret_ctyp | _ -> verified_arity ())
      [v1; v2] ret_ctyp

  let verified3 gen fallback v1 v2 v3 ret_ctyp =
    verified gen
      (fun args ret_ctyp -> match args with [v1; v2; v3] -> fallback v1 v2 v3 ret_ctyp | _ -> verified_arity ())
      [v1; v2; v3] ret_ctyp

  (* Comparisons are always generated at return type [CT_bool]. *)
  let verified_comparison gen name v1 v2 =
    verified2 gen (fun v1 v2 _ -> builtin_type_error name [v1; v2] None) v1 v2 CT_bool

  let bvmask len =
    let all_ones = bvones lbits_size in
    let shift = Fn ("concat", [bvzero (lbits_size - lbits_index); len]) in
    bvnot (bvshl all_ones shift)

  let wf_lbits bv =
    let mask = bvnot (bvmask (Fn ("len", [bv]))) in
    Fn ("=", [bvand mask (Fn ("contents", [bv])); bvzero lbits_size])

  (* Bitvector lengths are verified; this is the fallback for generic vectors. *)
  let builtin_vector_length v ret_ctyp =
    match cval_ctyp v with
    | CT_fvector (len, _) -> return (bvpint (int_size ret_ctyp) (Z.of_int len))
    | CT_vector _ ->
        let* v = smt_cval v in
        return (Fn ("vlen", [v]))
    | _ -> builtin_type_error "length" [v] (Some ret_ctyp)

  let builtin_eq_bits = verified_comparison Extraction.SmtBits.gen_eq_bits "eq_bits"
  let builtin_neq_bits = verified_comparison Extraction.SmtBits.gen_neq_bits "neq_bits"

  (* Bitvector accesses are verified; this is the fallback for generic vectors. *)
  let builtin_generic_vector_access vec i ret_ctyp =
    match (cval_ctyp vec, cval_ctyp i) with
    | CT_fvector (len, _), i_ctyp ->
        let* vec = smt_cval vec in
        let* i =
          bind (smt_cval i)
            (unsigned_size ~checked:false ~into:(required_width (Z.of_int (len - 1)) - 1) ~from:(int_size i_ctyp))
        in
        return (Fn ("select", [vec; i]))
    | CT_vector _, i_ctyp ->
        let* vec = smt_cval vec in
        let* i = bind (smt_cval i) (unsigned_size ~checked:false ~into:32 ~from:(int_size i_ctyp)) in
        return (Fn ("vaccess", [vec; i]))
    | _ -> builtin_type_error "vector_access" [vec; i] (Some ret_ctyp)

  (* Bitvector updates are verified; this is the fallback for generic vectors. *)
  let builtin_generic_vector_update vec i x ret_ctyp =
    match (cval_ctyp vec, cval_ctyp i, cval_ctyp x, ret_ctyp) with
    | CT_fvector (len, ctyp), i_ctyp, _, CT_fvector (len_out, _) ->
        assert (len = len_out);
        let* l = current_location in
        let store_fn = Primop_gen.fvector_store l len ctyp in
        let* vec = smt_cval vec in
        let* x = bind (smt_cval x) (smt_conversion ~into:ctyp ~from:(cval_ctyp x)) in
        let* i =
          bind (smt_cval i)
            (unsigned_size ~checked:false ~into:(required_width (Z.of_int (len - 1)) - 1) ~from:(int_size i_ctyp))
        in
        return (Store (Fixed (len, ctyp), store_fn, vec, i, x))
    | CT_vector _, i_ctyp, _, CT_vector _ ->
        let* vec = smt_cval vec in
        let* i = bind (smt_cval i) (unsigned_size ~checked:false ~into:32 ~from:(int_size i_ctyp)) in
        let* x = smt_cval x in
        return (Fn ("vupdate", [vec; i; x]))
    | _ -> builtin_type_error "vector_update" [vec; i; x] (Some ret_ctyp)

  let builtin_vector_update vec i x ret_ctyp =
    verified3 Extraction.SmtIndex.gen_vector_update builtin_generic_vector_update vec i x ret_ctyp

  let rec builtin_eq_anything x y =
    match (cval_ctyp x, cval_ctyp y) with
    | (CT_struct _ as xt), (CT_struct _ as yt) ->
        let* l = current_location in
        let* ctx = get_context in
        let xfields = Jib_compile.struct_field_bindings l ctx xt |> snd |> Bindings.bindings in
        let yfields = Jib_compile.struct_field_bindings l ctx yt |> snd |> Bindings.bindings in
        let* fields =
          if List.compare_lengths xfields yfields <> 0 then
            Reporting.unreachable l __POS__ "Tried comparing struct with different number of fields"
          else
            List.map2
              (fun (f1, ctyp1) (f2, ctyp2) ->
                if Id.compare f1 f2 <> 0 then
                  Reporting.unreachable l __POS__ "Tried comparing struct with different fields"
                else builtin_eq_anything (V_field (x, f1, ctyp1)) (V_field (y, f2, ctyp2))
              )
              xfields yfields
            |> sequence
        in
        return (Fn ("and", fields))
    | (CT_variant _ as xt), (CT_variant _ as yt) ->
        let* l = current_location in
        let* ctx = get_context in
        let xctors = Jib_compile.variant_constructor_bindings l ctx xt |> snd |> Bindings.bindings in
        let yctors = Jib_compile.variant_constructor_bindings l ctx yt |> snd |> Bindings.bindings in
        let* constructors =
          if List.compare_lengths xctors yctors <> 0 then
            Reporting.unreachable l __POS__ "Tried comparing unions with different number of constructors"
          else
            List.map2
              (fun (f1, ctyp1) (f2, ctyp2) ->
                if Id.compare f1 f2 <> 0 then
                  Reporting.unreachable l __POS__ "Tried comparing union with different constructors"
                else
                  let* xsmt = smt_cval x in
                  let* ysmt = smt_cval y in
                  let same_ctor = Fn ("and", [Tester (f1, xsmt); Tester (f2, ysmt)]) in
                  let* ctor_cmp =
                    builtin_eq_anything (V_ctor_unwrap (x, (f1, []), ctyp1)) (V_ctor_unwrap (y, (f2, []), ctyp2))
                  in
                  return (Fn ("and", [same_ctor; ctor_cmp]))
              )
              xctors yctors
            |> sequence
        in
        return (Fn ("or", constructors))
    | (CT_fbits _ | CT_lbits), (CT_fbits _ | CT_lbits) -> builtin_eq_bits x y
    | CT_bool, CT_bool ->
        let* x = smt_cval x in
        let* y = smt_cval y in
        return (Fn ("=", [x; y]))
    | (CT_constant _ | CT_fint _ | CT_lint), (CT_constant _ | CT_fint _ | CT_lint) ->
        verified_comparison Extraction.SmtInt.gen_eq_int "eq_int" x y
    | CT_unit, CT_unit -> return (Bool_lit true)
    | CT_enum _, CT_enum _ ->
        let* x = smt_cval x in
        let* y = smt_cval y in
        return (Fn ("=", [x; y]))
    | CT_fvector (n, _), CT_fvector (m, _) ->
        if n <> m then return (Bool_lit false)
        else
          let* x = smt_cval x in
          let* y = smt_cval y in
          return
            (Fn
               ( "and",
                 List.init n (fun i ->
                     let i = bvpint (required_width (Z.of_int (n - 1)) - 1) (Z.of_int i) in
                     Fn ("=", [Fn ("select", [x; i]); Fn ("select", [y; i])])
                 )
               )
            )
    | CT_list ctyp1, CT_list ctyp2 ->
        let* l = current_location in
        let* x = smt_cval x in
        let* y = smt_cval y in
        let* f = Primop_gen.eq_list l builtin_eq_anything ctyp1 ctyp2 in
        return (Fn (f, [x; y]))
    | _, _ -> builtin_type_error "eq_anything" [x; y] None

  let builtin_vector_init len elem ret_ctyp =
    match ret_ctyp with
    | CT_fvector (len, elem_ctyp) ->
        let* smt = smt_cval elem in
        let* smt = smt_conversion ~into:elem_ctyp ~from:(cval_ctyp elem) smt in
        return (Fn ("Array", List.init len (fun _ -> smt)))
    | _ -> builtin_type_error "vector_init" [len; elem] (Some ret_ctyp)

  let unary_smt op v _ =
    let* smt = smt_cval v in
    return (Fn (op, [smt]))

  let binary_smt op v1 v2 _ =
    let* smt1 = smt_cval v1 in
    let* smt2 = smt_cval v2 in
    return (Fn (op, [smt1; smt2]))

  let arity_error =
    let* l = current_location in
    raise (Reporting.unreachable l __POS__ "Trying to generate primitive with incorrect number of arguments")

  let unary_primop f = Some (fun args ret_ctyp -> match args with [v] -> f v ret_ctyp | _ -> arity_error)

  let unary_primop_simple f = Some (fun args _ -> match args with [v] -> f v | _ -> arity_error)

  let binary_primop f = Some (fun args ret_ctyp -> match args with [v1; v2] -> f v1 v2 ret_ctyp | _ -> arity_error)

  let binary_primop_simple f = Some (fun args _ -> match args with [v1; v2] -> f v1 v2 | _ -> arity_error)

  let ternary_primop f =
    Some (fun args ret_ctyp -> match args with [v1; v2; v3] -> f v1 v2 v3 ret_ctyp | _ -> arity_error)

  let builtin ?(allow_io = true) ?(undefined = Undefined_disable) = function
    | "eq_bit" -> verified_only "eq_bit" Extraction.SmtBits.gen_eq_bits
    | "eq_bool" -> verified_only "eq_bool" Extraction.SmtPrims.gen_eq_bool
    | "eq_string" -> binary_primop (binary_smt "=")
    | "eq_int" -> binary_primop_simple (verified_comparison Extraction.SmtInt.gen_eq_int "eq_int")
    | "not" -> unary_primop (unary_smt "not")
    | "lt" -> binary_primop_simple (verified_comparison Extraction.SmtInt.gen_lt "lt")
    | "lteq" -> binary_primop_simple (verified_comparison Extraction.SmtInt.gen_lteq "lteq")
    | "gt" -> binary_primop_simple (verified_comparison Extraction.SmtInt.gen_gt "gt")
    | "gteq" -> binary_primop_simple (verified_comparison Extraction.SmtInt.gen_gteq "gteq")
    | "add_int" -> verified_only "add_int" Extraction.SmtInt.gen_add_int
    | "sub_int" -> verified_only "sub_int" Extraction.SmtInt.gen_sub_int
    | "mult_int" -> verified_only "mult_int" Extraction.SmtInt.gen_mult_int
    | "neg_int" -> verified_only "neg_int" Extraction.SmtInt.gen_neg_int
    | "abs_int" -> verified_only "abs_int" Extraction.SmtInt.gen_abs_int
    | "sub_nat" -> verified_only "sub_nat" Extraction.SmtInt.gen_sub_nat
    | "max_int" -> verified_only "max_int" Extraction.SmtInt.gen_max_int
    | "min_int" -> verified_only "min_int" Extraction.SmtInt.gen_min_int
    | "tdiv_int" -> verified_only "tdiv_int" Extraction.SmtInt.gen_tdiv_int
    | "tmod_int" -> verified_only "tmod_int" Extraction.SmtInt.gen_tmod_int
    | "ediv_int" -> verified_only "ediv_int" Extraction.SmtInt.gen_ediv_int
    | "emod_int" -> verified_only "emod_int" Extraction.SmtInt.gen_emod_int
    | "pow2" -> verified_only "pow2" Extraction.SmtInt.gen_pow2
    | ("shl_int" | "shl_mach_int") as name -> verified_only name Extraction.SmtInt.gen_shl_int
    | ("shr_int" | "shr_mach_int") as name -> verified_only name Extraction.SmtInt.gen_shr_int
    | "zeros" -> verified_only "zeros" Extraction.SmtExtend.gen_zeros
    | "ones" -> verified_only "ones" Extraction.SmtExtend.gen_ones
    | "zero_extend" -> verified_only "zero_extend" Extraction.SmtExtend.gen_zero_extend
    | "sign_extend" -> verified_only "sign_extend" Extraction.SmtExtend.gen_sign_extend
    | "sail_signed" -> verified_only "sail_signed" Extraction.SmtConv.gen_signed
    | "sail_unsigned" -> verified_only "sail_unsigned" Extraction.SmtConv.gen_unsigned
    | "slice" -> verified_only "slice" Extraction.SmtIndex.gen_slice
    | "slice_inc" -> verified_only "slice_inc" Extraction.SmtIndex.gen_slice_inc
    | "add_bits" -> verified_only "add_bits" Extraction.SmtBits.gen_add_bits
    | "add_bits_int" -> verified_only "add_bits_int" Extraction.SmtBits.gen_add_bits_int
    | "sub_bits" -> verified_only "sub_bits" Extraction.SmtBits.gen_sub_bits
    | "sub_bits_int" -> verified_only "sub_bits_int" Extraction.SmtBits.gen_sub_bits_int
    | "append" | "append_64" -> verified_only "append" Extraction.SmtExtend.gen_append
    | "get_slice_int" -> verified_only "get_slice_int" Extraction.SmtConv.gen_get_slice_int
    | "eq_bits" -> binary_primop_simple builtin_eq_bits
    | "neq_bits" -> binary_primop_simple builtin_neq_bits
    | "not_bits" -> verified_only "not_bits" Extraction.SmtBits.gen_not_bits
    | "sail_truncate" -> verified_only "sail_truncate" Extraction.SmtExtend.gen_truncate
    | "sail_truncateLSB" -> verified_only "sail_truncateLSB" Extraction.SmtExtend.gen_truncateLSB
    | "shiftl" -> verified_only "shiftl" Extraction.SmtShift.gen_shiftl
    | "shiftr" -> verified_only "shiftr" Extraction.SmtShift.gen_shiftr
    | "arith_shiftr" -> verified_only "arith_shiftr" Extraction.SmtShift.gen_arith_shiftr
    | "shift_bits_left" -> verified_only "shift_bits_left" Extraction.SmtShift.gen_shift_bits_left
    | "shift_bits_right" -> verified_only "shift_bits_right" Extraction.SmtShift.gen_shift_bits_right
    | "and_bits" -> verified_only "and_bits" Extraction.SmtBits.gen_and_bits
    | "or_bits" -> verified_only "or_bits" Extraction.SmtBits.gen_or_bits
    | "xor_bits" -> verified_only "xor_bits" Extraction.SmtBits.gen_xor_bits
    | "vector_init" -> binary_primop builtin_vector_init
    | "bitvector_access" -> binary_primop (verified2 Extraction.SmtIndex.gen_vector_access builtin_generic_vector_access)
    | "bitvector_access_inc" -> verified_only "vector_access_inc" Extraction.SmtIndex.gen_vector_access_inc
    | "vector_access" -> binary_primop (verified2 Extraction.SmtIndex.gen_vector_access builtin_generic_vector_access)
    | "vector_access_inc" -> verified_only "vector_access_inc" Extraction.SmtIndex.gen_vector_access_inc
    | "vector_subrange" -> verified_only "vector_subrange" Extraction.SmtIndex.gen_vector_subrange
    | "vector_subrange_inc" -> verified_only "vector_subrange_inc" Extraction.SmtIndex.gen_vector_subrange_inc
    | "vector_update" -> ternary_primop builtin_vector_update
    | "vector_update_inc" -> verified_only "vector_update_inc" Extraction.SmtIndex.gen_vector_update_inc
    | "vector_update_subrange" -> verified_only "vector_update_subrange" Extraction.SmtIndex.gen_vector_update_subrange
    | "vector_update_subrange_inc" ->
        verified_only "vector_update_subrange_inc" Extraction.SmtIndex.gen_vector_update_subrange_inc
    | "length" -> unary_primop (verified1 Extraction.SmtBits.gen_length builtin_vector_length)
    | "replicate_bits" -> verified_only "replicate_bits" Extraction.SmtIndex.gen_replicate_bits
    | "count_leading_zeros" -> verified_only "count_leading_zeros" Extraction.SmtConv.gen_count_leading_zeros
    | "count_trailing_zeros" -> verified_only "count_trailing_zeros" Extraction.SmtConv.gen_count_trailing_zeros
    | "set_slice" -> verified_only "set_slice_bits" Extraction.SmtConv.gen_set_slice
    | "set_slice_int" -> verified_only "set_slice_int" Extraction.SmtConv.gen_set_slice_int
    | "eq_real" -> binary_primop (binary_smt "=")
    | "neg_real" -> unary_primop (unary_smt "-")
    | "add_real" -> binary_primop (binary_smt "+")
    | "sub_real" -> binary_primop (binary_smt "-")
    | "mult_real" -> binary_primop (binary_smt "*")
    | "div_real" -> binary_primop (binary_smt "/")
    | "lt_real" -> binary_primop (binary_smt "<")
    | "gt_real" -> binary_primop (binary_smt ">")
    | "lteq_real" -> binary_primop (binary_smt "<=")
    | "gteq_real" -> binary_primop (binary_smt ">=")
    | "concat_str" ->
        binary_primop_simple (fun str1 str2 ->
            let* str1 = smt_cval str1 in
            let* str2 = smt_cval str2 in
            return (Fn ("str.++", [str1; str2]))
        )
    | "print_bits" when allow_io ->
        binary_primop_simple (fun str bv ->
            let* l = current_location in
            let op = Primop_gen.print_bits l (cval_ctyp bv) in
            let* str = smt_cval str in
            let* bv = smt_cval bv in
            return (Fn (op, [str; bv]))
        )
    | "string_of_bits" ->
        unary_primop_simple (fun bv ->
            let* l = current_location in
            let op = Primop_gen.string_of_bits l (cval_ctyp bv) in
            let* bv = smt_cval bv in
            return (Fn (op, [bv]))
        )
    | "dec_str" ->
        unary_primop_simple (fun bv ->
            let* l = current_location in
            let op = Primop_gen.dec_str l (cval_ctyp bv) in
            let* bv = smt_cval bv in
            return (Fn (op, [bv]))
        )
    | "hex_str" ->
        unary_primop_simple (fun bv ->
            let* l = current_location in
            let op = Primop_gen.hex_str l (cval_ctyp bv) in
            let* bv = smt_cval bv in
            return (Fn (op, [bv]))
        )
    | "hex_str_upper" ->
        unary_primop_simple (fun bv ->
            let* l = current_location in
            let op = Primop_gen.hex_str_upper l (cval_ctyp bv) in
            let* bv = smt_cval bv in
            return (Fn (op, [bv]))
        )
    | "sail_assert" when allow_io ->
        binary_primop_simple (fun b msg ->
            let* b = smt_cval b in
            let* msg = smt_cval msg in
            return (Fn ("sail_assert", [b; msg]))
        )
    | "reg_deref" when allow_io ->
        unary_primop_simple (fun reg_ref ->
            match cval_ctyp reg_ref with
            | CT_ref ctyp ->
                let* reg_ref = smt_cval reg_ref in
                let op = "sail_reg_deref_" ^ Util.zencode_string (string_of_ctyp ctyp) in
                return (Fn (op, [reg_ref]))
            | _ ->
                let* l = current_location in
                Reporting.unreachable l __POS__ "reg_deref given non register reference"
        )
    | "sail_cons" ->
        binary_primop_simple (fun x xs ->
            let* x = smt_cval x in
            let* xs = smt_cval xs in
            return (Fn ("cons", [x; xs]))
        )
    | "eq_anything" -> binary_primop_simple builtin_eq_anything
    | "id" -> unary_primop_simple smt_cval
    | _ -> None
end
