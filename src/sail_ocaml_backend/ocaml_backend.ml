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
(*  Copyright (c) 2013-2021                                                 *)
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

open Libsail
open Ast
open Ast_compare
open Ast_defs
open Ast_util
open Bit
open PPrint
open Type_check
open Util

(* Option to turn tracing features on or off *)
let opt_trace_ocaml = ref false

(* Option to not build generated ocaml by default *)
let opt_ocaml_nobuild = ref false
let opt_ocaml_build_dir = ref "_sbuild"

(* OCaml variant type can have at most 246 non-constant
   constructors. *)
let ocaml_variant_max_constructors = 246

type ctx = {
  register_inits : tannot exp list;
  externs : id Bindings.t;
  val_specs : typ Bindings.t;
  type_defs : id Bindings.t;
}

let empty_ctx =
  { register_inits = []; externs = Bindings.empty; val_specs = Bindings.empty; type_defs = Bindings.empty }

let gensym_counter = ref 0

let gensym () =
  let gs = "gs" ^ string_of_int !gensym_counter in
  incr gensym_counter;
  string gs

let zencode ctx id =
  try string (string_of_id (Bindings.find id ctx.externs)) with Not_found -> string (zencode_string (string_of_id id))

let zencode_upper ctx id =
  try string (string_of_id (Bindings.find id ctx.externs))
  with Not_found -> string (zencode_upper_string (string_of_id id))

let zencode_kid kid = string ("'" ^ zencode_string (string_of_id (id_of_kid kid)))

let ocaml_string_of id = string ("string_of_" ^ zencode_string (string_of_id id))

let ocaml_string_parens inside = string "\"(\" ^ " ^^ inside ^^ string " ^ \")\""

let ocaml_string_comma = string " ^ \", \" ^ "

(* Type-kinded arguments of a type application. Numeric and boolean
   arguments have no OCaml equivalent, so are dropped. *)
let ocaml_typ_args args = List.filter_map (function A_aux (A_typ typ, _) -> Some typ | _ -> None) args

(* The type variables that remain in the generated OCaml type, i.e. only
   those of kind Type. *)
let rec ocaml_tyvars (Typ_aux (typ_aux, _)) =
  match typ_aux with
  | Typ_var kid -> KidSet.singleton kid
  | Typ_id _ | Typ_internal_unknown -> KidSet.empty
  | Typ_app (_, args) -> ocaml_tyvars_list (ocaml_typ_args args)
  | Typ_fn (typs, typ) -> ocaml_tyvars_list (typ :: typs)
  | Typ_bidir (typ1, typ2) -> ocaml_tyvars_list [typ1; typ2]
  | Typ_tuple typs -> ocaml_tyvars_list typs
  | Typ_exist (_, _, typ) -> ocaml_tyvars typ

and ocaml_tyvars_list typs = List.fold_left (fun kids typ -> KidSet.union kids (ocaml_tyvars typ)) KidSet.empty typs

let rec ocaml_string_typ (Typ_aux (typ_aux, l)) arg =
  match typ_aux with
  | Typ_id id when string_of_id id = "exception" -> string "Printexc.to_string" ^^ space ^^ arg
  | Typ_id id -> ocaml_string_of id ^^ space ^^ arg
  | Typ_app (id, [_; A_aux (A_typ typ, l)]) when string_of_id id = "vector" ->
      ocaml_string_typ (Typ_aux (Typ_app (mk_id "list", [A_aux (A_typ typ, l)]), l)) arg
  | Typ_app (id, _) when string_of_id id = "bitvector" -> ocaml_string_of id ^^ space ^^ arg
  | Typ_app (id, _) when List.mem (string_of_id id) ["atom"; "range"; "implicit"] ->
      ocaml_string_of (mk_id "int") ^^ space ^^ arg
  | Typ_app (id, _) when string_of_id id = "atom_bool" -> ocaml_string_of (mk_id "bool") ^^ space ^^ arg
  | Typ_app (id, args) when ocaml_typ_args args = [] -> ocaml_string_of id ^^ space ^^ arg
  | Typ_app (id, [A_aux (A_typ (Typ_aux (Typ_id eid, _)), _)]) when string_of_id id = "list" && string_of_id eid = "bit"
    ->
      string "string_of_bits" ^^ space ^^ arg
  | Typ_app (id, [A_aux (A_typ typ, _)]) when string_of_id id = "list" ->
      let farg = gensym () in
      separate space
        [
          string "string_of_list \", \"";
          parens (separate space [string "fun"; farg; string "->"; ocaml_string_typ typ farg]);
          arg;
        ]
  | Typ_app (_, _) -> string "\"APP\""
  | Typ_tuple typs ->
      let args = List.map (fun _ -> gensym ()) typs in
      let body =
        ocaml_string_parens
          (separate_map ocaml_string_comma (fun (typ, arg) -> ocaml_string_typ typ arg) (List.combine typs args))
      in
      parens (separate space [string "fun"; parens (separate (comma ^^ space) args); string "->"; body]) ^^ space ^^ arg
  | Typ_fn (typ1, typ2) -> string "\"FN\""
  | Typ_bidir (t1, t2) -> string "\"BIDIR\""
  | Typ_var kid -> string "\"VAR\""
  | Typ_exist (_, _, typ) -> ocaml_string_typ typ arg
  | Typ_internal_unknown -> raise (Reporting.err_unreachable l __POS__ "escaped Typ_internal_unknown")

(* Every type definition (or group of mutually recursive type
   definitions) is placed in a module named after the first type in
   the group. This returns the name of that module for a type. *)
let ocaml_type_module ctx id =
  (* Note we don't use zencode_upper here, as a type might share a name with an externed function *)
  let module_id = match Bindings.find_opt id ctx.type_defs with Some prefix_id -> prefix_id | None -> id in
  string (zencode_upper_string (string_of_id module_id))

let ocaml_typ_id ctx = function
  | id when Id.compare id (mk_id "string") = 0 -> string "string"
  | id when Id.compare id (mk_id "string_literal") = 0 -> string "string"
  | id when Id.compare id (mk_id "list") = 0 -> string "list"
  | id when Id.compare id (mk_id "bitvector") = 0 -> string "bits"
  | id when Id.compare id (mk_id "int") = 0 -> string "Z.t"
  | id when Id.compare id (mk_id "implicit") = 0 -> string "Z.t"
  | id when Id.compare id (mk_id "nat") = 0 -> string "Z.t"
  | id when Id.compare id (mk_id "bool") = 0 -> string "bool"
  | id when Id.compare id (mk_id "unit") = 0 -> string "unit"
  | id when Id.compare id (mk_id "real") = 0 -> string "Q.t"
  | id when Id.compare id (mk_id "exception") = 0 -> string "exn"
  | id when Id.compare id (mk_id "register") = 0 -> string "ref"
  | id -> (
      match Bindings.find_opt id ctx.type_defs with
      | Some _ -> ocaml_type_module ctx id ^^ dot ^^ zencode ctx id
      | None -> zencode ctx id
    )

let rec ocaml_typ ctx (Typ_aux (typ_aux, l)) =
  match typ_aux with
  | Typ_id id -> ocaml_typ_id ctx id
  | Typ_app (id, [_; A_aux (A_typ typ, _)]) when string_of_id id = "vector" ->
      parens (ocaml_typ ctx typ) ^^ space ^^ string "list"
  | Typ_app (id, _) when string_of_id id = "bitvector" -> string "bits"
  | Typ_app (id, _) when List.mem (string_of_id id) ["atom"; "range"; "implicit"] -> string "Z.t"
  | Typ_app (id, _) when string_of_id id = "atom_bool" -> string "bool"
  | Typ_app (id, args) -> (
      match ocaml_typ_args args with
      | [] -> ocaml_typ_id ctx id
      | typs -> parens (separate_map (string ", ") (ocaml_typ ctx) typs) ^^ space ^^ ocaml_typ_id ctx id
    )
  | Typ_tuple typs -> parens (separate_map (string " * ") (ocaml_typ ctx) typs)
  | Typ_fn (typs, typ) -> separate (string " -> ") (List.map (ocaml_typ ctx) typs @ [ocaml_typ ctx typ])
  | Typ_bidir _ -> raise (Reporting.err_general l "Ocaml doesn't support bidir types")
  | Typ_var kid -> zencode_kid kid
  | Typ_exist (_, _, typ) -> ocaml_typ ctx typ
  | Typ_internal_unknown -> raise (Reporting.err_unreachable l __POS__ "escaped Typ_internal_unknown")

(* Only type-kinded quantifiers are kept, as OCaml types cannot depend
   on numbers or booleans. *)
let ocaml_typquant typq =
  let kids = List.filter_map (fun kopt -> if is_typ_kopt kopt then Some (kopt_kid kopt) else None) (quant_kopts typq) in
  match kids with [] -> empty | [kid] -> zencode_kid kid | kids -> parens (separate_map (string ", ") zencode_kid kids)

let string_lit str = dquotes (string (String.escaped str))

let ocaml_bit = function B0 -> string "B0" | B1 -> string "B1"

let ocaml_bits_lit bits =
  let width = List.length bits in
  let value = Sail_lib.uint (Sail_lib.bits_of_bit_list bits) in
  parens
    (string "to_bits" ^^ space
    ^^ parens (string ("Z.of_int " ^ string_of_int width))
    ^^ space
    ^^ parens (string ("Z.of_string " ^ "\"" ^ Z.to_string value ^ "\""))
    )

let ocaml_lit (L_aux (lit_aux, _)) =
  match lit_aux with
  | L_unit -> string "()"
  | L_true -> string "true"
  | L_false -> string "false"
  | L_num n ->
      if Z.equal n Z.zero then string "Z.zero"
      else if Z.leq (Z.of_int min_int) n && Z.leq n (Z.of_int max_int) then
        parens (string "Z.of_int" ^^ space ^^ parens (string (Z.to_string n)))
      else parens (string "Z.of_string" ^^ space ^^ dquotes (string (Z.to_string n)))
  | L_string str -> string_lit str
  | L_real r ->
      let str = Q.to_string (Util.Rational.from_rocq r) in
      parens (string "real_of_string" ^^ space ^^ dquotes (string (String.escaped str)))
  | L_bin bin -> ocaml_bits_lit (BitList.of_bin_lit bin)
  | L_hex hex -> ocaml_bits_lit (BitList.of_hex_lit hex)

let pat_record_id l pat =
  match typ_of_pat pat with
  | Typ_aux (Typ_id id, _) when Env.is_record id (env_of_pat pat) -> id
  | Typ_aux (Typ_app (id, _), _) when Env.is_record id (env_of_pat pat) -> id
  | typ ->
      Reporting.unreachable l __POS__
        ("Found a struct without a record type when generating OCaml. Type found: " ^ string_of_typ typ)

let rec ocaml_pat ctx (P_aux (pat_aux, (l, _)) as pat) =
  match pat_aux with
  | P_id id -> (
      match Env.lookup_id id (env_of_pat pat) with
      | Local (_, _) | Unbound _ -> zencode ctx id
      | Enum _ -> zencode_upper ctx id
      | _ -> failwith ("Ocaml: Cannot pattern match on register: " ^ string_of_pat pat)
    )
  | P_lit lit -> ocaml_lit lit
  | P_typ (_, pat) | P_var (pat, _) -> ocaml_pat ctx pat
  | P_tuple pats -> parens (separate_map (comma ^^ space) (ocaml_pat ctx) pats)
  | P_list pats | P_vector pats -> brackets (separate_map (semi ^^ space) (ocaml_pat ctx) pats)
  | P_wild -> string "_"
  | P_as (pat, id) -> separate space [ocaml_pat ctx pat; string "as"; zencode ctx id]
  | P_app (id, pats) -> (
      match Env.union_constructor_info id (env_of_pat pat) with
      | Some (_, m, _, _) when m > ocaml_variant_max_constructors ->
          (string "`" ^^ zencode_upper ctx id) ^^ space ^^ parens (separate_map (comma ^^ space) (ocaml_pat ctx) pats)
      | _ -> zencode_upper ctx id ^^ space ^^ parens (separate_map (comma ^^ space) (ocaml_pat ctx) pats)
    )
  | P_cons (hd_pat, tl_pat) -> ocaml_pat ctx hd_pat ^^ string " :: " ^^ ocaml_pat ctx tl_pat
  | P_struct (_, fpats, FP_no_wild) ->
      lbrace ^^ space
      ^^ separate_map (semi ^^ space) (fun (field, p) -> ocaml_fpat (pat_record_id l pat) ctx field p) fpats
      ^^ space ^^ rbrace
  | _ -> string ("PAT<" ^ string_of_pat pat ^ ">")

and ocaml_fpat record_id ctx id pat =
  separate space [ocaml_type_module ctx record_id ^^ dot ^^ zencode ctx id; equals; ocaml_pat ctx pat]

let begin_end doc = group (string "begin" ^^ nest 2 (break 1 ^^ doc) ^/^ string "end")

(* Returns true if a type is a register being passed by name *)
let is_passed_by_name = function Typ_aux (Typ_app (tid, _), _) -> string_of_id tid = "register" | _ -> false

let record_id l exp =
  match typ_of exp with
  | Typ_aux (Typ_id id, _) when Env.is_record id (env_of exp) -> id
  | Typ_aux (Typ_app (id, _), _) when Env.is_record id (env_of exp) -> id
  | typ ->
      Reporting.unreachable l __POS__
        ("Found a struct without a record type when generating OCaml. Type found: " ^ string_of_typ typ)

let rec ocaml_exp ctx (E_aux (exp_aux, (l, _)) as exp) =
  match exp_aux with
  | E_app (f, xs) -> (
      match Env.union_constructor_info f (env_of exp) with
      | Some (_, m, _, _) -> (
          let name =
            if m > ocaml_variant_max_constructors then string "`" ^^ zencode_upper ctx f else zencode_upper ctx f
          in
          match xs with
          | [x] -> name ^^ space ^^ ocaml_atomic_exp ctx x
          | xs -> name ^^ space ^^ parens (separate_map (comma ^^ space) (ocaml_atomic_exp ctx) xs)
        )
      | None -> (
          match xs with
          | [] -> zencode ctx f ^^ space ^^ string "()"
          | [x] -> zencode ctx f ^^ space ^^ ocaml_atomic_exp ctx x
          (* Make sure we get the correct short circuiting semantics for and and or *)
          | [x; y] when string_of_id f = "and_bool" ->
              separate space [ocaml_atomic_exp ctx x; string "&&"; ocaml_atomic_exp ctx y]
          | [x; y] when string_of_id f = "or_bool" ->
              separate space [ocaml_atomic_exp ctx x; string "||"; ocaml_atomic_exp ctx y]
          | xs -> zencode ctx f ^^ space ^^ separate_map space (ocaml_atomic_exp ctx) xs
        )
    )
  | E_return exp -> separate space [string "r.return"; ocaml_atomic_exp ctx exp]
  | E_assert (exp, _) -> separate space [string "assert"; ocaml_atomic_exp ctx exp]
  | E_typ (_, exp) -> ocaml_exp ctx exp
  | E_block [exp] -> ocaml_exp ctx exp
  | E_block [] -> string "()"
  | E_block exps -> begin_end (ocaml_block ctx exps)
  | E_field (exp, id) -> ocaml_atomic_exp ctx exp ^^ dot ^^ zencode ctx id
  | E_exit exp -> string "exit 0"
  | E_throw exp -> string "raise" ^^ space ^^ ocaml_atomic_exp ctx exp
  | E_match (exp, pexps) ->
      begin_end (separate space [string "match"; ocaml_atomic_exp ctx exp; string "with"] ^/^ ocaml_pexps ctx pexps)
  | E_try (exp, pexps) ->
      begin_end (separate space [string "try"; ocaml_atomic_exp ctx exp; string "with"] ^/^ ocaml_pexps ctx pexps)
  | E_assign (lexp, exp) -> parens (ocaml_assignment ctx lexp exp)
  | E_if (c, t, e) ->
      parens
        (separate space
           [
             string "if";
             ocaml_atomic_exp ctx c;
             string "then";
             ocaml_atomic_exp ctx t;
             string "else";
             ocaml_atomic_exp ctx e;
           ]
        )
  | E_struct (_, fexps) ->
      enclose lbrace rbrace (group (separate_map (semi ^^ break 1) (ocaml_fexp (record_id l exp) ctx) fexps))
  | E_struct_update (exp, fexps) ->
      enclose lbrace rbrace
        (separate space
           [
             ocaml_atomic_exp ctx exp;
             string "with";
             separate_map (semi ^^ space) (ocaml_fexp (record_id l exp) ctx) fexps;
           ]
        )
  | E_let (pat, bind, exp) ->
      separate space [string "let"; ocaml_letbind ctx pat bind; string "in"] ^/^ ocaml_exp ctx exp
  | E_var (lexp, exp1, exp2) ->
      separate space
        [
          string "let";
          ocaml_atomic_lexp ctx lexp;
          equals;
          string "ref";
          parens (ocaml_atomic_exp ctx exp1 ^^ space ^^ colon ^^ space ^^ ocaml_typ ctx (typ_of exp1));
          string "in";
        ]
      ^/^ ocaml_exp ctx exp2
  | E_loop (Until, _, cond, body) ->
      let loop_body =
        (ocaml_atomic_exp ctx body ^^ semi)
        ^/^ separate space [string "if"; ocaml_atomic_exp ctx cond; string "then ()"; string "else loop ()"]
      in
      (string "let rec loop () =" ^//^ loop_body) ^/^ string "in" ^/^ string "loop ()"
  | E_loop (While, _, cond, body) ->
      let loop_body =
        separate space
          [
            string "if";
            ocaml_atomic_exp ctx cond;
            string "then";
            parens (ocaml_atomic_exp ctx body ^^ semi ^^ space ^^ string "loop ()");
            string "else ()";
          ]
      in
      (string "let rec loop () =" ^//^ loop_body) ^/^ string "in" ^/^ string "loop ()"
  | E_lit _ | E_vector _ | E_list _ | E_id _ | E_tuple _ | E_ref _ -> ocaml_atomic_exp ctx exp
  | E_for (id, exp_from, exp_to, exp_step, ord, exp_body) ->
      let loop_var =
        separate space [string "let"; zencode ctx id; equals; string "ref"; ocaml_atomic_exp ctx exp_from; string "in"]
      in
      let loop_mod =
        match ord with
        | Ord_aux (Ord_inc, _) -> string "Z.add" ^^ space ^^ zencode ctx id ^^ space ^^ ocaml_atomic_exp ctx exp_step
        | Ord_aux (Ord_dec, _) -> string "Z.sub" ^^ space ^^ zencode ctx id ^^ space ^^ ocaml_atomic_exp ctx exp_step
      in
      let loop_compare =
        match ord with Ord_aux (Ord_inc, _) -> string "Z.leq" | Ord_aux (Ord_dec, _) -> string "Z.geq"
      in
      let loop_body =
        separate space [string "if"; loop_compare; zencode ctx id; ocaml_atomic_exp ctx exp_to]
        ^/^ separate space
              [
                string "then";
                parens (ocaml_atomic_exp ctx exp_body ^^ semi ^^ space ^^ string "loop" ^^ space ^^ parens loop_mod);
              ]
        ^/^ string "else ()"
      in
      (string ("let rec loop " ^ zencode_string (string_of_id id) ^ " =") ^//^ loop_body)
      ^/^ string "in" ^/^ string "loop" ^^ space ^^ ocaml_atomic_exp ctx exp_from
  | E_cons (x, xs) -> ocaml_exp ctx x ^^ string " :: " ^^ ocaml_exp ctx xs
  | _ -> string ("EXP(" ^ string_of_exp exp ^ ")")

and ocaml_letbind ctx pat exp = separate space [ocaml_pat ctx pat; equals; ocaml_atomic_exp ctx exp]

and ocaml_pexps ctx = function
  | [pexp] -> ocaml_pexp ctx pexp
  | pexp :: pexps -> ocaml_pexp ctx pexp ^/^ ocaml_pexps ctx pexps
  | [] -> empty

and ocaml_pexp ctx = function
  | Pat_aux (Pat_exp (pat, exp), _) ->
      separate space [bar; ocaml_pat ctx pat; string "->"] ^//^ group (ocaml_exp ctx exp)
  | Pat_aux (Pat_when (pat, wh, exp), _) ->
      separate space [bar; ocaml_pat ctx pat; string "when"; ocaml_atomic_exp ctx wh; string "->"]
      ^//^ group (ocaml_exp ctx exp)

and ocaml_block ctx = function
  | [exp] -> ocaml_exp ctx exp
  | (E_aux (E_let _, _) as exp) :: exps -> ocaml_atomic_exp ctx exp ^^ semi ^/^ ocaml_block ctx exps
  | exp :: exps -> ocaml_exp ctx exp ^^ semi ^/^ ocaml_block ctx exps
  | _ -> assert false

and ocaml_fexp record_id ctx (FE_aux (FE_fexp (id, exp), _)) =
  separate space [ocaml_type_module ctx record_id ^^ dot ^^ zencode ctx id; equals; ocaml_exp ctx exp]

and ocaml_atomic_exp ctx (E_aux (exp_aux, _) as exp) =
  match exp_aux with
  | E_lit lit -> ocaml_lit lit
  | E_ref id -> zencode ctx id
  | E_id id -> (
      match Env.lookup_id id (env_of exp) with
      | Local (Immutable, _) | Unbound _ -> zencode ctx id
      | Enum _ -> zencode_upper ctx id
      | Register _ when is_passed_by_name (typ_of exp) -> zencode ctx id
      | Register typ ->
          if !opt_trace_ocaml then (
            let var = gensym () in
            let str_typ = parens (ocaml_string_typ typ var) in
            parens
              (separate space
                 [
                   string "let";
                   var;
                   equals;
                   bang ^^ zencode ctx id;
                   string "in";
                   string "trace_read" ^^ space ^^ string_lit (string_of_id id) ^^ space ^^ str_typ ^^ semi;
                   var;
                 ]
              )
          )
          else bang ^^ zencode ctx id
      | Local (Mutable, _) -> bang ^^ zencode ctx id
    )
  | E_vector exps ->
      let elems = enclose lbracket rbracket (separate_map (semi ^^ space) (ocaml_exp ctx) exps) in
      if is_bitvector_typ (typ_of exp) then
        parens (string "List.fold_left append" ^^ space ^^ parens (string "zeros Z.zero") ^^ space ^^ elems)
      else elems
  | E_list exps -> enclose lbracket rbracket (separate_map (semi ^^ space) (ocaml_exp ctx) exps)
  | E_tuple exps ->
      let len = List.length exps in
      let flip =
        separate space
          [
            string "fun";
            parens (separate (comma ^^ space) (List.init len (fun n -> string ("v" ^ string_of_int n))));
            string "->";
            parens (separate (comma ^^ space) (List.init len (fun n -> string ("v" ^ string_of_int (len - (n + 1))))));
          ]
        |> parens
      in
      parens (flip ^^ space ^^ parens (separate_map (comma ^^ space) (ocaml_exp ctx) (List.rev exps)))
  | _ -> parens (ocaml_exp ctx exp)

and ocaml_assignment ctx (LE_aux (lexp_aux, _) as lexp) exp =
  match lexp_aux with
  | LE_typ (_, id) | LE_id id -> (
      match Env.lookup_id id (env_of exp) with
      | Register typ ->
          let var = gensym () in
          let traced_exp =
            if !opt_trace_ocaml then (
              let var = gensym () in
              let str_typ = parens (ocaml_string_typ typ var) in
              parens
                (separate space
                   [
                     string "let";
                     var;
                     equals;
                     ocaml_atomic_exp ctx exp;
                     string "in";
                     string "trace_write" ^^ space ^^ string_lit (string_of_id id) ^^ space ^^ str_typ ^^ semi;
                     var;
                   ]
                )
            )
            else ocaml_atomic_exp ctx exp
          in
          separate space [zencode ctx id; string ":="; traced_exp]
      | _ -> separate space [zencode ctx id; string ":="; parens (ocaml_exp ctx exp)]
    )
  | LE_deref ref_exp -> separate space [ocaml_atomic_exp ctx ref_exp; string ":="; parens (ocaml_exp ctx exp)]
  | _ -> string ("LEXP<" ^ string_of_lexp lexp ^ ">")

and ocaml_lexp ctx (LE_aux (lexp_aux, _) as lexp) =
  match lexp_aux with
  | LE_typ _ | LE_id _ -> ocaml_atomic_lexp ctx lexp
  | LE_deref exp -> ocaml_exp ctx exp
  | _ -> string ("LEXP<" ^ string_of_lexp lexp ^ ">")

and ocaml_atomic_lexp ctx (LE_aux (lexp_aux, _) as lexp) =
  match lexp_aux with LE_typ (_, id) -> zencode ctx id | LE_id id -> zencode ctx id | _ -> parens (ocaml_lexp ctx lexp)

let rec get_initialize_registers = function
  | Def_aux
      ( Def_fundef
          (FD_aux
             (FD_function (_, _, [FCL_aux (FCL_funcl (id, Pat_aux (Pat_exp (_, E_aux (E_block inits, _)), _)), _)]), _)
            ),
        _
      )
    :: defs
    when Id.compare id (mk_id "initialize_registers") = 0 ->
      inits
  | _ :: defs -> get_initialize_registers defs
  | [] -> []

let initial_value_for id inits =
  let find_reg = function
    | E_aux (E_assign (LE_aux (LE_id reg_id, _), init), _) when Id.compare id reg_id = 0 -> Some init
    | _ -> None
  in
  match Util.option_first find_reg inits with
  | Some init -> init
  | None -> failwith ("No assignment to register ^ " ^ string_of_id id ^ " in initialize_registers")

let ocaml_reg_spec ctx (Reg_aux (reg, _)) =
  match reg with
  | Reg (typ, id, None) ->
      separate space
        [
          string "let";
          zencode ctx id;
          colon;
          parens (ocaml_typ ctx typ);
          string "ref";
          equals;
          string "ref";
          parens (ocaml_exp ctx (initial_value_for id ctx.register_inits));
        ]
  | Reg (typ, id, Some exp) ->
      separate space
        [
          string "let";
          zencode ctx id;
          colon;
          parens (ocaml_typ ctx typ);
          string "ref";
          equals;
          string "ref";
          parens (ocaml_exp ctx exp);
        ]

let first_function = ref true

let function_header () =
  if !first_function then (
    first_function := false;
    string "let rec"
  )
  else string "and"

let funcls_id = function [] -> failwith "Ocaml: empty function" | FCL_aux (FCL_funcl (id, _), _) :: _ -> id

let ocaml_funcl_match ctx (FCL_aux (FCL_funcl (id, pexp), _)) = ocaml_pexp ctx pexp

let rec ocaml_funcl_matches ctx = function
  | [] -> failwith "Ocaml: empty function"
  | [clause] -> ocaml_funcl_match ctx clause
  | clause :: clauses -> ocaml_funcl_match ctx clause ^/^ ocaml_funcl_matches ctx clauses

let ocaml_funcls ctx =
  (* Create functions string_of_arg and string_of_ret that print the argument and return types of the function respectively *)
  let trace_info typ1 typ2 =
    let arg_sym = gensym () in
    let ret_sym = gensym () in
    let kids = KidSet.union (ocaml_tyvars typ1) (ocaml_tyvars typ2) in
    let foralls =
      if KidSet.is_empty kids then empty else separate space (List.map zencode_kid (KidSet.elements kids)) ^^ dot
    in
    let string_of_arg =
      separate space
        [
          function_header ();
          arg_sym;
          colon;
          foralls;
          ocaml_typ ctx typ1;
          string "-> string = fun arg ->";
          ocaml_string_typ typ1 (string "arg");
        ]
    in
    let string_of_ret =
      separate space
        [
          function_header ();
          ret_sym;
          colon;
          foralls;
          ocaml_typ ctx typ2;
          string "-> string = fun arg ->";
          ocaml_string_typ typ2 (string "arg");
        ]
    in
    (arg_sym, string_of_arg, ret_sym, string_of_ret)
  in
  let sail_call id arg_sym args ret_sym =
    if !opt_trace_ocaml then
      separate space
        [string "sail_trace_call"; string_lit (string_of_id id); parens (arg_sym ^^ space ^^ args); ret_sym]
    else separate space [string "sail_call"]
  in
  let ocaml_funcl call string_of_arg string_of_ret =
    if !opt_trace_ocaml then call ^^ twice hardline ^^ string_of_arg ^^ twice hardline ^^ string_of_ret else call
  in
  let rec arg_pats arg_typs (P_aux (pat_aux, _) as pat) =
    match (pat_aux, arg_typs) with
    | P_typ (_, pat), _ -> arg_pats arg_typs pat
    | _, [_] -> Some [pat]
    | P_tuple pats, _ when List.compare_lengths pats arg_typs = 0 -> Some pats
    | _, _ -> None
  in
  let arg_tuple = function [arg] -> arg | args -> parens (separate (comma ^^ space) args) in
  let unit_if_empty = function [] -> [string "()"] | params -> params in
  function
  | [] -> failwith "Ocaml: empty function"
  | [FCL_aux (FCL_funcl (id, pexp), _)] ->
      if Bindings.mem id ctx.externs then
        string ("(* Omitting externed function " ^ string_of_id id ^ " *)") ^^ hardline
      else (
        let arg_typs, ret_typ =
          match Bindings.find id ctx.val_specs with
          | Typ_aux (Typ_fn (typs, typ), _) -> (typs, typ)
          | _ -> failwith "Found val spec which was not a function!"
          | exception Not_found -> failwith ("No val spec found for " ^ string_of_id id)
        in
        (* Any type variables of kind Type indicate type-polymorphism. If
           we have it, we need to generate explicit type signatures with
           universal quantification. *)
        let kids = ocaml_tyvars_list (ret_typ :: arg_typs) in
        let pat, guard, exp =
          match pexp with
          | Pat_aux (Pat_exp (pat, exp), _) -> (pat, None, exp)
          | Pat_aux (Pat_when (pat, guard, exp), _) -> (pat, Some guard, exp)
        in
        let ocaml_guarded_exp ctx exp = function
          | Some guard ->
              separate space
                [
                  string "if";
                  ocaml_exp ctx guard;
                  string "then";
                  parens (ocaml_exp ctx exp);
                  string "else";
                  Printf.ksprintf string "failwith \"Pattern match failure in %s\"" (string_of_id id);
                ]
          | None -> ocaml_exp ctx exp
        in
        let annot_param param typ =
          if KidSet.is_empty kids then parens (param ^^ space ^^ colon ^^ space ^^ ocaml_typ ctx typ) else parens param
        in
        let syms = List.map (fun _ -> gensym ()) arg_typs in
        let args = arg_tuple syms in
        let params, destructure =
          match arg_pats arg_typs pat with
          | Some pats when not !opt_trace_ocaml ->
              (List.map2 (fun pat typ -> annot_param (ocaml_pat ctx pat) typ) pats arg_typs, fun body -> body)
          | _ ->
              ( List.map2 annot_param syms arg_typs,
                fun body -> separate space [string "let"; ocaml_pat ctx pat; equals; args; string "in"] ^/^ body
              )
        in
        let params = unit_if_empty params in
        let call_header = function_header () in
        let arg_sym, string_of_arg, ret_sym, string_of_ret = trace_info (mk_typ (Typ_tuple arg_typs)) ret_typ in
        let body = destructure (ocaml_guarded_exp ctx exp guard) in
        let call =
          if KidSet.is_empty kids then
            separate space
              ([call_header; zencode ctx id]
              @ params
              @ [colon; ocaml_typ ctx ret_typ; equals; sail_call id arg_sym args ret_sym; string "(fun r ->"]
              )
            ^//^ body ^^ rparen
          else
            separate space
              ([
                 call_header;
                 zencode ctx id;
                 colon;
                 separate space (List.map zencode_kid (KidSet.elements kids)) ^^ dot;
                 ocaml_typ ctx (mk_typ (Typ_fn (arg_typs, ret_typ)));
                 equals;
                 string "fun";
               ]
              @ params
              @ [string "->"; sail_call id arg_sym args ret_sym; string "(fun r ->"]
              )
            ^//^ body ^^ rparen
        in
        ocaml_funcl call string_of_arg string_of_ret
      )
  | funcls ->
      let id = funcls_id funcls in
      if Bindings.mem id ctx.externs then
        string ("(* Omitting externed function " ^ string_of_id id ^ " *)") ^^ hardline
      else (
        let arg_typs, ret_typ =
          match Bindings.find id ctx.val_specs with
          | Typ_aux (Typ_fn (typs, typ), _) -> (typs, typ)
          | _ -> failwith "Found val spec which was not a function!"
        in
        let kids = ocaml_tyvars_list (ret_typ :: arg_typs) in
        if not (KidSet.is_empty kids) then failwith "Cannot handle polymorphic multi-clause function in OCaml backend"
        else ();
        let syms = List.map (fun _ -> gensym ()) arg_typs in
        let args = arg_tuple syms in
        let params =
          unit_if_empty
            (List.map2 (fun sym typ -> parens (sym ^^ space ^^ colon ^^ space ^^ ocaml_typ ctx typ)) syms arg_typs)
        in
        let call_header = function_header () in
        let arg_sym, string_of_arg, ret_sym, string_of_ret = trace_info (mk_typ (Typ_tuple arg_typs)) ret_typ in
        let call =
          separate space
            ([call_header; zencode ctx id] @ params @ [equals; sail_call id arg_sym args ret_sym; string "(fun r ->"])
          ^//^ (separate space [string "match"; args; string "with"] ^^ hardline ^^ ocaml_funcl_matches ctx funcls)
          ^^ rparen
        in
        ocaml_funcl call string_of_arg string_of_ret
      )

let ocaml_fundef ctx (FD_aux (FD_function (_, _, funcls), _)) = ocaml_funcls ctx funcls

let rec ocaml_fields ctx =
  let ocaml_field typ id = separate space [zencode ctx id; colon; ocaml_typ ctx typ] in
  function
  | [((id, typ), _)] -> ocaml_field typ id
  | ((id, typ), _) :: fields -> ocaml_field typ id ^^ semi ^/^ ocaml_fields ctx fields
  | [] -> empty

let rec ocaml_cases polymorphic_variant ctx =
  let ocaml_case (Tu_aux (Tu_ty_id (typ, id), _)) =
    let name = if polymorphic_variant then string "`" ^^ zencode_upper ctx id else zencode_upper ctx id in
    separate space [bar; name; string "of"; ocaml_typ ctx typ]
  in
  function
  | [tu] -> ocaml_case tu
  | tu :: tus -> ocaml_case tu ^/^ ocaml_cases polymorphic_variant ctx tus
  | [] -> empty

let rec ocaml_exceptions ctx =
  let ocaml_exception (Tu_aux (Tu_ty_id (typ, id), _)) =
    separate space [string "exception"; zencode_upper ctx id; string "of"; ocaml_typ ctx typ]
  in
  function
  | [tu] -> ocaml_exception tu
  | tu :: tus -> ocaml_exception tu ^^ string ";;" ^^ hardline ^^ ocaml_exceptions ctx tus
  | [] -> empty

let rec ocaml_enum ctx = function
  | [id] -> zencode_upper ctx id
  | id :: ids -> zencode_upper ctx id ^/^ bar ^^ space ^^ ocaml_enum ctx ids
  | [] -> empty

(* We generate a string_of_X ocaml function for each type X, to be used for debugging purposes *)

let ocaml_def_end = string ";;" ^^ twice hardline

let ocaml_string_of_struct ctx struct_id typq fields =
  let arg = gensym () in
  let ocaml_field ((id, typ), _) =
    separate space
      [
        string (string_of_id id ^ " = \"");
        string "^";
        ocaml_string_typ typ (arg ^^ dot ^^ ocaml_type_module ctx struct_id ^^ dot ^^ zencode ctx id);
      ]
  in
  separate space
    [
      ocaml_string_of struct_id;
      parens (arg ^^ space ^^ colon ^^ space ^^ ocaml_typquant typq ^^ space ^^ ocaml_typ_id ctx struct_id);
      equals;
    ]
  ^//^ string "\"{"
  ^^ separate_map (hardline ^^ string "^ \", ") ocaml_field fields
  ^^ string " ^ \"}\""

let ocaml_string_of_abbrev ctx id typq typ =
  let arg = gensym () in
  separate space
    [
      ocaml_string_of id;
      parens (arg ^^ space ^^ colon ^^ space ^^ ocaml_typquant typq ^^ space ^^ ocaml_typ_id ctx id);
      equals;
    ]
  ^//^ ocaml_string_typ typ arg

let ocaml_string_of_variant ctx id typq cases =
  separate space [ocaml_string_of id; string "_"; equals; string "\"VARIANT\""]

let ocaml_string_of_enum ctx id ids =
  let ocaml_case id = separate space [bar; zencode_upper ctx id; string "->"; string ("\"" ^ string_of_id id ^ "\"")] in
  separate space [ocaml_string_of id; equals; string "function"] ^//^ separate_map hardline ocaml_case ids

let is_exception_def (TD_aux (td_aux, _)) =
  match td_aux with TD_variant (id, _, _, _) -> string_of_id id = "exception" | _ -> false

(* The right hand side of an OCaml type definition, i.e. everything after the [=] *)
let ocaml_typedef_rhs ctx (TD_aux (td_aux, (l, _))) =
  match td_aux with
  | TD_record (id, typq, fields) -> Some (typq, id, (lbrace ^//^ ocaml_fields ctx fields) ^/^ rbrace)
  | TD_variant (id, _, _, _) when string_of_id id = "exception" -> None
  | TD_variant (id, typq, cases, _) ->
      if List.length cases > ocaml_variant_max_constructors then
        Some (typq, id, string "[" ^//^ ocaml_cases true ctx cases ^/^ string "]")
      else Some (typq, id, ocaml_cases false ctx cases)
  | TD_enum (id, members) -> Some ([], id, bar ^^ space ^^ ocaml_enum ctx (List.map fst members))
  | TD_abbrev (id, typq, A_aux (A_typ typ, _)) -> Some (typq, id, ocaml_typ ctx typ)
  | TD_abbrev _ -> None
  | TD_abstract _ -> Reporting.unreachable l __POS__ "Abstract type not supported in OCaml backend"
  | TD_bitfield _ -> Reporting.unreachable l __POS__ "Bitfield should be re-written"

(* Outside the module containing the type definitions, we re-export
   the constructors of variant and enum types so they can be used
   unqualified. Records stay inside the module so that field names are
   namespaced. *)
let ocaml_typedef_reexport ctx (TD_aux (td_aux, _) as td) =
  match td_aux with
  | TD_variant (id, typq, cases, _) when List.length cases <= ocaml_variant_max_constructors ->
      Option.map
        (fun (typq, id, rhs) ->
          separate space
            [
              string "type";
              ocaml_typquant typq;
              zencode ctx id;
              equals;
              ocaml_typquant typq;
              ocaml_typ_id ctx id;
              equals;
            ]
          ^//^ rhs ^^ ocaml_def_end
        )
        (ocaml_typedef_rhs ctx td)
  | TD_enum _ ->
      Option.map
        (fun (typq, id, rhs) ->
          separate space [string "type"; zencode ctx id; equals; ocaml_typ_id ctx id; equals] ^//^ rhs ^^ ocaml_def_end
        )
        (ocaml_typedef_rhs ctx td)
  | _ -> None

let ocaml_typedef_string_of ctx (TD_aux (td_aux, (l, _))) =
  match td_aux with
  | TD_record (id, typq, fields) -> Some (ocaml_string_of_struct ctx id typq fields)
  | TD_variant (id, _, _, _) when string_of_id id = "exception" -> None
  | TD_variant (id, typq, cases, _) -> Some (ocaml_string_of_variant ctx id typq cases)
  | TD_enum (id, members) -> Some (ocaml_string_of_enum ctx id (List.map fst members))
  | TD_abbrev (id, typq, A_aux (A_typ typ, _)) -> Some (ocaml_string_of_abbrev ctx id typq typ)
  | TD_abbrev _ -> None
  | TD_abstract _ -> Reporting.unreachable l __POS__ "Abstract type not supported in OCaml backend"
  | TD_bitfield _ -> Reporting.unreachable l __POS__ "Bitfield should be re-written"

(* Generate a (possibly mutually recursive) group of type
   definitions. The types are placed within a module named after the
   first type, followed by the re-exported constructors, any exception
   definitions, and the string_of functions for each type. *)
let ocaml_typedefs ctx (Non_empty (first, _) as tds) =
  let tds = non_empty_to_list tds in
  let group_ids = List.map id_of_type_def tds in
  (* Within the module the types must be referred to unqualified *)
  let inner_ctx = { ctx with type_defs = List.fold_left (fun m id -> Bindings.remove id m) ctx.type_defs group_ids } in
  let module_pp =
    match List.filter_map (ocaml_typedef_rhs inner_ctx) tds with
    | [] -> empty
    | rhss ->
        let typedef i (typq, id, rhs) =
          separate space [string (if i = 0 then "type" else "and"); ocaml_typquant typq; zencode ctx id; equals]
          ^//^ rhs
        in
        separate space [string "module"; ocaml_type_module ctx (id_of_type_def first); equals; string "struct"]
        ^//^ separate hardline (List.mapi typedef rhss)
        ^/^ string "end" ^^ ocaml_def_end
  in
  let reexports_pp = concat (List.filter_map (ocaml_typedef_reexport ctx) tds) in
  let exceptions_pp =
    concat
      (List.map
         (function TD_aux (TD_variant (_, _, cases, _), _) -> ocaml_exceptions ctx cases ^^ ocaml_def_end | _ -> empty)
         (List.filter is_exception_def tds)
      )
  in
  let string_ofs_pp =
    match List.filter_map (ocaml_typedef_string_of ctx) tds with
    | [] -> empty
    | [string_of] -> string "let" ^^ space ^^ string_of ^^ ocaml_def_end
    | string_ofs ->
        separate hardline
          (List.mapi (fun i doc -> string (if i = 0 then "let rec" else "and") ^^ space ^^ doc) string_ofs)
        ^^ ocaml_def_end
  in
  module_pp ^^ reexports_pp ^^ exceptions_pp ^^ string_ofs_pp

let get_externs defs =
  let extern_id (VS_aux (VS_val_spec (typschm, id, exts), _)) =
    match Ast_util.extern_assoc "ocaml" exts with None -> [] | Some ext -> [(id, mk_id ext)]
  in
  let rec extern_ids = function
    | Def_aux (Def_val vs, _) :: defs -> extern_id vs :: extern_ids defs
    | def :: defs -> extern_ids defs
    | [] -> []
  in
  List.fold_left (fun exts (id, name) -> Bindings.add id name exts) Bindings.empty (List.concat (extern_ids defs))

let nf_group doc =
  first_function := true;
  group doc

let ocaml_def ctx (Def_aux (aux, def_annot)) =
  match aux with
  | Def_register ds -> nf_group (ocaml_reg_spec ctx ds) ^^ ocaml_def_end
  | Def_fundef fd -> group (ocaml_fundef ctx fd) ^^ twice hardline
  | Def_internal_mutrec fds ->
      separate_map (twice hardline) (fun fd -> group (ocaml_fundef ctx fd)) fds ^^ twice hardline
  | Def_type tds -> nf_group (ocaml_typedefs ctx tds)
  | Def_let (pat, exp) -> nf_group (string "let" ^^ space ^^ ocaml_letbind ctx pat exp) ^^ ocaml_def_end
  | _ -> empty

let val_spec_typs defs =
  let typs = ref Bindings.empty in
  let val_spec_typ (VS_aux (vs_aux, _)) =
    match vs_aux with VS_val_spec (TypSchm_aux (TypSchm_ts (_, typ), _), id, _) -> typs := Bindings.add id typ !typs
  in
  let rec vs_typs = function
    | Def_aux (Def_val vs, _) :: defs ->
        val_spec_typ vs;
        vs_typs defs
    | _ :: defs -> vs_typs defs
    | [] -> []
  in
  ignore (vs_typs defs);
  !typs

(* Code to produce test value generators for a given set of types.

   This needs type definitions from the initial type checked Sail so that the
   full type information is available.  For example, vectors are simplified to
   lists, so to produce lists of the right length we need to know what the
   size of the vector is.
*)

let orig_types_for_ocaml_generator defs =
  List.concat_map (function Def_aux (Def_type tds, _) -> non_empty_to_list tds | _ -> []) defs

let ocaml_pp_generators ctx defs orig_types required =
  let add_def typemap td = Bindings.add (id_of_type_def td) td typemap in
  let typemap = List.fold_left add_def Bindings.empty orig_types in
  let required = IdSet.of_list required in
  let rec always_add_req_from_id required id =
    match Bindings.find id typemap with
    | td -> add_req_from_td (IdSet.add id required) td
    | exception Not_found ->
        if Bindings.mem id Type_check.Env.builtin_typs then IdSet.add id required
        else raise (Reporting.err_general (id_loc id) ("Required generator of unknown type " ^ string_of_id id))
  and add_req_from_id required id = if IdSet.mem id required then required else always_add_req_from_id required id
  and add_req_from_typ required (Typ_aux (typ, _) as full_typ) =
    match typ with
    | Typ_id id -> add_req_from_id required id
    | Typ_var _ -> required
    | Typ_internal_unknown | Typ_fn _ | Typ_bidir _ ->
        raise
          (Reporting.err_unreachable (typ_loc full_typ) __POS__
             ("Required generator for type that should not appear: " ^ string_of_typ full_typ)
          )
    | Typ_tuple typs -> List.fold_left add_req_from_typ required typs
    | Typ_exist _ ->
        raise
          (Reporting.err_todo (typ_loc full_typ)
             ("Generators for existential types not yet supported: " ^ string_of_typ full_typ)
          )
    | Typ_app (id, args) -> List.fold_left add_req_from_typarg (add_req_from_id required id) args
  and add_req_from_typarg required (A_aux (arg, _)) =
    match arg with A_typ typ -> add_req_from_typ required typ | A_nexp _ | A_bool _ -> required
  and add_req_from_td required (TD_aux (td, (l, _))) =
    match td with
    | TD_abbrev (_, _, A_aux (A_typ typ, _)) -> add_req_from_typ required typ
    | TD_abbrev _ -> required
    | TD_abstract _ -> required
    | TD_record (_, _, fields) -> List.fold_left (fun req ((_, typ), _) -> add_req_from_typ req typ) required fields
    | TD_variant (_, _, variants, _) ->
        List.fold_left (fun req (Tu_aux (Tu_ty_id (typ, _), _)) -> add_req_from_typ req typ) required variants
    | TD_enum _ -> required
    | TD_bitfield _ -> raise (Reporting.err_todo l "Generators for bitfields not yet supported")
  in
  let required = IdSet.fold (fun id req -> always_add_req_from_id req id) required required in
  let type_name id = zencode_string (string_of_id id) in
  let make_gen_field id =
    let allquants =
      match Bindings.find id typemap with
      | TD_aux (td, _) -> (
          match td with
          | TD_abbrev (_, tqs, A_aux (A_typ _, _)) -> tqs
          | TD_record (_, tqs, _) -> tqs
          | TD_variant (_, tqs, _, _) -> tqs
          | TD_abstract _ | TD_enum _ -> []
          | TD_abbrev (_, _, _) -> assert false
          | TD_bitfield _ -> assert false
        )
      | exception Not_found -> fst (Bindings.find id Type_check.Env.builtin_typs)
    in
    let tquants = quant_kopts allquants in
    let gen_tyvars = List.map (fun k -> kopt_kid k |> zencode_kid) (List.filter is_typ_kopt tquants) in
    let print_quant kindedid =
      if is_int_kopt kindedid then string "int"
      else parens (separate space [string "generators"; string "->"; zencode_kid (kopt_kid kindedid)])
    in
    let name = "gen_" ^ type_name id in
    let make_tyarg kindedid =
      if is_int_kopt kindedid then mk_typ_arg (A_nexp (nvar (kopt_kid kindedid)))
      else mk_typ_arg (A_typ (mk_typ (Typ_var (kopt_kid kindedid))))
    in
    let targs = List.map make_tyarg tquants in
    let gen_tyvars_pp = match gen_tyvars with [] -> empty | _ -> separate space gen_tyvars ^^ dot ^^ space in
    let out_typ = mk_typ (Typ_app (id, targs)) in
    let types = (string "generators" :: List.map print_quant tquants) @ [ocaml_typ ctx out_typ] in
    string name ^^ colon ^^ space ^^ gen_tyvars_pp ^^ separate (string " -> ") types
  in
  let fields = separate_map (string ";" ^^ break 1) make_gen_field (IdSet.elements required) in
  let gen_record_type_pp =
    string "type generators = {" ^^ group (nest 2 (break 0 ^^ fields) ^^ break 0) ^^ string "}"
  in
  let make_rand_gen id =
    if Bindings.mem id Type_check.Env.builtin_typs then empty
    else (
      let mk_arg kid = string (zencode_string (string_of_kid kid)) in
      let rec gen_type (Typ_aux (typ, l) as full_typ) =
        let typ_str, args_pp =
          match typ with
          | Typ_id id -> (type_name id, [string "g"])
          | Typ_app (id, args) -> (type_name id, string "g" :: List.map typearg args)
          | _ -> raise (Reporting.err_todo l ("Unsupported type for generators: " ^ string_of_typ full_typ))
        in
        let args_pp = match args_pp with [] -> empty | _ -> space ^^ separate space args_pp in
        string ("g.gen_" ^ typ_str) ^^ args_pp
      and typearg (A_aux (arg, l)) =
        match arg with
        | A_nexp (Nexp_aux (nexp, l) as full_nexp) -> (
            match nexp with
            | Nexp_constant c -> string (Z.to_string c) (* TODO: overflow *)
            | Nexp_var v -> mk_arg v
            | _ -> raise (Reporting.err_todo l ("Unsupported nexp for generators: " ^ string_of_nexp full_nexp))
          )
        | A_typ typ -> parens (string "fun g -> " ^^ gen_type typ)
        | A_bool nc ->
            raise (Reporting.err_todo l ("Unsupported constraint for generators: " ^ string_of_n_constraint nc))
      in
      let make_subgen (Typ_aux (typ, l) as full_typ) =
        let typ_str, args_pp =
          match typ with
          | Typ_id id -> (type_name id, [])
          | Typ_app (id, args) -> (type_name id, List.map typearg args)
          | _ -> raise (Reporting.err_todo l ("Unsupported type for generators: " ^ string_of_typ full_typ))
        in
        let args_pp = match args_pp with [] -> empty | _ -> space ^^ separate space args_pp in
        string ("g.gen_" ^ typ_str) ^^ space ^^ string "g" ^^ args_pp
      in
      let make_variant (Tu_aux (Tu_ty_id (typ, id), _)) =
        let arg_typs =
          match typ with Typ_aux (Typ_fn (typs, _), _) -> typs | Typ_aux (Typ_tuple typs, _) -> typs | _ -> [typ]
        in
        zencode_upper ctx id ^^ space ^^ parens (separate_map (string ", ") make_subgen arg_typs)
      in
      let rand_variant variant = parens (string "fun g -> " ^^ make_variant variant) in
      let variant_constructor (Tu_aux (Tu_ty_id (_, id), _)) = dquotes (string (string_of_id id)) in
      let build_constructor variant =
        separate space [bar; variant_constructor variant; string "->"; make_variant variant]
      in
      let enum_constructor id = dquotes (string (string_of_id id)) in
      let build_enum_constructor id =
        separate space [bar; dquotes (string (string_of_id id)); string "->"; zencode_upper ctx id]
      in
      let rand_field ((id, typ), _) = zencode ctx id ^^ space ^^ equals ^^ space ^^ make_subgen typ in
      let make_args tqs =
        string "g"
        ^^
        match quant_kopts tqs with
        | [] -> empty
        | kopts -> space ^^ separate_map space (fun kdid -> mk_arg (kopt_kid kdid)) kopts
      in
      let tqs, body, constructors, builders =
        let (TD_aux (td, (l, _))) = Bindings.find id typemap in
        match td with
        | TD_abbrev (_, tqs, A_aux (A_typ typ, _)) -> (tqs, gen_type typ, None, None)
        | TD_variant (_, tqs, variants, _) ->
            ( tqs,
              string "let c = rand_choice ["
              ^^ group (nest 2 (break 0 ^^ separate_map (string ";" ^^ break 1) rand_variant variants) ^^ break 0)
              ^^ string "] in c g",
              Some (separate_map (string ";" ^^ break 1) variant_constructor variants),
              Some (separate_map (break 1) build_constructor variants)
            )
        | TD_enum (_, members) ->
            let ids = List.map fst members in
            ( [],
              string "rand_choice ["
              ^^ group (nest 2 (break 0 ^^ separate_map (string ";" ^^ break 1) (zencode_upper ctx) ids) ^^ break 0)
              ^^ string "]",
              Some (separate_map (string ";" ^^ break 1) enum_constructor ids),
              Some (separate_map (break 1) build_enum_constructor ids)
            )
        | TD_record (_, tqs, fields) ->
            (tqs, braces (separate_map (string ";" ^^ break 1) rand_field fields), None, None)
        | _ -> raise (Reporting.err_todo l "Generators for bitfields not yet supported")
      in
      let name = type_name id in
      let constructors_pp =
        match constructors with
        | None -> empty
        | Some pp ->
            nest 2
              (separate space [string "let"; string ("constructors_" ^ name); equals; lbracket]
              ^^ break 1 ^^ pp ^^ break 1 ^^ rbracket
              )
            ^^ hardline
      in
      let build_pp =
        match builders with
        | None -> empty
        | Some pp ->
            nest 2
              (separate space
                 [string "let"; string ("build_" ^ name); string "g"; string "c"; equals; string "match c with"]
              ^^ break 1 ^^ pp
              )
            ^^ hardline
      in
      nest 2 (separate space [string "let"; string ("rand_" ^ name); make_args tqs; equals] ^^ break 1 ^^ body)
      ^^ hardline ^^ constructors_pp ^^ build_pp
    )
  in
  let rand_record_pp =
    string "let rand_gens : generators = {"
    ^^ group
         (nest 2
            (break 0
            ^^ separate_map
                 (string ";" ^^ break 1)
                 (fun id ->
                   string ("gen_" ^ type_name id) ^^ space ^^ equals ^^ space ^^ string ("rand_" ^ type_name id)
                 )
                 (IdSet.elements required)
            )
         ^^ break 0
         )
    ^^ string "}" ^^ hardline
  in
  gen_record_type_pp ^^ hardline ^^ hardline
  ^^ separate_map hardline make_rand_gen (IdSet.elements required)
  ^^ hardline ^^ rand_record_pp

let type_def_ids defs =
  let rec rec_ids = function
    | Def_aux (Def_type tds, _) :: defs ->
        let (Non_empty (td, _)) = tds in
        let first_id = id_of_type_def td in
        List.map (function td -> (id_of_type_def td, first_id)) (non_empty_to_list tds) @ rec_ids defs
    | _ :: defs -> rec_ids defs
    | [] -> []
  in
  List.fold_left (fun m (id, first_id) -> Bindings.add id first_id m) Bindings.empty (rec_ids defs)

let ocaml_ast ast generator_info =
  let ctx =
    {
      register_inits = get_initialize_registers ast.defs;
      externs = get_externs ast.defs;
      val_specs = val_spec_typs ast.defs;
      type_defs = type_def_ids ast.defs;
    }
  in
  let empty_reg_init =
    if ctx.register_inits = [] then
      separate space [string "let"; string "zinitializze_registers"; string "()"; equals; string "()"] ^^ ocaml_def_end
    else empty
  in
  let gen_pp =
    match generator_info with
    | None -> empty
    | Some (types, req) -> ocaml_pp_generators ctx ast.defs types (List.map mk_id req)
  in
  (string "open Libsail.Sail_lib;;" ^^ hardline)
  ^^ (string "open Libsail.Ast.Bit;;" ^^ hardline)
  ^^ concat (List.map (ocaml_def ctx) ast.defs)
  ^^ empty_reg_init ^^ gen_pp

let ocaml_main spec sail_dir =
  let lines = ref [] in
  let chan = open_in (sail_dir ^ "/lib/main.ml") in
  ( try
      while true do
        let line = input_line chan in
        lines := line :: !lines
      done
    with End_of_file ->
      close_in chan;
      lines := List.rev !lines
  );
  (("open " ^ String.capitalize_ascii spec ^ ";;\n\n") :: !lines)
  @ [
      "  zinitializze_registers ();";
      (if !opt_trace_ocaml then "  Sail_lib.opt_trace := true;" else "  ();");
      "  Printexc.record_backtrace true;";
      "  try zmain () with exn -> (prerr_endline(\"Exiting due to uncaught exception:\\n\" ^ Printexc.to_string exn); \
       exit 1)\n";
    ]
  |> String.concat "\n"

let ocaml_pp_ast f ast generator_types = ToChannel.pretty 1. 80 f (ocaml_ast ast generator_types)

let system_checked str =
  match Unix.system str with
  | Unix.WEXITED 0 -> ()
  | Unix.WEXITED n ->
      prerr_endline (str ^ " terminated with code " ^ string_of_int n);
      exit 1
  | Unix.WSIGNALED _ ->
      prerr_endline (str ^ " was killed by a signal");
      exit 1
  | Unix.WSTOPPED _ ->
      prerr_endline (str ^ " was stopped by a signal");
      exit 1

let in_directory dir f =
  let cwd = Unix.getcwd () in
  Unix.chdir dir;
  f ();
  Unix.chdir cwd

let dune_project spec =
  parens (string "lang dune 3.14")
  ^^ twice hardline
  ^^ parens
       (string "package"
       ^//^ parens (string "name" ^^ space ^^ string spec)
       ^//^ parens (string "depends" ^//^ string "libsail")
       )
  ^^ hardline

let dune_file spec =
  parens
    (string "executable"
    ^//^ parens (string "name" ^^ space ^^ string "main")
    ^//^ parens (string "modes" ^^ space ^^ string "native")
    ^//^ parens (string "public_name" ^^ space ^^ string spec)
    ^//^ parens (string "package" ^^ space ^^ string spec)
    ^//^ parens (string "libraries" ^^ space ^^ string "libsail zarith")
    )

let ocaml_compile default_sail_dir spec ast generator_types =
  let sail_dir = Reporting.get_sail_dir default_sail_dir in
  if not (Sys.file_exists !opt_ocaml_build_dir) then Unix.mkdir !opt_ocaml_build_dir 0o775;
  let cwd = Unix.getcwd () in
  in_directory !opt_ocaml_build_dir (fun () ->
      if not (Sys.file_exists "src") then Unix.mkdir "src" 0o775;

      let out_chan = open_out (Filename.concat "src" (spec ^ ".ml")) in
      List.iter (fun w -> output_string out_chan (Printf.sprintf "[@@@warning \"-%d\"]\n" w)) [8; 9; 11; 23; 26];
      ocaml_pp_ast out_chan ast generator_types;
      close_out out_chan;

      let out_chan = open_out (Filename.concat "src" "dune") in
      ToChannel.pretty 1. 80 out_chan (dune_file spec);
      close_out out_chan;

      let out_chan = open_out "dune-project" in
      ToChannel.pretty 1. 80 out_chan (dune_project spec);
      close_out out_chan;

      if IdSet.mem (mk_id "main") (val_spec_ids ast.defs) then (
        let out_chan = open_out (Filename.concat "src" "main.ml") in
        output_string out_chan (ocaml_main spec sail_dir);
        close_out out_chan;
        if not !opt_ocaml_nobuild then system_checked "dune build --release"
      )
  )
