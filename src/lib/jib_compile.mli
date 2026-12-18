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

(** Compile Sail ASTs to Jib intermediate representation *)

open Anf
open Ast
open Ast_compare
open Ast_util
open Jib
open Jib_util
open Type_check

(** This forces all integer struct fields to be represented as int64_t. Specifically intended for the various TLB
    structs in the ARM v8.5 spec. It is unsound in general. *)
val optimize_aarch64_fast_struct : bool ref

(** (WIP) [opt_memo_cache] will store the compiled function definitions in file _sbuild/ccacheDIGEST where DIGEST is the
    md5sum of the original function to be compiled. Enabled using the -memo flag. Uses Marshal so it's quite picky about
    the exact version of the Sail version. This cache can obviously become stale if the Sail changes - it'll load an old
    version compiled without said changes. *)
val opt_memo_cache : bool ref

(** {2 Jib context} *)

(* For an abstract type like `type xlen : Int`, is it initialised?
   Yes: `type xlen : Int = config xlen`
   No: `type xlen : Int`
*)
type abstract_type_initialised = Initialised | Uninitialised

(** Small wrapper functions. [Wrap_call (f, perm)] is a function whose body is only a call to [f], with the parameters
    as arguments in some order, for example [zero_extend(m, v) = sail_zero_extend(v, m)]. [perm] gives the parameter
    index for each argument of [f]. [Wrap_param i] is a function that returns its parameter [i], for example
    [__id(x) = x]. [Wrap_cmp (cmp, conv, i, j)] is a function whose body is [cmp(conv(x_i), conv(x_j))], for example
    [operator <=_u(x, y) = unsigned(x) <= unsigned(y)]. *)
type call_wrapper = Wrap_call of id * int list | Wrap_param of int | Wrap_cmp of id * id * int * int

(** Dynamic context for compiling Sail to Jib. We need to pass a (global) typechecking environment given by checking the
    full AST. *)
type ctx = {
  target_name : string;
  records : (kid list * ctyp Bindings.t) Bindings.t;
  enums : IdSet.t Bindings.t;
  variants : (kid list * ctyp Bindings.t) Bindings.t;
  abstracts : (ctyp * abstract_type_initialised) Bindings.t;
  valspecs : (string option * ctyp list * ctyp * uannot) Bindings.t;
  quants : ctyp KBindings.t;
  local_env : Env.t;
  tc_env : Env.t;
  effect_info : Effects.side_effect_info;
  locals : (mut * ctyp) NameMap.t;
  registers : ctyp Bindings.t;
  letbinds : int list;
  letbind_ctyps : ctyp Bindings.t;
  no_raw : bool;
  no_static : bool;
  coverage_override : bool;
  def_annot : unit def_annot option;
  call_wrappers : call_wrapper Bindings.t;
}

val ctx_is_extern : id -> ctx -> bool

val ctx_get_extern : id -> ctx -> string

val ctx_has_val_spec : id -> ctx -> bool

(** Create an inital Jib compilation context.

    The target is the name that would appear in a valspec extern section, i.e.

    {v val foo = { systemverilog: "bar", c: "baz" } = ... v}

    would mean "systemverilog" and "c" would be valid for_target parameters. If unspecified it will get the current
    target name from the Target module. If unspecified and there is no current target, it defaults to "c". *)
val initial_ctx : ?for_target:string -> Env.t -> Effects.side_effect_info -> ctx

type funwire = Arg of int | Ret | Invoke

val transparent_newtype : ctx -> ctyp -> ctyp

val struct_field_bindings : Ast.l -> ctx -> ctyp -> Ast.id * ctyp Bindings.t

val struct_fields : Ast.l -> ctx -> ctyp -> Ast.id * (Ast.id -> ctyp)

val variant_constructor_bindings : Ast.l -> ctx -> ctyp -> Ast.id * ctyp Bindings.t

val enum_members : Ast.l -> ctx -> Ast.id -> IdSet.t

(** {2 Compilation functions} *)

(** The Config module specifies static configuration for compiling Sail into Jib. We have to provide a conversion
    function from Sail types into Jib types, as well as a function that optimizes ANF expressions (which can just be the
    identity function) *)
module type CONFIG = sig
  val convert_typ : ctx -> typ -> ctyp

  val optimize_anf : ctx -> typ aexp -> typ aexp

  (** Unroll all for loops a bounded number of times. Used for SMT generation. *)
  val unroll_loops : int option

  (** A call is precise if the function arguments match the function type exactly. Leaving functions imprecise can allow
      later passes to specialize implementations. *)
  val make_call_precise : ctx -> id -> ctyp list -> ctyp -> bool

  (** If false, will ensure that fixed size bitvectors are specifically less that 64-bits. If true this restriction will
      be ignored. *)
  val ignore_64 : bool

  (** If false we won't generate any V_struct values *)
  val struct_value : bool

  (** If false we won't generate any V_tuple values *)
  val tuple_value : bool

  (** Allow real literals *)
  val use_real : bool

  (** Insert branch coverage operations *)
  val branch_coverage : out_channel option

  (** If true track the location of the last exception thrown, useful for debugging C but we want to turn it off for SMT
      generation where we can't use strings *)
  val track_throw : bool

  (** Assertions in the Sail code will be compiled to exceptions in the Jib output *)
  val assert_to_exception : bool

  val use_void : bool

  (** Convert control flow where all branches are pure into, into eager variants, i.e.

      let x = if b else y then z

      becomes

      let x = eager_if(b, y, z)

      so `y` and `z` are eagerly evaluated before the if-statement which just becomes like a function call. Reducing the
      control-flow like this is useful for the Sail->SV and Sail->SMT backends. *)
  val eager_control_flow : bool

  (** Types to preserve in the Jib output *)
  val preserve_types : IdSet.t

  val fun_to_wires : int Bindings.t
end

module IdGraph : sig
  include Graph.S with type node = id and type node_set = IdSet.t
end

val callgraph : cdef list -> IdGraph.graph

module Make (C : CONFIG) : sig
  val compile_ast : ctx -> typed_ast -> cdef list * ctx
end
