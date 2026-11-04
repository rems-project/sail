(* ************************************************************************ *)
(*  Sail and the Sail architecture models here, comprising all files and    *)
(*  directories except the ASL-derived Sail code in the aarch64 directory,  *)
(*  are subject to the BSD two-clause licence below.                        *)
(*                                                                          *)
(*  The ASL derived parts of the ARMv8.3 specification in                   *)
(*  aarch64/no_vector and aarch64/full are copyright ARM Ltd.               *)
(*                                                                          *)
(*  Copyright (c) 2013-2026                                                 *)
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
(*  This work was partially supported by EPSRC grant EP/K008528/1 REMS:     *)
(*  Rigorous Engineering for Mainstream Systems, an ARM iCASE award, EPSRC  *)
(*  IAA KTF funding, and donations from Arm. This project has received      *)
(*  funding from the European Research Council (ERC) under the European     *)
(*  Union's Horizon 2020 research and innovation programme (grant agreement *)
(*  No 789108, ELVER).                                                      *)
(*                                                                          *)
(*  This software was developed by SRI International and the University of  *)
(*  Cambridge Computer Laboratory (Department of Computer Science and       *)
(*  Technology) under DARPA/AFRL contracts FA8650-18-C-7809 ("CIFV")        *)
(*  and FA8750-10-C-0237 ("CTSRD").                                         *)
(*                                                                          *)
(*  SPDX-License-Identifier: BSD-2-Clause                                   *)
(* ************************************************************************ *)

Require Extraction.

Set Extraction KeepSingleton.
Set Extraction Output Directory ".".

From Stdlib Require ExtrOcamlBasic.
From Stdlib Require ExtrOcamlNatBigInt.
From Stdlib Require ExtrOcamlNativeString.
From Stdlib Require ExtrOcamlZBigInt.

From Sail Require Import Ast.
From Sail Require Import AstInduction.
From Sail Require Import Bit.
From Sail Require Import IdUtil.
From Sail Require Import PatternMatch.
From Sail Require PrimBits.
From Sail Require PrimInt.
From Sail Require PrimReal.
From Sail Require PrimString.
From Sail Require PrimVector.
From Sail Require Import Semantics.
From Sail Require Smt.SmtCtyp.
From Sail Require Smt.SmtExp.
From Sail Require Smt.SmtGen.
From Sail Require Smt.SmtResize.
From Sail Require Smt.SmtInt.
From Sail Require Smt.SmtView.
From Sail Require Smt.SmtBits.
From Sail Require Smt.SmtExtend.
From Sail Require Smt.SmtShift.
From Sail Require Smt.SmtIndex.
From Sail Require Smt.SmtConv.
From Sail Require Smt.SmtOpt.
From Sail Require Smt.SmtRegistry.
From Sail Require Import ValueType.
From Sail Require Import Domain.TransferBitvectorInterval.
From Sail Require ZAst.

Extraction Blacklist Nat List String.

Separate Extraction
  BitList.to_hex_digits
  Primops
  PrimBits
  PrimInt
  PrimReal
  PrimString
  PrimVector
  Semantics.Make
  Smt.SmtCtyp
  Smt.SmtExp
  Smt.SmtGen
  Smt.SmtResize
  Smt.SmtInt
  Smt.SmtView
  Smt.SmtBits
  Smt.SmtExtend
  Smt.SmtShift
  Smt.SmtIndex
  Smt.SmtConv
  Smt.SmtOpt
  Smt.SmtRegistry
  TransferBitvectorInterval.Ops
  ZAst.ExpBuilder
  ZAst.Make
  ZAst.Residual
  Domain.Lattice
  Domain.AbsValue.Dom
  attribute_data
  def
  l.
