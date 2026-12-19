(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.plain_halts_any_exit.Z Require Import InflateArms Inflate HarnessSmall ZApiInst.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Definition dinitD_run (p : Z) (chs : DCH) (z : zstrm) : option (option deflate_state * ZRet) :=
  dpure (deflateInit2_m dhooks (zc_none z) (dlevel_arg p) Z_DEFLATED (dwbits_arg p) (dmem p) (dstrat p)) chs.

Definition dinitD (p : Z) : option (option deflate_state * ZRet) := dinitD_run p (dchs (fun _ => g0)) zstrm0.
Definition dsD (p : Z) : deflate_state := match dinitD p with Some (Some s, _) => s | _ => ds_dummy end.
Definition dzD (p : Z) : zstrm := match dinitD p with Some (_, zr) => zr_strm zr | None => zstrm0 end.
