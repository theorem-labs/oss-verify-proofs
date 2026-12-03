(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate S_It1_free to the zlib scripted driver library from projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_halts_any_exit/I8S/S_ZB.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import TSet. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZArr. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZCall. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZCallL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZRd. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZRom. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZSysLite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZTac ZArr ZArr4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.IK6 Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S Require Import S_It0.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.

 

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section S7IT.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.
#[local] Abbreviation cA := (arr_get (cntA lf lens_ofs codes)).
#[local] Abbreviation mx := (mxA lf lens_ofs codes).
Lemma cA_range : forall j, 0 <= cA j <= codes.
Proof. intros j. destruct C. rewrite cntA_eq. pose proof (cntK_le lf lens_ofs codes j ltac:(lia) ltac:(lia)). lia. Qed.
#[local] Abbreviation mn := (mnA lf lens_ofs codes).
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).
Lemma mxmn_facts : 1 <= mx -> 1 <= mn <= mx /\ mx <= 15 /\ 1 <= rt <= 15 /\ mn <= rt /\
  rt = (let r := (if bits <? mx then bits else mx) in if mn <? r then r else mn).
Proof.
  intros H1. pose proof C as C'. open_itc C'. pose proof (mx_range (cntA lf lens_ofs codes)) as MR.
  pose proof (mn_range (cntA lf lens_ofs codes) mx ltac:(unfold mxA in *; lia)) as NR.
  unfold rootA, itm_root. unfold mnA in *. unfold mxA in *.
  set (mxv := itm_max (cntA lf lens_ofs codes)) in *. set (mnv := itm_min (cntA lf lens_ofs codes) mxv) in *.
  destruct (Z.ltb_spec mxv bits); destruct (Z.ltb_spec bits mxv); try lia_std;
    destruct (Z.ltb_spec mxv mnv); destruct (Z.ltb_spec bits mnv); destruct (Z.ltb_spec mnv mxv); destruct (Z.ltb_spec mnv bits); cbv zeta; lia_std.
Qed.
End S7IT.
End FXG.
