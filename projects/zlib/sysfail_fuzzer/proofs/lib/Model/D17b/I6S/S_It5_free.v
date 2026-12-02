(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: relocate S_It5_free to the zlib scripted driver library from projects/zlib/zlib_uncompress3_fuzzer/proofs/lib/asan_halts_any_exit/I8S/S_ZB.v at theorem-labs/oss-verify-proofs@c69ad5f46dd2. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk ShapeAlg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface InflateState Inftrees InftreesCoverage ItableModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import TSet. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZArr. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZCall. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZCallL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZRd. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZRom. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZSysLite.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.IK Require Import ZTac ZMem ZCall ZCallL ZArr ZArr4. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.IK6 Require Import IDefs ISpecs ITac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.D17b.I6S Require Import S_It0 S_It1_free S_It3_free S_It4_free.
Import ListNotations.
Open Scope bv_scope.
Open Scope Z_scope.
 
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache.

 

Section FXG.
Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Section S7IT5.
Variables (ty : codetype) (lf : Z -> Z) (lens_ofs codes nx bits : Z) (cf wf : Z -> Z) (p pb sp ret vgp vtp zc : Z).
Hypothesis C : itc ty lf lens_ofs codes nx bits cf wf p pb sp ret 192 zc.
#[local] Abbreviation rt := (rootA lf lens_ofs codes bits).
#[local] Abbreviation X := (itm_ctx ty (lensA lf) lens_ofs nx (rootA lf lens_ofs codes bits) (mxA lf lens_ofs codes)).
#[local] Abbreviation SP := (spure lf lens_ofs codes nx bits wf).
Definition rsL : list (Z * Z) := [(sp + -136, 32); (p + 1368, 5776)].
Lemma spure_st1 : forall st, SP st -> SP (tr_st1 X st).
Proof.
  intros st HP. open_spure HP. unfold spure. cbn [t_work t_low t_drop t_next t_count t_tbl tr_st1]. split_conj; try assumption.
  - apply tr_count_range0. exact HCr.
  - apply tr_tbl1_range. exact HTr.
  - unfold tr_count. rewrite arr_len_set. exact CL.
  - rewrite it_fill_len_tr. exact TL.
Qed.
Lemma spure_st3 : forall st, SP st -> 0 <= tr_low X st < 32768 -> tr_drop X st = rt -> t_next st <= tr_next st -> SP (tr_st3 X st).
Proof.
  intros st HP HL HD HN. open_spure HP. unfold spure. cbn [t_work t_low t_drop t_next t_count t_tbl tr_st3]. split_conj; try assumption.
  - unfold ZSEP. right. exact HL.
  - unfold ZSEP. right. exact HD.
  - lia_std.
  - lia_std.
  - apply tr_count_range0. exact HCr.
  - apply tr_tbl2_range. exact HTr.
  - unfold tr_count. rewrite arr_len_set. exact CL.
  - unfold tr_tbl2. rewrite arr_len_set. rewrite it_fill_len_tr. exact TL.
Qed.
End S7IT5.
End FXG.
