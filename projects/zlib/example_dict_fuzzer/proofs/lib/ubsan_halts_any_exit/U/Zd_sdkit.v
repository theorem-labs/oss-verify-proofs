(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.Arr.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.FP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMallocTree RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd
  asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Zlib_iface Z_dview Zp_drep Zp_dkit Zp_zrd Zp_defl_iface Zp_slow_kit Zgp_defl_iface Zg_adler32_iface Zgp_dend2 Zd_zrd Zd_h_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateLz Deflate DeflateSafe FillWinModel RefDeflateRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZApiInst ZApiInstD
  ZTaint ZTaintDD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflPatD ZSetDictFrameD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZSD_EPI : Z := 0x16ac4.
Definition ZSD_CHK : Z := 0x16af0.
Definition ZSD_ARGS : Z := 0x16b14.
Definition ZSD_PREP : Z := 0x16c38.
Definition ZSD_AFILL : Z := 0x16c50.
Definition ZSD_OUTER : Z := 0x16c64.
Definition ZSD_INNER : Z := 0x16c84.
Definition ZSD_OTAIL : Z := 0x16d30.
Definition ZSD_EXIT : Z := 0x16d48.
Definition ZSD_TRAP : Z := 0x16d90.
Definition ZSD_ADLER32 : Z := 0x1b534.
Definition ZSD_FRAME : Z := 64.

Definition dl_iop (L : dlay) (ni no : Z) : dlay :=
  mkDL (dl_S L) (dl_As L) (dl_Aw L) (dl_Ap L) (dl_Ah L) (dl_Ab L) ni no (dl_ws L) (dl_hs L) (dl_lb L).

Lemma DST_iop : forall m L s ni no, DST m L s -> DST m (dl_iop L ni no) s.
Proof.
  intros m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct L. unfold dl_iop. cbn.
  constructor; cbn; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| |].
  - destruct Hlens; constructor; cbn in *; assumption.
  - destruct Hlay; constructor; cbn in *; assumption.
Qed.
Lemma DST_iop_back : forall m L s ni no, DST m (dl_iop L ni no) s -> DST m L s.
Proof.
  intros m L s ni no [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct L. unfold dl_iop in *. cbn in *.
  constructor; cbn; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| |].
  - destruct Hlens; constructor; cbn in *; assumption.
  - destruct Hlay; constructor; cbn in *; assumption.
Qed.

Lemma DST_strm : forall m L s c, DST m L s -> DST m L (set_strm s c).
Proof.
  intros m L s c [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct s.
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay].
  destruct Hlens; constructor; assumption.
Qed.
Lemma DST_strm_back : forall m L s c, DST m L (set_strm s c) -> DST m L s.
Proof.
  intros m L s c [HA HB0 HC HD Hlt Hdt Hbt Hblc Hheap Hdep Hwin Hprev Hhead Hpend Hlens Hlay]. destruct s.
  constructor; [exact HA| exact HB0| exact HC| exact HD| exact Hlt| exact Hdt| exact Hbt| exact Hblc| exact Hheap| exact Hdep
               | exact Hwin| exact Hprev| exact Hhead| exact Hpend| | exact Hlay].
  destruct Hlens; constructor; assumption.
Qed.

Definition outj (no lo : Z) : list Z := repeat 0 (Z.to_nat ((no - lo) mod 18446744073709551616)).
Lemma outj_len : forall no lo, Z.of_nat (length (outj no lo)) = (no - lo) mod 18446744073709551616.
Proof. intros no lo. unfold outj. rewrite repeat_length. apply Z2Nat.id. apply Z.mod_pos_bound. lia. Qed.
Lemma outj_cell : forall no lo, wz (lo + Z.of_nat (length (outj no lo))) = wz no.
Proof.
  intros no lo. rewrite outj_len. apply Z_to_bv_eqm. change (2 ^ 64) with 18446744073709551616.
  rewrite Zplus_mod_idemp_r. replace (lo + (no - lo)) with no by lia. reflexivity.
Qed.

Definition sd_cs (dict : list Z) (no lo ao : Z) (z : zstrm) (adler : Z) : cstrm :=
  mkCS (arr_of_list dict) 0 (zlength dict) (outj no lo) ao (zs_total_in z) (zs_total_out z) (zs_msg z) (zs_data_type z) adler.

Lemma sd_dio_sep : forall L DD n lo hi,
  dlay_ok L -> dlay_below L lo hi -> 0 < DD -> 0 <= n -> DD + n <= lo ->
  (apart DD n (dl_As L) DS_SIZE /\ apart DD n (dl_Aw L) (DS_WIN L) /\ apart DD n (dl_Ap L) (2 * DS_NPREV L) /\ apart DD n (dl_Ah L) (2 * DS_NHEAD L) /\ apart DD n (dl_Ab L) (DS_PEND L)) ->
  dio_sep (dl_iop L DD lo) n 0 lo.
Proof.
  intros L DD n lo hi LAY BEL HDD Hn HDn (A1 & A2 & A3 & A4 & A5). destruct L. unfold dl_iop. unfold dlay_below in BEL. cbn in *.
  pose proof (dlay_ranges3 _ LAY) as (R1 & R2 & R3). cbn in R1, R2, R3.
  constructor; cbn; unfold apart in *; try lia.
Qed.

Definition sd_frame (r : sregs) : list cell :=
  [C8 (r_s6 r); C8 (r_s5 r); C8 (r_s4 r); C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].
