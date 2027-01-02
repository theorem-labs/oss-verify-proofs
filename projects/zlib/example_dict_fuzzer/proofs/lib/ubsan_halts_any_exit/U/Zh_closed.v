(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: its proofs adapted for zlib/example_dict_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad
  asan_agrees_alloc_forced_only.Spec.Stdio asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApiD ZHarnessD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMalloc_iface RMalloc_ifaceP RCalloc_iface RF_free_spec.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Stdio_iface Printf_stdio_iface Printf_closed F_towrite F_fwrite Zlib_iface Drv_kit Z_irep Zg_zlib_ifaceN Zd_iface_infl Zd_stderr Zd_h_iface Zd_h_dkit Zd_h_deflate Zd_fuzz.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Zd_h_ikit Zd_h_inflate.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst
  ZApiInstD ZApiOkD ZDeflCallD ZDeflRcD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
#[local] Transparent the_zapi the_zapiD.

Lemma dd_init_eq : @dd_init the_zapiD = zdd_init. Proof. reflexivity. Qed.
Lemma dd_setdict_eq : @dd_setdict the_zapiD = zdd_setdict. Proof. reflexivity. Qed.
Lemma dd_deflate_eq : @dd_deflate the_zapiD = zdd_deflate. Proof. reflexivity. Qed.
Lemma zdd1_eq : zdd1 = fun p dict => fst (zdd_setdict (zdd_init p) dict). Proof. reflexivity. Qed.

Lemma td_MFSD_proof : td_MFSD.
Proof.
  unfold td_MFSD. intros p dict Hp Hb Hl. cbv zeta. rewrite dd_setdict_eq, dd_init_eq. unfold dsd_tin, dsd_tout.
  change (DSD the_zapiD) with dstream.
  pose proof (zdd1_totals p dict Hp Hb Hl) as [T1 T2]. rewrite zdd1_eq in T1, T2. cbv beta in T1, T2. rewrite T2.
  cbv beta delta [ZIface.zlength Prelim.zlength] in T1, Hl. lia.
Qed.

Lemma td_MFW_proof : td_MFW.
Proof.
  unfold td_MFW. intros p Hp. rewrite dd_init_eq.
  pose proof (zdd_init_fields p Hp) as F. cbv zeta in F. destruct F as (_ & _ & _ & _ & _ & W & _). exact W.
Qed.

Lemma td_MFRC_proof : td_MFRC.
Proof.
  unfold td_MFRC. intros p dict inp ao _ _ _ _ _ _. rewrite dd_deflate_eq, dd_setdict_eq, dd_init_eq.
  change (DSD the_zapiD) with dstream.
  pose proof (zdd_deflate_rc inp (fst (zdd_setdict (zdd_init p) dict)) ao ZApi.Z_FINISH) as RC.
  destruct (zdd_deflate inp (fst (zdd_setdict (zdd_init p) dict)) ao ZApi.Z_FINISH) as [[[x c] bs] rc]. exact (proj2 RC).
Qed.

Theorem rfuzz_one_of_zlib : forall R : zreps, zr_i R = zr_i_def -> zlib_okD R -> rcalloc_stmt -> rfuzz_oneD_stmt.
Proof.
  intros R ER ZOK CALLOC.
  pose proof (@check_err_proofD PState fwritex_stderr_ok stdio_write_flush_ok) as CHK.
  pose proof (@fwrite_diag_proof PState towrite_proof) as FWR.
  destruct ZOK as (DINIT & DSETD & DBOUND & DEFL & DEND & DPRIV & IINIT & INFL & ISETD & IEND).
  assert (TL : tilib R).
  { exact (mkTilib R ER IINIT INFL ISETD IEND CALLOC rfree_spec_proof CHK FWR
             RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof). }
  assert (TD : tdlib R).
  { exact (mkTdlib R DINIT DSETD DBOUND DEFL DEND DPRIV CALLOC CHK FWR
             RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof td_MFSD_proof td_MFW_proof td_MFRC_proof). }
  exact (fz_main rfree_spec_proof (rtest_dict_deflate_proof R TD) (rtest_dict_inflate_proof R TL)
           RHEAP_frame_proof RHEAP_block_range_proof RHEAP_blocks_nodup_proof RHEAP_blocks_disjoint_proof).
Qed.

Definition zlib_okDI (R : zreps) : Prop := zr_i R = zr_i_def /\ zlib_okD R.

Theorem rfuzz_one_of_zlibI : forall R : zreps, zlib_okDI R -> rcalloc_stmt -> rfuzz_oneD_stmt.
Proof. intros R [ER ZOK]. exact (rfuzz_one_of_zlib R ER ZOK). Qed.
End WithCeiling0.
