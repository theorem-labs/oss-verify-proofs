(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)

(* Modified by Theorem Labs, 2026-12. Use the shared stream postcondition. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit and ubsan_halts_any_exit. *)
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Stream Require Private.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.Contracts.Framework Require Spatial.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.Arr asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.MonadX.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks
  Malloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Monad.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZHarness.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInst.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTarget ZApiD ZHarnessD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZInstD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZTargetD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Spec.Target
  asan_agrees_alloc_forced_only.Spec.Prog.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Z_kit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Drv_kit Zlib_iface Zh_kit Z_dview Zp_drep Zp_zrd Zgp_dinit_model2 Zgp_dinit_iface2 Zgp_dend2 Zd_zrd Zd_h_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst
  ZApiInstD ZApiOkD ZTaint ZTaintD ZTaintDD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Local Transparent the_zapi the_zapiD.

Lemma dd_init_eq : @dd_init the_zapiD = zdd_init. Proof. reflexivity. Qed.
Lemma dd_end_eq : @dd_end the_zapiD = fun x => dend_rc (dz_s x). Proof. reflexivity. Qed.

Lemma deflate_init2D_prog2 : forall p, deflate_init2D lops p = dinit_prog2 (zd_dwin p) (zd_dprev p) (zd_dhead p) (zd_dpend p).
Proof. intros p. reflexivity. Qed.

Lemma deflate_endD_end : forall b, deflate_endD lops b = ZTarget.deflate_end lops b.
Proof. intros [[[[? ?] ?] ?] ?]. reflexivity. Qed.

Lemma blk5D_zd_blocks : forall p (b : bptr * bptr * bptr * bptr * bptr) S As Aw Ap Ah Ab,
  blk5D p b As Aw Ap Ah Ab = zd_blocks b (dinit2_L S As Aw Ap Ah Ab (dwbits p) (dmem p)).
Proof.
  intros p [[[[sp wp] pp] hp] bp] S As Aw Ap Ah Ab. unfold blk5D, zd_blocks, dinit2_L. cbn [dl_Ab dl_Ah dl_Ap dl_Aw dl_As dl_lb dl_hs dl_ws].
  pose proof (zd_sizes_shift p) as (E1 & E2 & E3 & E4). rewrite E1, E2, E3, E4. unfold zd_dstate.
  repeat first [reflexivity | f_equal]; lia.
Qed.

Lemma zd_blocks_injD : forall p (b b' : bptr * bptr * bptr * bptr * bptr) As Aw Ap Ah Ab L,
  blk5D p b As Aw Ap Ah Ab = zd_blocks b' L -> b = b' /\ As = dl_As L /\ Aw = dl_Aw L /\ Ap = dl_Ap L /\ Ah = dl_Ah L /\ Ab = dl_Ab L.
Proof.
  intros p [[[[sp wp] pp] hp] bp] [[[[sp' wp'] pp'] hp'] bp'] As Aw Ap Ah Ab L H.
  unfold blk5D, zd_blocks in H. injection H. intros; subst. repeat split; reflexivity.
Qed.

Section DINIT.
  Hypothesis DINITG2 : forall lva wba ml st, (lva = -1 \/ 0 <= lva <= 9) -> 8 <= wba <= 15 -> 1 <= ml <= 9 -> 0 <= st <= 4 -> deflateInit2_stmtG2 lva wba ml st.

  Theorem deflateInit2_proofD : forall R : zreps, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zlib_iface.zr_d R = zr_dD -> forall p, 0 <= p < 256 -> deflateInit2_stmtD R p.
  Proof.
    intros R RD p Hp. unfold deflateInit2_stmtD. intros until canary. intros _ ENV ZS SIF LOSP SP16 FRM -> -> -> -> -> -> -> ->.
    rewrite deflate_init2D_prog2.
    pose proof (zd_sizes_shift p) as (E1 & E2 & E3 & E4). rewrite E1, E2, E3, E4.
    pose proof (dwbits_arg_eff p) as EW. unfold eff_wbits in EW |- *.
    pose proof (dlevel_arg_eff p) as EL.
    assert (RL : dlevel_arg p = -1 \/ 0 <= dlevel_arg p <= 9) by (destruct (dlevel_arg_cases p); lia).
    pose proof (dwbits_arg_range p) as RW.
    assert (RM : 1 <= dmem p <= 9) by (unfold dmem; pose proof (Z.mod_pos_bound p 9 ltac:(lia)); lia).
    assert (RS : 0 <= dstrat p <= 4) by (unfold dstrat; pose proof (Z.mod_pos_bound p 5 ltac:(lia)); lia).
    rewrite <- EW.
    eapply implM_mono.
    { eapply (DINITG2 (dlevel_arg p) (dwbits_arg p) (dmem p) (dstrat p) RL RW RM RS);
        [exact ENV| exact ZS| exact SIF| exact LOSP| exact SP16| exact FRM| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity| reflexivity]. }
    cbv beta. intros r s' ms' PO. unfold deflateInit2_postG2 in PO. unfold deflateInit2_postD.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & -> & PO).
    do 15 eexists. exists F', fc', m'. split; [reflexivity|].
    destruct PO as (As & Aw & Ap & Ah & Ab & G & LPE & HA0 & PUB & DQ & DCL). exists As, Aw, Ap, Ah, Ab.
    unfold eff_wbits, eff_level in LPE, DQ, DCL. rewrite EW in LPE, DQ, DCL. rewrite EL in DQ.
    rewrite (blk5D_zd_blocks p r S As Aw Ap Ah Ab).
    split; [exact LPE|]. split; [exact HA0|]. split; [exact PUB|].
    rewrite dd_init_eq. unfold dsd_tin, dsd_tout. change (DSD the_zapiD) with dstream. rewrite (dzD_init_scalars p Hp).
    split; [reflexivity|]. split; [reflexivity|].
    cbv beta iota delta [Spatial.holds Private.direct Private.shadow].
    rewrite RD. set (L0 := dinit2_L S As Aw Ap Ah Ab (dwbits p) (dmem p)) in *.
    replace S with (dl_S L0) by reflexivity.
    exact (zr_dD_init m' L0 r G p Hp DQ DCL).
  Qed.
End DINIT.

Section DEND.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.

  Theorem deflateEnd_proofD : forall R : zreps, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zlib_iface.zr_d R = zr_dD -> deflateEnd_stmtD R.
  Proof.
    intros R RD. unfold deflateEnd_stmtD. intros until canary. intros ENV PUB ZR SIF LOSP SP16 FRM ->.
    rewrite RD in ZR. destruct (zr_dD_facts _ _ _ _ ZR) as (L & sa & b' & ELB & ES & DQ & DR & PT & DCL & ZOK & _).
    destruct (zd_blocks_injD p b b' As Aw Ap Ah Ab L ELB) as (<- & -> & -> & -> & -> & ->).
    rewrite ELB in ENV. subst S.
    rewrite deflate_endD_end.
    destruct (zr_dD_dend2 sa ds DR PT) as [CHK ERC].
    eapply implM_mono.
    { eapply (deflateEnd_drep2 FREE HND HBR HFRAME L sa (dz_z ds));
        [exact ENV| exact PUB| exact DQ| exact CHK| exact SIF| exact LOSP| exact SP16| exact FRM| unfold Z_DEFLATEEND_A; reflexivity]. }
    cbv beta. intros [] s' ms' PO. unfold deflateEnd_post2 in PO. unfold deflateEnd_postD.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & -> & LPE & HA0 & RAW).
    do 15 eexists. exists F', fc', m'. split; [reflexivity|].
    split; [exact LPE|]. split; [| exact RAW].
    rewrite HA0, ERC, dd_end_eq. reflexivity.
  Qed.
End DEND.

Theorem zr_d_priv_proofD : forall R : zreps, OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U.Zlib_iface.zr_d R = zr_dD -> zr_d_priv_stmt R.
Proof.
  intros R RD. unfold zr_d_priv_stmt. intros m S LBz ds ZR. rewrite RD in ZR.
  destruct (zr_dD_facts _ _ _ _ ZR) as (L & sa & b' & ELB & ES & DQ & DR & PT & DCL & ZOK & _).
  destruct DQ as [(p3 & resv & ZQ) ST]. unfold zs_priv_cells in ZQ. subst S.
  unfold dsd_adler. change (DSD the_zapiD) with dstream.
  destruct ZOK as (_ & _ & ADL & _).
  split; [| exact ADL].
  do 6 eexists. exists p3, resv. exact ZQ.
Qed.
End WithCeiling0.
