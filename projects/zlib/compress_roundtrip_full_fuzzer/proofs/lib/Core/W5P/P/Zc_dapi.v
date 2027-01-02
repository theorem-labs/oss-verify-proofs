(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* unit-d            c2fam at 1.4 (                ): rt14v9f's 1.4 text (md5                                 ) + my c2fam edits (three-way merge over the 1.3.1 W5P carry w5/v9), conflicts resolved by hand. *)
(* w5-carry r2 (unit-d): P/Zc_dapi.v, source md5                                  *)
(* [comment removed for export] *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Stream.Private.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Contracts.Framework.Spatial.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.Arr ubsan_halts.Lib.ITree ubsan_halts.Lib.Nodes ubsan_halts.Lib.MonadX.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Malloc.MallocBlocks
  ubsan_halts.Malloc.Malloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMallocRep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.MallocP.RMalloc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Spec.Prelim
  ubsan_halts.Spec.Malloc ubsan_halts.Spec.Monad ubsan_halts.Spec.ZApi ubsan_halts.Spec.ZHarness
  ubsan_halts.Spec.ZInst ubsan_halts.Spec.ZTarget ubsan_halts.Spec.ZApiC ubsan_halts.Spec.ZHarnessC
  ubsan_halts.Spec.ZInstC ubsan_halts.Spec.ZTargetC ubsan_halts.Spec.Target ubsan_halts.Spec.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Layout.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Drv_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Zh_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5P.P.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Z_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_pathi2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_dinit_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_dinit_ifaceG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_dend2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zc_zrd.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zc_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.ZApiInst ubsan_halts.Z.ZApiInstC ubsan_halts.Z.ZTaint ubsan_halts.Z.ZTaintC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Ceiling.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Local Transparent the_zapi the_zapiC.

Lemma deflate_initC_progG : deflate_initC lops the_zapiC = dinit_progG.
Proof. reflexivity. Qed.

Lemma deflate_endC_end : forall b, deflate_endC lops b = ZTarget.deflate_end lops b.
Proof. intros [[[[? ?] ?] ?] ?]. reflexivity. Qed.

Lemma blk5_zd_blocks : forall (b : bptr * bptr * bptr * bptr * bptr) S As Aw Ap Ah Ab ni no,
  blk5_blocks b As Aw Ap Ah Ab = zd_blocks b (Z_drep.mkDL S As Aw Ap Ah Ab ni no).
Proof. intros [[[[sp wp] pp] hp] bp] S As Aw Ap Ah Ab ni no. reflexivity. Qed.

Lemma zd_blocks_inj : forall (b b' : bptr * bptr * bptr * bptr * bptr) As Aw Ap Ah Ab L,
  blk5_blocks b As Aw Ap Ah Ab = zd_blocks b' L -> b = b' /\ As = dl_As L /\ Aw = dl_Aw L /\ Ap = dl_Ap L /\ Ah = dl_Ah L /\ Ab = dl_Ab L.
Proof.
  intros [[[[sp wp] pp] hp] bp] [[[[sp' wp'] pp'] hp'] bp'] As Aw Ap Ah Ab L H.
  unfold blk5_blocks, zd_blocks in H. cbn [z_dpend z_dhead z_dprev z_dwin z_dstate the_zapi zinst] in H.
  injection H as -> -> -> -> -> -> -> -> -> ->. repeat split; reflexivity.
Qed.

Section DINIT.
  Hypothesis DINITG : forall lv, 0 <= lv <= 9 -> deflateInit_stmtG lv.
  (** W5 M2-callees (a), unit-d             Z_DEFAULT_COMPRESSION, the walk that takes a1 = -1 to level 6. *)
  Hypothesis DINITGD : deflateInit_stmtGx (-1) 6.

  (** the machine is passed [lva]; the model state is stated at [lv], a level 0..9 whose init is [lva]'s. *)
  Lemma deflateInit_proofCx : forall R : zreps, Zlib_iface.zr_d R = zr_dC -> forall lva lv, 0 <= lv <= 9 ->
    ZApiInstC.zdc_init lva = ZApiInstC.zdc_init lv -> deflateInit_stmtGx lva lv -> deflateInit_stmtC R lva.
  Proof.
    intros R RD lva lv Hlv EZ DG. unfold deflateInit_stmtC. intros until canary. intros ENV ZS SIF LOSP SP16 FRM -> -> -> ->.
    rewrite deflate_initC_progG.
    eapply implM_mono.
    { eapply DG; [exact ENV| exact ZS| exact SIF| exact LOSP| exact SP16| exact FRM| reflexivity| reflexivity| reflexivity| reflexivity]. }
    cbv beta. intros r s' ms' PO. unfold deflateInit_postG in PO. unfold deflateInit_postC.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & -> & PO).
    do 15 eexists. exists F', fc', m'. split; [reflexivity|].
    assert (EZ' : dc_init the_zapiC lva = dc_init the_zapiC lv) by exact EZ. rewrite EZ'. clear EZ EZ'.
    destruct r as [b|].
    - destruct PO as (As & Aw & Ap & Ah & Ab & G & LPE & HA0 & PUB & DQ & DCL). exists As, Aw, Ap, Ah, Ab.
      split; [exact LPE|]. split; [exact HA0|]. split; [exact PUB|].
      split; [unfold dsc_tin; cbn [dc_init zinstC]; rewrite (dzC_init_scalars lv Hlv); reflexivity|].
      split; [unfold dsc_tout; cbn [dc_init zinstC]; rewrite (dzC_init_scalars lv Hlv); reflexivity|].
      cbv beta iota delta [Spatial.holds Private.direct Private.shadow].
      rewrite RD. rewrite (blk5_zd_blocks b S As Aw Ap Ah Ab 0 0).
      set (L0 := Z_drep.mkDL S As Aw Ap Ah Ab 0 0) in *.
      replace S with (dl_S L0) by reflexivity.
      cbn [dc_init zinstC]. apply (zr_dC_init m' L0 b G lv Hlv); [| exact DCL].
      unfold dinitG_of, zsG in DQ. unfold dinitC_of. exact DQ.
    - exact PO.
  Qed.

  Theorem deflateInit_proofC : forall R : zreps, Zlib_iface.zr_d R = zr_dC -> forall lv, -1 <= lv <= 9 -> deflateInit_stmtC R lv.
  Proof.
    intros R RD lv Hlv. destruct (Z.eq_dec lv (-1)) as [->|NE].
    - exact (deflateInit_proofCx R RD (-1) 6 ltac:(lia) Zc_zrd.zdc_init_dflt DINITGD).
    - exact (deflateInit_proofCx R RD lv lv ltac:(lia) eq_refl (DINITG lv ltac:(lia))).
  Qed.
End DINIT.

Section DEND.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.

  Theorem deflateEnd_proofC : forall R : zreps, Zlib_iface.zr_d R = zr_dC -> deflateEnd_stmtC R.
  Proof.
    intros R RD. unfold deflateEnd_stmtC. intros until canary. intros ENV PUB ZR SIF LOSP SP16 FRM ->.
    rewrite RD in ZR. destruct ZR as (L & sa & b' & ELB & ES & DQ & DR & PT & DCL & ZOK).
    destruct (zd_blocks_inj b b' As Aw Ap Ah Ab L ELB) as (<- & -> & -> & -> & -> & ->).
    rewrite ELB in ENV. subst S.
    rewrite deflate_endC_end.
    eapply implM_mono.
    { eapply (deflateEnd_drep2 FREE HND HBR HFRAME L sa (dz_z ds));
        [exact ENV| exact PUB| exact DQ| exact (zr_dC_check sa PT)| exact SIF| exact LOSP| exact SP16| exact FRM| unfold Z_DEFLATEEND_A; reflexivity]. }
    cbv beta. intros [] s' ms' PO. unfold deflateEnd_post2 in PO. unfold deflateEnd_postC.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & -> & LPE & HA0 & RAW).
    do 15 eexists. exists F', fc', m'. split; [reflexivity|].
    split; [exact LPE|]. split; [| exact RAW].
    rewrite HA0. rewrite (zr_dC_dend2 sa ds DR PT). reflexivity.
  Qed.
End DEND.
End WithCeiling0.
