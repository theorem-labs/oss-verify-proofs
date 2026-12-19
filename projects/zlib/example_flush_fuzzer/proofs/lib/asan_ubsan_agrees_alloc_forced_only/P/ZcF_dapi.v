(* SPDX-License-Identifier: MIT *)

From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Stream Require Private.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.Contracts.Framework Require Spatial.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac Image Arr ITree Nodes MonadX.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Malloc Require Import MallocBlocks Malloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.MallocP Require Import RMallocRep RMalloc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Malloc Monad ZApi ZHarness ZInst ZTarget ZApiC ZHarnessC ZInstC ZTargetC Target Prog.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import ZApiF ZHarnessF ZInstF ZTargetF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Layout Drv_kit Zlib_iface Zh_kit Z_kit Z_dview Z_drep Z_zrd Zg_defl_path2 Zg_defl_pathi2 Zg_dinit_modelG Zg_dinit_ifaceG Zc_zrd Zc_iface.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Z_trees_iface Zg_dinitGm1 Zg_dend2F.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState ZApiInst ZApiInstC ZTaint ZTaintC HarnessCompress ZApiInstF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.P Require Import Rnd.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZcF_dapi () := "K47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes6option00I47Corelib4Init9Datatypes4prod00I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=deflate_state00I99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface4ZRet00K47Corelib4Init9Datatypes6option01K47Corelib4Init9Datatypes4prod01K99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState=deflate_state01K47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive03I47Corelib7Numbers7BinNums1Z00C56Stdlib5FSets<FMapPositive;PositiveMap1tK47Corelib7Numbers7BinNums1Z01K56Stdlib5FSets<FMapPositive;PositiveMap4tree01K47Corelib7Numbers7BinNums1Z03K56Stdlib5FSets<FMapPositive;PositiveMap4tree02K47Corelib7Numbers7BinNums1N01C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z5ZProg3blkK47Corelib7Numbers7BinNums1N02K99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z<DeflateState5cstrm01K47Corelib4Init9Datatypes4list01K99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface4ZRet01K99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z6ZIface5zstrm01I47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlibDexample_flush_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1Z?HarnessCompress6dinitC".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(* the model at Z_DEFAULT_COMPRESSION is the model at 6 (deflateInit2_ sets level = 6 first) *)
Lemma dinitC_m1 : dinitC (-1) = dinitC 6.
Proof. ltac2:(KReplay.run1 (kr_t_ZcF_dapi ()) [] "p%1p'2g0000g000JS10g000lS11Q10g001LS12O1g003@S13O2S14O1S15g004eS16Q14g005GS17Q10Q12O1Q13Q16Q12g005gg007[S18g0089S19g008^S1:Q19Q1:Q19g009CS1;O1O1S1<O1O1O1O1Q17Q11g009hS1=Q1=Q1=pB1000O2S1>g00:FS1?Q1=O1Q17Q1=Q1=Q1=pB1000Q18Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q19Q1;O1O1S1@O1S1AO1S1BO1O1O1S1CO1O1O1O1O1O1O1S1DO1S1EO1O1S1FQ1=g00;0S1Gi201xpB0120O4g00;NS1HQ1=O1O4S1IQ1FQ1GQ1GQ18Q1;O1Q1GQ1GQ18Q1AO1S1Jg00<=S1KQ19Q1;O1O1Q18Q1EO1S1LQ18Q1:Q1:Q1:Q1;O1O1O1S1MO1S1NQ18Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1MO1O1O1O1O1O1O1O1O1O1O1O1S1OQ1IQ1FQ17Q1>Q1?Q1=O1Q17Q1=Q1=Q1=pB1000Q1LQ1=Q1GpB0120O4S1PQ1HQ1=O1O4Q17Q1>Q1?Q1=O1Q1Pg00<[S1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1HQ1=O1Q16Q1=Q1GO2S1RQ1HQ1=O1O4S1SQ1RQ1HQ1=O1O4S1TQ1RQ1SO4S1UQ1RQ1QQ1=Q1SQ1RQ1SO4S1VO4S1WQ1RQ1QQ1=Q1VQ1RQ1VO4S1XO4S1YQ1RQ1QQ1=Q1XQ1RQ1XO4S1ZO4Q1RQ1QQ1=Q1ZQ1RQ1ZO4S1[O4Q1RQ1QQ1=Q1[Q1RQ1[O4S1\O4Q1RQ1QQ1=Q1\Q1RQ1\O4S1]O4Q1RQ1QQ1=Q1]Q1RQ1]O4S1^O4Q1RQ1QQ1=Q1^Q1RQ1^O4S1_O4Q1RQ1QQ1=Q1_Q1RQ1_O4S1`O4Q1RQ1QQ1=Q1`Q1RQ1`O4S1aO4Q1RQ1QQ1=Q1aQ1RQ1aO4S1bO4Q1RQ1QQ1=Q1bQ1RQ1bO4S1cO4Q1RQ1QQ1=Q1cQ1RQ1cO4O4O4Q1GQ1LQ1NQ1OQ18Q1<O1Q1GQ18Q19Q1;O1O1S1dQ1GQ1GQ1GQ1GQ1GQ1dQ18Q1CO1S1eQ18Q1BO1S1fQ18Q19Q1:Q1;O1O1O1S1gQ1GQ1JQ1eQ17Q1>Q1?Q1=O1Q17Q1=Q1=Q1=pB1000Q18Q1:Q19Q1:Q1:Q1:Q1:Q1AO1O1O1O1O1O1O1Q1=Q1GpB0120O4S1hQ1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1WQ1RQ1WO4S1iQ1RQ1iO4S1jQ1RQ1jO4S1kQ1RQ1kO4Q1RQ1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1QQ1=Q1HQ1=O1Q16Q1=Q18Q1;O1O2Q1HQ1=O1O4Q1RQ1HQ1=O1O4Q1RQ1SO4Q1RQ1VO4Q1RQ1WO4Q1RQ1iO4Q1RQ1jO4Q1RQ1QQ1=Q1jQ1RQ1QQ1=Q1iQ1RQ1YO4O4O4O4O4Q17Q1>Q1?Q1=O1Q1hQ1HQ1=O1O4S1lQ17Q1>Q1?Q1=O1Q17Q1=Q1=Q1=pB1000Q18Q1:Q19Q1MO1O1O1Q1=Q1GpB0120O4S1mQ1QQ1=Q1ZQ1RQ1QQ1=Q1XQ1RQ1QQ1=Q1VQ1RQ1TO4O4O4O4Q17Q1>Q1?Q1=O1Q1mQ1HQ1=O1O4Q17Q1>Q1?Q1=O1Q17Q1=Q1=Q1=pB1000Q18Q1:Q1:Q1:Q1@O1O1O1O1Q1=Q1GpB0120O4S1nQ1QQ1=Q1QQ1=Q1UQ1RQ1UO4S1oQ1RQ1oO4O4Q17Q1>Q1?Q1=O1Q1nQ1HQ1=O1O4Q1GQ1GQ1GQ17Q1>Q1?Q1=O1Q17Q1=Q1=Q1=pB1000Q1fQ1=Q1GpB0120O4Q1HQ1=O1O4Q1lQ1GQ1GQ1lQ18Q1DO1Q1GQ18Q1:Q19Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1:Q1<O1O1O1O1O1O1O1O1O1O1O1O1O1O1Q1GQ1GQ1GQ1GQ1GQ1GQ1Gg00=JQ16g00=hS1pg00?IS1qQ1;O1O2Q16Q1pQ1qQ19Q1;O1O1O2Q16Q1pQ1qQ1:Q1;O1O1O2Q16Q1pQ1qQ1@O1O2g00?gQ17Q1>Q1?Q1=O1Q17Q1=Q1=Q1=pB1000Q1GQ1=Q1GpB0120O4Q1HQ1=O1O4Q1GQ1Gg00ASS1rQ1=O1Q1GQ1GQ1GQ1KQ1;O1Q1dQ18Q1;O1O:OrO2g00B3Q1GQ1rQ1=O1g00CXQ1GQ1GQ18Q1;O1Q1dQ1KQ1;O1O5Q1GO4O4O2O2g00E>Q15g00EXS1sQ1KQ1;O1O1Q1sQ1gO1O3do").
Qed.

Lemma zdc_init_m1 : zdc_init (-1) = zdc_init 6.
Proof. unfold zdc_init, dsC, dzC. rewrite dinitC_m1. reflexivity. Qed.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.
Local Transparent the_zapi the_zapiC the_zapiF.

Lemma deflate_initF_progG : deflate_initF lops the_zapiF = dinit_progG.
Proof. reflexivity. Qed.

Lemma deflate_endF_end : forall b, deflate_endF lops b = ZTarget.deflate_end lops b.
Proof. intros [[[[? ?] ?] ?] ?]. reflexivity. Qed.

(* compress's P/Zc_dapi l.27-37 (that text is red over r7+; these two do not depend on its interface) *)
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

Lemma df_init_F : df_init the_zapiF = zdc_init 6.
Proof. cbn [df_init the_zapiF zinstF]. exact zdc_init_m1. Qed.

Section DINIT.
  Hypothesis MALLOC : rmalloc_stmt.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HBD : RHEAP_blocks_disjoint_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.
  Hypothesis HTRI : tr_init_stmt.

  Theorem deflateInit_okF : forall R : zreps, Zlib_iface.zr_d R = zr_dC -> deflateInit_stmtF R.
  Proof.
    intros R RD. unfold deflateInit_stmtF. intros until canary. intros ENV ZS SIF LOSP SP16 FRM -> -> -> ->.
    rewrite deflate_initF_progG.
    eapply implM_mono.
    { eapply (deflateInit_proofGm1 MALLOC FREE HND HBR HBD HFRAME HTRI);
        [exact ENV| exact ZS| exact SIF| exact LOSP| exact SP16| exact FRM| reflexivity| reflexivity| reflexivity| reflexivity]. }
    cbv beta. intros r s' ms' PO. unfold deflateInit_postG in PO. unfold deflateInit_postF.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & -> & PO).
    do 15 eexists. exists F', fc', m'. split; [reflexivity|].
    destruct r as [b|].
    - destruct PO as (As & Aw & Ap & Ah & Ab & G & LPE & HA0 & PUB & DQ & DCL). exists As, Aw, Ap, Ah, Ab.
      split; [exact LPE|]. split; [exact HA0|]. split; [exact PUB|].
      rewrite df_init_F.
      split; [unfold dsf_tin; rewrite (dzC_init_scalars 6 ltac:(lia)); reflexivity|].
      split; [unfold dsf_tout; rewrite (dzC_init_scalars 6 ltac:(lia)); reflexivity|].
      cbv beta iota delta [Spatial.holds Private.direct Private.shadow].
      rewrite RD. rewrite (blk5_zd_blocks b S As Aw Ap Ah Ab 0 0).
      set (L0 := Z_drep.mkDL S As Aw Ap Ah Ab 0 0) in *.
      replace S with (dl_S L0) by reflexivity.
      apply (zr_dC_init m' L0 b G 6 ltac:(lia)); [| exact DCL].
      unfold dinitG_of, zsG in DQ. unfold dinitC_of. exact DQ.
    - exact PO.
  Qed.
End DINIT.

Section DEND.
  Hypothesis FREE : rfree_stmt.
  Hypothesis HND : RHEAP_blocks_nodup_stmt.
  Hypothesis HBR : RHEAP_block_range_stmt.
  Hypothesis HFRAME : RHEAP_frame_stmt.

  Theorem deflateEnd_okF : forall R : zreps, Zlib_iface.zr_d R = zr_dC -> deflateEnd_stmtF R.
  Proof.
    intros R RD. unfold deflateEnd_stmtF. intros until canary. intros ENV PUB ZR SIF LOSP SP16 FRM ->.
    rewrite RD in ZR. destruct ZR as (L & sa & b' & ELB & ES & DQ & DR & PT & DCL & ZOK).
    destruct (zd_blocks_inj b b' As Aw Ap Ah Ab L ELB) as (<- & -> & -> & -> & -> & ->).
    rewrite ELB in ENV. subst S.
    rewrite deflate_endF_end.
    eapply implM_mono.
    { eapply (deflateEnd_drep2F FREE HND HBR HFRAME L sa (dz_z ds));
        [exact ENV| exact PUB| exact DQ| exact (zr_dC_check sa PT)| exact SIF| exact LOSP| exact SP16| exact FRM| unfold Z_DEFLATEEND_A; reflexivity]. }
    cbv beta. intros [] s' ms' PO. unfold deflateEnd_post2F in PO. unfold deflateEnd_postF.
    destruct PO as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & F' & fc' & m' & -> & LPE & HA0 & RAW).
    do 15 eexists. exists F', fc', m'. split; [reflexivity|].
    split; [exact LPE|]. split; [| exact RAW].
    rewrite HA0. rewrite (zr_dC_dend2 sa ds DR PT). reflexivity.
  Qed.
End DEND.
End WithCeiling0.
