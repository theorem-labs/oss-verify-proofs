(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCloseSiteAU DriverAstrFdHandleAU DriverAstrFdSlotAU DriverAstrKillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS DriverKillA DriverGzipSiteA DriverCloseSiteA
  DriverCloseDepthA DriverRuntimeKitA RuntimeInsertionA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FdHandleAU FdSlotAU.
Local Open Scope Z_scope.

Lemma clear fd d ps i : length (d_h d)=16%nat -> DriverAstrFdHandleAU.separate fd (d_h d) ps ->
 DriverAstrFdHandleAU.separate fd (d_h (hclr i d)) (set_nthN i ps 0).
Proof.
 intros L SEP j J LIVE NF.
 change (d_h (hclr i d)) with (set_nthN i (d_h d) h_empty) in *.
 rewrite !set_nthN_set_nth in *. destruct (Nat.eq_dec j (N.to_nat i)) as [EQ|NE].
 - subst j. rewrite nth_set_nth_same in LIVE by lia. contradiction.
 - rewrite nth_set_nth_other in LIVE,NF by exact NE. rewrite nth_set_nth_other by exact NE.
   exact (SEP j J LIVE NF).
Qed.
Section Insertion.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Variable native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv.
 Local Notation LR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
 Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
 Local Notation kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit.
 Local Notation depth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth.
 Local Notation laws := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.lib_lawsA_full.
 Local Notation D := (ZArmsModelSA.ZKDA resv).
 Local Notation I := (ZArmsModelSA.ZKIA resv).
 Local Notation G := (ZArmsModelSA.ZKGA resv).
 Lemma kill fd F d i victim : FD_BASE<=fd<FD_BASE+NFD ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.kill_at kit D I G hpA AI depth resv (DriverAstrFdHandleAU.pending fd) victim F i d.
 Proof.
  intro FR. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.kill_at.
  destruct (h_p (nthN i (d_h d) h_empty)) as [[b|b|z ds|z iz|g|f]|] eqn:E;try exact Logic.I.
  3: intro reserved;unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverGzipSiteA.kill.
  all: try unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_stmtPSAU; intros until LBL;
       intros ctx fp (err & vat & vm & wf & chain & scratch & heap & (lr & sep) & tail) di;intros.
  all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  1,3,5: first [eapply (DriverAstrKillAU.deflate resv _ _ _ _ _ victim E)
               |eapply (DriverAstrKillAU.inflate resv _ _ _ _ _ victim E)
               |eapply (DriverAstrCloseSiteAU.close resv native _ _ _ _ victim E reserved)];
       try eassumption;exists err;do 7 (split;[eassumption|]);exact tail.
  all: intros r st rng ms (kept & ret); split;[exact kept|].
  all: unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.kill_stmtSAU.kill_postPSAU in ret |- *;
       repeat lazymatch type of ret with ex _ => let w:=fresh in destruct ret as [w ret];exists w end.
  all: destruct ret as (pc & fc' & mrep & pres & ar & stk & inv & frame & writes).
  all: split;[exact pc|];split;[exact fc'|];split;[eapply DriverAstrFdSlotAU.at_site;eassumption|].
  all: split;[exact pres|];split;[exact ar|];split;[exact stk|];split;[exact inv|];split;assumption.
 Qed.
 Theorem placement fd : FD_BASE<=fd<FD_BASE+NFD ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.RuntimeInsertionA.pend_lawsA kit D I G LR hpA AI depth resv (DriverAstrFdHandleAU.pending fd) K_FD (ZO_fd fd) (fd+1) fd.
 Proof.
  intro FR. assert (POS:0<fd+1<2^64) by (unfold FD_BASE,NFD in FR;lia).
  constructor;[exact POS| | | | | | |].
  - intros m m' d ps la lb [lr S] frame arena. split;[eapply DriverAstrRepAU.frame;eassumption|exact S].
  - intros m d d' ps la lb [lr S] H T B A. split;[eapply DriverAstrRepAU.vm;eassumption|now rewrite H].
  - intros m d ps la lb e [lr S] INS. exact (ll_kindsA _ _ laws _ _ _ _ _ _ (proj1 lr) INS).
  - intros m d ps la lb i o [[lr buffer] S] IX E ZS. eapply (ll_zstrmA _ _ laws);eassumption.
  - intros m d ps la lb i [[lr buffer] S] H. split;[split;[eapply (ll_clearA _ _ laws); eassumption|exact buffer]|].
    eapply clear;[destruct lr as (ha & _ & _ & _ & _ & _ & _ & len & _);exact len|exact S].
  - intros;now apply kill.
  - intros;eapply DriverAstrFdHandleAU.file;eassumption.
 Qed.
End Insertion.
