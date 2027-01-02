(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOpenFrameAU DriverAstrRepAU DriverAstrStreamLawsAU GzipOpenEvictAU.
 
From Stdlib Require Import ZArith NArith List Lia Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require PendingPrefix.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import LibRepA PendingFrameA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PendingVictimA PendingStateA PendingModelA PendingLawsA PendingKillA ArmKeepKitSAU KillKitSA
    A_hinsPfA RuntimeInsertionA DriverGzipSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOpenInsertAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU ArmStmtSAUx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.
Local Open Scope Z_scope.

Section Pending.
  Context {rc : runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AMallocIface.
  Variable kit : mem -> Prop.
  Variable close_depth : Z.
  Variable resv : list (Z*Z).
  #[local] Abbreviation HR := DriverAstrStreamLawsAU.fixed.
  #[local] Abbreviation site := (RuntimeInsertionA.kill_at kit (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv)
                 (ZArmsModelSA.ZKGA resv) hpA AI close_depth resv).

  Variable fixed : forall HA F d i victim, site (HR HA) victim F i d.

  Lemma kill opened pv n nb F d i victim : site (DriverAstrOpenFrameAU.pending opened n pv nb) victim F i d.
  Proof.
    unfold RuntimeInsertionA.kill_at.
    destruct (h_p (nthN i (d_h d) h_empty)) as [[bs|bs|z ds|z iz|g|f]|] eqn:E; try exact I.
    3: intro reserved; unfold DriverGzipSiteA.kill.
    all: try unfold kill_stmtSAU.kill_stmtPSAU; intros until LBL; intros CTX FP MK INV; intros.
    all: pose proof MK as (_ & _ & _ & _ & _ & _ & _ & [(NL & L0 & bl & HA & -> & G & B & lr & pm & fresh & rep & words & zok) buffer] & _).
    all: set (dc := sd_blocks d bl) in *.
    all: pose proof (minvKc_pushA hpA AI _ (HR HA) F RNG i victim d bl s m c LA NL L0 MK (conj lr buffer)) as entry.
    all: fold dc in entry.
    all: pose proof (fixed HA (pushlbA F NL) dc i victim) as run.
    all: unfold RuntimeInsertionA.kill_at in run; change (d_h dc) with (d_h d) in run; rewrite E in run.
    all: pose proof (actx_site_pushlbA F NL CTX) as cctx; pose proof (fpA_pushlbA F NL RNG FP) as ffp.
    all: pose proof (PendingStateA.remove nb d bl B INV) as inv0; fold dc in inv0.
    all: pose proof (PendingVictimA.slot_fresh m dc _ LA L0 HA i _ nb lr E fresh) as disjoint.
    all: assert (lift : PendingPrefix.addnb nb (hclr i dc) = hclr i d) by
       (rewrite <- PendingPrefix.hclr_addnb; unfold dc; now rewrite (PendingStateA.restore nb d bl B)).
    all: rewrite <- lift at 1.
    all: first [apply (PendingModelA.deflate resv nb _ _ _ _ _ _ _ disjoint)
               |apply (PendingModelA.inflate resv nb _ _ _ _ _ _ _ disjoint)
               |apply (PendingModelA.gzip resv nb _ _ _ _ _ _ (proj2 (PendingVictimA.slot_gzip m dc _ LA L0 HA i _ lr inv0 E))
                                disjoint (PendingStateA.bounds nb d bl i B INV))].
    all: eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    all: try solve [first [eapply run|eapply (run reserved)]; eassumption].
    all: cbv beta; intros [[] dk] s' rng' ms' [fpk ret]; split; [exact fpk|].
    all: unfold kill_stmtSAU.kill_postPSAU in ret |- *; repeat lazymatch type of ret with ex _ => let w := fresh in destruct ret as [w ret]; exists w end.
    all: destruct ret as (pc & fc' & minv & pres & ar & stk & inv' & frame & writable); split; [exact pc|]; split; [exact fc'|].
    all: assert (gzframe : kill_frame_gz (hclr i dc) dk) by first [exact frame|now apply A_hinsPfA.kill_frame_gz_ofA].
    all: pose proof (DriverAstrStreamLawsAU.killing _ _ _ _ _ _ _ _ _ _ _ _ _ entry) as old_entry.
    all: apply DriverAstrStreamLawsAU.closed in minv as [old_post valid].
    all: split; [apply DriverAstrStreamLawsAU.closed; split; [|exact valid];
        eapply (GzipOpenEvictAU.preserve AI hpA F RNG rng' s s' m _ c i victim dc dk LA L0 HA opened pv n nb NL);
                 first [exact old_entry|exact old_post|exact gzframe|exact pres|exact G|exact pm|exact fresh|exact rep|exact words|exact zok]|].
    all: split; [intros a Ha HC; apply pres; [exact Ha|exact (aclient_pushlbA AI F NL _ a HC)]|].
    all: split; [exact ar|]; split; [exact stk|]; split; [exact (PendingStateA.reattach nb d dk bl i B INV inv' gzframe fresh)|].
    all: split; [rewrite <- lift; first [now apply PendingPrefix.kill_frame_addnb|now apply PendingPrefix.kill_frame_gz_addnb]|].
    all: intros a Ha (b & Hb & cell); apply writable; [exact Ha|]; exists b; split; [|exact cell].
    all: apply in_app_or in Hb as [Hb|Hb]; apply in_or_app; [left; apply in_or_app; now left|now right].
  Qed.
End Pending.
