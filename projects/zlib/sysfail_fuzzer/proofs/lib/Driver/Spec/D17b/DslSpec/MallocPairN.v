(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState ITree Nodes Decode Image InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP MPaths STree Malloc Stdio Driver
  PState Prog StepB KLink KEv KEvP ModelInv EquivShared EquivProg RSim RSimProg PTotal.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import TopLevel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DriverD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ProgD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZTopDsl. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ModelOKD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import RSimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import OldShims.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import NodesEvs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require OpenSafeR DecodeR2.
Import DecodeR2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import EquivD.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Notation rsimP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.rsim nstep nstep nexit nexit PhiP PhiP).
#[local] Notation STOTP := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.RSim.STOT (St:=PState) nstep (fun R0 => texit (R:=R0) nstep nexit)).

 
Lemma malloc_pairN0 : forall X n s10 s20, 0 <= n -> size_overflows n = false ->
  rsimP (fun s1 mo1 s2 mo2 => s1 = s10 /\ s2 = s20 /\ RXP X s1 mo1 s2 mo2) (raw_malloc n) (raw_malloc n)
        (fun r1 r2 s1 mo1 s2 mo2 => match r1, r2 with
                                    | Some p, Some q => RXP ((p, q, n) :: X) s1 mo1 s2 mo2 /\ n < 2^63
                                    | _, _ => False
                                    end).
Proof.
  intros X n s10 s20 Hn Hov. apply rsim_silent. intros s1 mo1 s2 mo2 (-> & -> & (H1 & H2 & Hso & Hfd & Hfs)) G1 G2.
  eexists _, _. split; [| split].
  - apply (raw_malloc_STOT (pX X) GT n s10 mo1 frame_ok_GT H1 Hn Hov G1).
  - apply (raw_malloc_STOT (qX X) GT n s20 mo2 frame_ok_GT H2 Hn Hov G2).
  - intros a s1' mo1' b s2' mo2' (p & -> & HO1 & Hn63 & Hso1 & _ & Hfd1 & Hfs1) (q & -> & HO2 & _ & Hso2 & _ & Hfd2 & Hfs2). cbn beta iota.
    split; [| exact Hn63]. unfold RXP. cbn [pX qX map fst snd]. splits; [exact HO1| exact HO2| congruence| congruence| congruence].
Qed.

 
Lemma malloc_pairN : forall X n, 0 <= n -> size_overflows n = false -> rsimP (RXP X) (raw_malloc n) (raw_malloc n) (QM RXP X n).
Proof.
  intros X n Hn Hov. apply rsim_pointwise. intros s1 mo1 s2 mo2 HR.
  eapply rsim_conseq; [apply (malloc_pairN0 X n s1 s2 Hn Hov)| intros ? ? ? ? (-> & -> & -> & ->); auto|].
  intros [p|] [q|] ? ? ? ? HQ; cbn [QM]; try exact HQ. exact (proj1 HQ).
Qed.

 
Lemma cmalloc_ovf : forall cs n, size_overflows n = true -> cmalloc cs n = SRet (strip cs, None).
Proof. intros cs n Hov. unfold cmalloc, malloc_core. rewrite Hov. reflexivity. Qed.

Lemma raw_malloc_ovf_STOT : forall n s mo, size_overflows n = true ->
  STOTP (raw_malloc n s) mo (fun r _ _ => r = None).
Proof.
  intros n s mo Hov. unfold raw_malloc.
  eapply STOT_bind with (P1 := fun a s' mo' => a = s /\ s' = s /\ mo' = mo); [exact (STOT_ret _ _ s s mo)|].
  intros a s' mo' (-> & -> & ->). cbv beta.
  rewrite (cmalloc_ovf (ps_m s) n Hov). cbn [membed].
  eapply STOT_bind with (P1 := fun x s' mo' => x = (strip (ps_m s), None) /\ s' = s /\ mo' = mo); [exact (STOT_ret _ _ _ s mo)|].
  intros x s' mo' (-> & -> & ->). cbv beta iota.
  eapply STOT_bind with (P1 := fun _ _ _ => True); [eapply STOT_mono; [exact (STOT_ret _ _ tt _ mo)| intros; exact I]|].
  intros u s'' mo'' _. cbv beta iota. eapply STOT_mono; [exact (STOT_ret _ _ None s'' mo'')|]. intros r ? ? (-> & _ & _). reflexivity.
Qed.

 
Lemma malloc_pairO : forall X n, size_overflows n = true ->
  rsimP (RXP X) (raw_malloc n) (raw_malloc n) (fun r1 r2 _ _ _ _ => r1 = None /\ r2 = None).
Proof.
  intros X n Hov. apply rsim_silent. intros s1 mo1 s2 mo2 _ _ _.
  eexists _, _. split; [| split].
  - exact (raw_malloc_ovf_STOT n s1 mo1 Hov).
  - exact (raw_malloc_ovf_STOT n s2 mo2 Hov).
  - intros a s1' mo1' b s2' mo2' Ha Hb. split; assumption.
Qed.
