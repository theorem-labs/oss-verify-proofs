                                                                                                                       
                                                                                                                     
                                                                                                                       
                                                                                                          
                                                                                                                   
                                
From Stdlib Require Import ZArith List Lia.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Monad Stdio AsanCtrl AsanCtrlProps AsanQTot AsanQTotM AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require RSimProg StepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import AcctCore ExecF ITreeAU2 ModelX NodesA TsafeQA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.AS Require BackingAlgebra.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AProto.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokInvA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.MokA Require HighWaterA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokLogicA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.ASU.MokA Require MokRulesA.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

                                              
Definition vmeqA (mo mo' : Model) : Prop :=
  m_vmmaps mo' = m_vmmaps mo /\ m_vm_lazy mo' = m_vm_lazy mo /\ m_vm_materialized mo' = m_vm_materialized mo.

Lemma io_vmeq : forall n mo rsp mo' evs, RSimProg.io_node n -> nstep n mo rsp mo' evs -> vmeqA mo mo'.
Proof.
  intros n mo rsp mo' evs Hio Hst. unfold vmeqA.
  destruct n; cbn [RSimProg.io_node] in Hio; try contradiction; cbn [nstep] in Hst;
  repeat match goal with
    | H : False |- _ => destruct H
    | H : _ /\ _ |- _ => destruct H
    | H : _ \/ _ |- _ => destruct H
    | H : exists _, _ |- _ => destruct H
    | H : open_result _ _ _ _ |- _ => unfold open_result in H
                                                                                                                    
                                                                                                                   
    | H : context [orel0x] |- _ => unfold orel0x in H
    | H : context [oshort] |- _ => unfold oshort in H
    | H : context [orel] |- _ => unfold orel in H
    | H : context [oarm_rel] |- _ => unfold oarm_rel in H
    | H : context [Z.eqb 0 0] |- _ => rewrite Z.eqb_refl in H
    | H : context [resolved_rel] |- _ => unfold resolved_rel in H
    | H : context [open_ok_rel] |- _ => unfold open_ok_rel in H
    | H : context [let _ := _ in _] |- _ => cbv zeta in H
    | H : context [match ?x with _ => _ end] |- _ => destruct x
    | H : context [if ?b then _ else _] |- _ => destruct b
    | H : mo' = _ |- _ => subst mo'
    end.
  all: (split; [reflexivity| split; reflexivity]).
Qed.

Lemma nstepA_io : forall n mo rsp mo' evs, RSimProg.io_node n -> nstepA n mo rsp mo' evs -> nstep n mo rsp mo' evs.
Proof. intros n mo rsp mo' evs Hio Hst. destruct n; cbn [RSimProg.io_node] in Hio; try contradiction; exact Hst. Qed.

Lemma nonlazy_vmeq : forall mo mo', vmeqA mo mo' -> nonlazy_bytes mo' = nonlazy_bytes mo.
Proof. intros mo mo' (E1 & E2 & _). unfold nonlazy_bytes. rewrite E1, E2. reflexivity. Qed.

Lemma kall_vmeq : forall B6 L6 B8 NL0 N0 Y0 st mo mo', vmeqA mo mo' ->
  D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 st mo -> D17b.ASU.MokA.MokInvA.kall B6 L6 B8 NL0 N0 Y0 st mo'.
Proof.
  intros B6 L6 B8 NL0 N0 Y0 st mo mo' HV [K X]. pose proof HV as (E1 & E2 & E3).
  pose proof (nonlazy_vmeq _ _ HV) as EN. split.
  - destruct K; constructor; rewrite ?E1, ?E2, ?E3, ?EN; assumption.
  - destruct X; constructor; unfold BackingAlgebra.model_ivs_wf in *; rewrite ?E1, ?E2, ?E3; assumption.
Qed.

Lemma finvy_vmeq : forall NA0 k st mo mo' RNG A, vmeqA mo mo' ->
  D17b.ASU.MokA.MokInvA.mok_finvy NA0 k st [] mo RNG A -> D17b.ASU.MokA.MokInvA.mok_finvy NA0 k st [] mo' RNG A.
Proof.
  intros NA0 k st mo mo' RNG A (E1 & E2 & E3) [F L N]. constructor; [rewrite E2; exact F| exact L| exact N].
Qed.

Lemma acct_vmeq : forall NMAX RNG A mo mo', vmeqA mo mo' -> acct_ok NMAX RNG A mo -> acct_ok NMAX RNG A mo'.
Proof.
  intros NMAX RNG A mo mo' HV (F & L & R). pose proof HV as (E1 & E2 & E3).
  split; [rewrite E2; exact F|]. split; [exact L|]. rewrite (nonlazy_vmeq _ _ HV), E1. exact R.
Qed.

Section Io.
  Context {rc : runConstT}.
  Variable NMAX : nat.
  Variables (B6 L6 B8 NL0 NA0 N0 Y0 K_SEC : Z) (H : Z -> Z) (LIM : Z).
                                                                 
  Hypothesis MI2 : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> RSimProg.io_node n ->
    minv (strip mo) -> m_halted mo = None -> minv (strip mo') /\ m_halted mo' = None.

  Local Notation OWNA := (D17b.ASU.MokA.MokRulesA.OWNA_A LIM).
  Local Notation INV := (D17b.ASU.MokA.MokLogicA.INV NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA).

  Lemma inv_io : forall X s mo rsp mo' evs n RNG A k, RSimProg.io_node n -> nstep n mo rsp mo' evs ->
    INV X s mo RNG A k -> INV X s mo' RNG A k.
  Proof.
    intros X s mo rsp mo' evs n RNG A k Hio Hst (HO & HK & HF & Ha & Hhw & Hhk & Hk).
    pose proof (io_vmeq _ _ _ _ _ Hio Hst) as HV. pose proof HV as (E1 & E2 & E3).
    destruct HO as (Hak & ND & Hin & Hout & Hq & Hl & [Hmin Hmat] & Hhalt & Hfa).
    destruct (MI2 _ _ _ _ _ Hst Hio Hmin Hhalt) as [Hmin' Hhalt'].
    split.
    { split; [exact Hak|]. split; [exact ND|]. split; [exact Hin|]. split; [exact Hout|]. split; [exact Hq|].
      split; [rewrite E1; exact Hl|]. split; [split; [exact Hmin'| rewrite E3; exact Hmat]|]. split; [exact Hhalt'| exact Hfa]. }
    split; [exact (kall_vmeq _ _ _ _ _ _ _ _ _ HV HK)|]. split; [exact (finvy_vmeq _ _ _ _ _ _ _ HV HF)|].
    split; [exact (acct_vmeq _ _ _ _ _ HV Ha)|]. split; [exact Hhw|]. split; [exact Hhk| exact Hk].
  Qed.

  Theorem io_rule_ok : D17b.ASU.MokA.MokLogicA.IO_RULE NMAX B6 L6 B8 NL0 NA0 N0 Y0 K_SEC H OWNA.
  Proof.
    intros X Y n dec Q Hio. apply D17b.ASU.MokA.MokLogicA.mspecT_sys.
    intros s mo RNG A k (HI & HS & HQ). pose proof HI as (HO & _ & _ & Ha & _).                                                      
    pose proof HO as (_ & _ & _ & _ & _ & _ & Hmin & Hhalt & _).
    split; [exact Ha|]. split.
    { unfold D17b.ASU.MokA.MokA.PhiA. split; [exact Hmin|]. split; [exact Hhalt|].
      destruct n; cbn [RSimProg.io_node] in Hio; try contradiction;
        unfold nsafeA, nsafeA0, nslack, StepB.NF, D17b.ASU.MokA.MokA.noNR, D17b.ASU.MokA.MokA.roomA; repeat split; try exact HS. }
    intros rsp mo' evs Hst. pose proof (nstepA_io _ _ _ _ _ Hio Hst) as Hst'.
    pose proof (inv_io _ _ _ _ _ _ _ _ _ _ Hio Hst' HI) as HI'.
    exists RNG, A. split.
    { destruct n; cbn [RSimProg.io_node] in Hio; try contradiction;
        unfold D17b.ASU.MokA.MokA.fstepS2, D17b.DUAU.Tr2.AsanW.AProto.fstepS, fstepA; split; reflexivity || exact I. }
    split.
    { destruct n; cbn [RSimProg.io_node] in Hio; try contradiction; unfold D17b.ASU.MokA.MokA.alw_stepA; intros p Hp; exact Hp. }
    split; [eapply D17b.ASU.MokA.MokLogicA.INV_acct; exact HI'|].
    intros a Hd. exists k. split; [lia|]. exact (HQ rsp mo' evs a Hst Hd HI').
  Qed.
End Io.
