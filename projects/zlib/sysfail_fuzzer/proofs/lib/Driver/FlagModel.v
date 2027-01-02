(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP A_hsiteS A_hsiteSA ArmKit25SA.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
Implicit Types d : DS.

Definition flag_refill d : DS :=
  if d_nbits d =? 0 then (let '(b, d1) := u8DA d in sd_nbits (sd_bits d1 b) 8) else d.
Definition flagD d : bool * DS :=
  let d1 := flag_refill d in (Z.odd (d_bits d1), sd_nbits (sd_bits d1 (Z.shiftr (d_bits d1) 1)) (d_nbits d1 - 1)).

Section Run.
  Context {St : Type}.
  #[local] Abbreviation MDS := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslMonad.MD St aptrA DslZlibS.zt DslZlibS.zobj).
  Lemma dsl_flag_run : forall d (st : St), (DslPrimD.dsl_flag : MDS bool) d st = mret (flagD d) st.
  Proof.
    intros d st. unfold DslPrimD.dsl_flag, flagD, flag_refill, u8DA, DslPrimD.dsl_u8.
    unfold bindD, pureD, retD, getD, modifyD, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.modify, mbind, mret, mget. cbn [ITree.ebind ITree.bind fst snd].
    destruct (d_nbits d =? 0); cbn [ITree.ebind ITree.bind fst snd]; [destruct (d_fe d <=? d_pc d); cbn [ITree.ebind ITree.bind fst snd]|]; reflexivity.
  Qed.
End Run.

Lemma sd_bits_fields : forall d b, d_pc (sd_bits d b) = d_pc d /\ d_fe (sd_bits d b) = d_fe d /\ d_prog (sd_bits d b) = d_prog d /\ d_bits (sd_bits d b) = b /\ d_nbits (sd_bits d b) = d_nbits d.
Proof. intros d b. destruct d; repeat split; reflexivity. Qed.
Lemma sd_nbits_fields : forall d k, d_pc (sd_nbits d k) = d_pc d /\ d_fe (sd_nbits d k) = d_fe d /\ d_prog (sd_nbits d k) = d_prog d /\ d_bits (sd_nbits d k) = d_bits d /\ d_nbits (sd_nbits d k) = k.
Proof. intros d k. destruct d; repeat split; reflexivity. Qed.

Lemma land1_b2z_odd : forall x, 0 <= x -> Z.b2z (Z.odd x) = Z.land x 1.
Proof.
  intros x Hx. change (Z.land x 1) with (Z.land x (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  rewrite Zmod_odd. destruct (Z.odd x); reflexivity.
Qed.

Lemma flag_sim : forall hp PAY CFG d c, vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.b2z (fst (flagD d)) = flag_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (flagD d)) (flag_vmc c (to_bytes (d_prog d)))
  /\ vm_wf (snd (flagD d)) /\ dkeepA d (snd (flagD d)).
Proof.
  intros hp PAY CFG d c REL WF.
  pose proof REL as (E1 & E2 & E3 & E4 & E5 & Erest).
  pose proof REL as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & EB & ENB).
  pose proof (vw_bits _ WF) as RB. pose proof (vw_nbits _ WF) as RNB. pose proof (vw_cur _ WF) as CUR. pose proof (vw_prog _ WF) as FB.
  unfold flagD, flag_refill, flag_val, flag_vmc, flag_bits, flag_nbits, flag_pc. rewrite ENB, EB, E3, E5.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  -
    pose proof (u8_simA hp PAY CFG d c REL WF) as (A1 & R1 & W1 & K1). destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in A1, R1, W1, K1.
    change (b = u8_val c (to_bytes (d_prog d))) in A1.
    change (vm_rel hp PAY CFG d1 (set_pc c (u8_pc c))) in R1.
    pose proof (u8_val_range c (to_bytes (d_prog d))) as BR. rewrite <- A1 in BR.
    rewrite (u8_val_obyte c (to_bytes (d_prog d))) in A1. rewrite (u8_pc_obyte c (to_bytes (d_prog d))) in R1. rewrite E3, E5 in A1, R1.
    rewrite <- A1. cbn [fst snd].
    pose proof (sd_bits_fields d1 b) as (P1 & F1 & G1 & B1 & N1).
    pose proof (sd_nbits_fields (sd_bits d1 b) 8) as (P2 & F2 & G2 & B2 & N2).
    rewrite B2, B1, N2.
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof R1 as RR. unfold vm_rel in RR |- *. destruct d1; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct K1 as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?); destruct d1; cbn in *; subst; repeat split; reflexivity].
      destruct W1; destruct d1; cbn in *; subst; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  -
    cbn [fst snd].
    split; [apply land1_b2z_odd; lia|].
    split.
    + pose proof REL as RR. unfold vm_rel in RR |- *. destruct d; cbn in *; vmcbn_in RR; vmcbn.
      repeat match type of RR with _ /\ _ => destruct RR as [? RR] end. subst. repeat split; try assumption; try reflexivity; try lia.
    + split; [| destruct d; cbn; repeat split; reflexivity].
      destruct WF; destruct d; cbn in *; constructor; cbn; try assumption; try lia.
      rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma flagD_mf : forall d, d_pc d <= d_fe d -> mfSA 0 d (snd (flagD d)).
Proof.
  intros d LE. unfold flagD, flag_refill, u8DA.
  destruct (d_nbits d =? 0), (Z.leb_spec (d_fe d) (d_pc d)); cbn [fst snd];
    destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

Lemma flagD_dinv : forall d, dinv d -> dinv (snd (flagD d)).
Proof.
  intros d DI. pose proof (vw_cur _ (di_wf _ DI)) as (_ & LE & _).
  pose proof (vw_bits _ (di_wf _ DI)) as RB. pose proof (vw_nbits _ (di_wf _ DI)) as RNB.
  unfold flagD, flag_refill.
  destruct (Z.eqb_spec (d_nbits d) 0) as [NB0|NBp].
  - pose proof (u8D_prstep d) as PS.
    destruct (u8DA d) as [b d1] eqn:EU. cbn [fst snd] in PS |- *.
    pose proof (prstep_dinv _ _ PS LE DI) as D1.
    assert (Hb : 0 <= b < 256).
    { unfold u8DA in EU. destruct (d_fe d <=? d_pc d); [injection EU as <- _; lia|]. injection EU as E _. rewrite <- E.
      unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.Prelim.znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
      pose proof (bytes_ok_nthN (N.of_nat (Z.to_nat (d_pc d))) (d_prog d) 0 (vw_prog _ (di_wf _ DI)) ltac:(lia)) as R.
      rewrite nthN_nth, Nat2N.id in R. exact R. }
    destruct D1 as [W1 L1 A1 H1 B1 I1]. destruct W1. destruct d1; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
  - cbn [fst snd]. destruct DI as [W L A H0 HB HI]. destruct W. destruct d; cbn in *.
    constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 1) with 2. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia].
Qed.

Lemma steps d : d_steps (snd (flagD d)) = d_steps d.
Proof.
  unfold flagD, flag_refill, u8DA. destruct (d_nbits d =? 0), (d_fe d <=? d_pc d); reflexivity.
Qed.

Lemma ready hp PAY CFG d c : vm_rel hp PAY CFG d c -> vm_wf d -> flag_ok c.
Proof.
  intros rel wf. destruct rel as (_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&_&bits&nbits).
  unfold flag_ok. rewrite bits, nbits. exact (conj (vw_bits _ wf) (vw_nbits _ wf)).
Qed.
