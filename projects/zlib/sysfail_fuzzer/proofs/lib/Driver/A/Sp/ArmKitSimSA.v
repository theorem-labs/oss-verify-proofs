(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FlagModel.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require ITree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad DslPrimD VmCells VmRepA KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import H_flagP A_hsiteS A_hsiteSA ArmKit25SA A_nsiteS.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).

 
Definition flag_fillA (d : DS) : DS :=
  if d_nbits d =? 0 then (let '(b, d1) := u8DA d in sd_nbits (sd_bits d1 b) 8) else d.
Definition flagDA (d : DS) : bool * DS :=
  let d1 := flag_fillA d in (Z.odd (d_bits d1), sd_nbits (sd_bits d1 (Z.shiftr (d_bits d1) 1)) (d_nbits d1 - 1)).

Section ArmKitSimRun.
  Context {St : Type}.
  #[local] Abbreviation MDS := (MD St aptrA DslZlibS.zt DslZlibS.zobj).

   
  Lemma dsl_flag_runA : forall (d : DS) (st : St), (DslPrimD.dsl_flag : MDS bool) d st = mret (flagDA d) st.
  Proof.
    intros d st. unfold DslPrimD.dsl_flag, flagDA, flag_fillA, u8DA, DslPrimD.dsl_u8.
    unfold bindD, pureD, retD, getD, modifyD, DslPrimD.modify, mbind, mret, mget. cbn [ITree.ebind ITree.bind fst snd].
    destruct (d_nbits d =? 0); cbn [ITree.ebind ITree.bind fst snd];
      [destruct (d_fe d <=? d_pc d); cbn [ITree.ebind ITree.bind fst snd]|]; reflexivity.
  Qed.
End ArmKitSimRun.

Local Lemma sa_bits_fields : forall (d : DS) b, d_pc (sd_bits d b) = d_pc d /\ d_fe (sd_bits d b) = d_fe d /\ d_prog (sd_bits d b) = d_prog d
  /\ d_bits (sd_bits d b) = b /\ d_nbits (sd_bits d b) = d_nbits d.
Proof. intros d b. destruct d; repeat split; reflexivity. Qed.
Local Lemma sa_nbits_fields : forall (d : DS) k, d_pc (sd_nbits d k) = d_pc d /\ d_fe (sd_nbits d k) = d_fe d /\ d_prog (sd_nbits d k) = d_prog d
  /\ d_bits (sd_nbits d k) = d_bits d /\ d_nbits (sd_nbits d k) = k.
Proof. intros d k. destruct d; repeat split; reflexivity. Qed.
Local Lemma sa_land1_b2z_odd : forall x, 0 <= x -> Z.b2z (Z.odd x) = Z.land x 1.
Proof.
  intros x Hx. change (Z.land x 1) with (Z.land x (Z.ones 1)). rewrite Z.land_ones by lia. change (2 ^ 1) with 2.
  rewrite Zmod_odd. destruct (Z.odd x); reflexivity.
Qed.

 
Lemma flag_simA : forall (hp : option DslZlibS.zobj -> Z -> Prop) (PAY CFG : Z) (d : DS) (c : vmc),
  vm_rel hp PAY CFG d c -> vm_wf d ->
  Z.b2z (fst (flagDA d)) = flag_val c (to_bytes (d_prog d))
  /\ vm_rel hp PAY CFG (snd (flagDA d)) (flag_vmc c (to_bytes (d_prog d)))
  /\ vm_wf (snd (flagDA d)) /\ dkeepA d (snd (flagDA d)).
Proof. exact FlagModel.flag_sim. Qed.

 
Lemma prstep_mfA : forall d d' : DS, prstep d d' -> d_pc d <= d_fe d -> mfSA 0 d d'.
Proof.
  intros d d' (p & r & -> & B & R) LE. unfold upd_pr. destruct d; cbn in *.
  constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma mf_pcfeA : forall (k : Z) (d d' : DS), mfSA k d d' -> d_pc d' <= d_fe d'.
Proof. intros k d d' M. destruct M. lia. Qed.

Local Lemma sa_flag_bits_mf : forall k (d d1 : DS) b nb, mfSA k d d1 -> mfSA k d (sd_nbits (sd_bits d1 b) nb).
Proof. intros k d d1 b nb M. destruct M; destruct d1; constructor; cbn in *; assumption. Qed.

Local Lemma sa_flag_fill_mf : forall d : DS, d_pc d <= d_fe d -> mfSA 0 d (flag_fillA d).
Proof.
  intros d Hpc. unfold flag_fillA, u8DA. destruct (d_nbits d =? 0); [| apply mf_reflA; lia].
  destruct (Z.leb_spec (d_fe d) (d_pc d)); cbn [fst snd].
  - apply (sa_flag_bits_mf 0 d d). apply mf_reflA; lia.
  - apply (sa_flag_bits_mf 0 d). destruct d; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
Lemma flagDA_mf : forall d : DS, d_pc d <= d_fe d -> mfSA 0 d (snd (flagDA d)).
Proof. intros d Hpc. unfold flagDA. cbn [snd]. apply sa_flag_bits_mf. apply sa_flag_fill_mf. exact Hpc. Qed.

 
Lemma flagDA_dinv : forall d : DS, ArmSpecSA.dinv d -> d_pc d <= d_fe d -> ArmSpecSA.dinv (snd (flagDA d)).
Proof.
  intros d [W L A H0 HB HI] Hpc. unfold flagDA, flag_fillA, u8DA.
  assert (GEN : forall (d1 : DS) b nb, ArmSpecSA.dinv d1 -> 0 <= b < 256 -> 0 <= nb <= 8 -> ArmSpecSA.dinv (sd_nbits (sd_bits d1 b) nb)).
  { intros d1 b nb [W1 L1 A1 H1 B1 I1] Hb Hnb. constructor; try (destruct d1; cbn in *; assumption).
    destruct W1; destruct d1; constructor; cbn in *; try assumption. }
  pose proof (vw_bits _ W) as RB. pose proof (vw_nbits _ W) as RN. pose proof (vw_prog _ W) as FB. pose proof (vw_cur _ W) as CUR.
  destruct (Z.eqb_spec (d_nbits d) 0) as [N0|N1].
  - destruct (Z.leb_spec (d_fe d) (d_pc d)) as [LE|LT]; cbn [fst snd].
    + assert (E : d_bits (sd_nbits (sd_bits d 0) 8) = 0 /\ d_nbits (sd_nbits (sd_bits d 0) 8) = 8) by (destruct d; split; reflexivity).
      destruct E as [E1 E2]. rewrite E1, E2. change (Z.shiftr 0 1) with 0.
      apply GEN; [apply GEN; [constructor; assumption| lia| lia]| lia| lia].
    + assert (E : d_bits (sd_nbits (sd_bits (sd_pc d (d_pc d + 1)) (znth (d_prog d) (d_pc d))) 8) = znth (d_prog d) (d_pc d)
                  /\ d_nbits (sd_nbits (sd_bits (sd_pc d (d_pc d + 1)) (znth (d_prog d) (d_pc d))) 8) = 8) by (destruct d; split; reflexivity).
      destruct E as [E1 E2]. rewrite E1, E2.
      assert (RZ : 0 <= znth (d_prog d) (d_pc d) < 256).
      { unfold znth. destruct (Z.ltb_spec (d_pc d) 0); [lia|].
        destruct (nth_error (d_prog d) (Z.to_nat (d_pc d))) as [b|] eqn:EN.
        - rewrite (nth_error_nth _ _ _ EN). exact (proj1 (List.Forall_forall _ _) FB b (nth_error_In _ _ EN)).
        - apply nth_error_None in EN. rewrite nth_overflow by lia. lia. }
      apply GEN; [apply GEN; [| exact RZ| lia]| | lia].
      * constructor; try (destruct d; cbn in *; assumption). destruct W; destruct d; constructor; cbn in *; try assumption. lia.
      * split; [apply Z.shiftr_nonneg; lia| rewrite Z.shiftr_div_pow2 by lia; apply Z.div_lt_upper_bound; lia].
  - cbn [fst snd]. apply GEN; [constructor; assumption| | lia].
    split; [apply Z.shiftr_nonneg; lia| rewrite Z.shiftr_div_pow2 by lia; apply Z.div_lt_upper_bound; lia].
Qed.

 
Lemma vnote_dSA_mf : forall (fold : bool) (l : list Z) (d : DS), zlength l <= 239 -> d_pc d <= d_fe d -> mfSA 1 d (vnote_dA fold l d).
Proof.
  intros fold l d HL LE. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  unfold vnote_dA. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; exists []; reflexivity.
    + constructor; cbn -[Z.add fnv_fold zlength]; try reflexivity; try lia; [eexists [_]; reflexivity| exists []; reflexivity].
Qed.

 
Lemma vnote_dSA_dinv : forall (fold : bool) (l : list Z) (d : DS), zlength l <= 239 -> d_out_bytes d + 239 < 2^63 ->
  ArmSpecSA.dinv d -> ArmSpecSA.dinv (vnote_dA fold l d).
Proof.
  intros fold l d HL OB [W L A H00 HB HI]. assert (L0 : 0 <= zlength l) by (unfold zlength; lia).
  pose proof (vw_digest _ W) as DG. pose proof (fnv_fold_range l _ DG) as FG.
  unfold vnote_dA. destruct W. destruct d; cbn -[Z.ltb Z.add fnv_fold zlength] in *.
  destruct d_terse; cbn -[Z.add fnv_fold zlength].
  - constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ArmSpecSA.ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
  - destruct (Z.ltb_spec 262144 (d_out_written + zlength l)).
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ArmSpecSA.ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
    + constructor; [constructor| | | | |]; cbn -[Z.add fnv_fold zlength ArmSpecSA.ids_ok]; try assumption; try lia. destruct fold; cbn; lia.
Qed.
