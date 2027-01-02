(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts DslLogic VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZKillFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmSpecSA SpinePureSA DinvLiftA ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA ZKillFactsA ZLiftFactsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepD ZKillFacts ZLiftFacts.

Section DinvKeepDA_R.
  Context {rcA0 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable RESV : list (Z * Z).    
#[local] Abbreviation DSA := (dstate OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).

#[local] Abbreviation MDA := (DslMonad.MD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj).


Definition keeps_dinvA {A} (P : DSA -> Prop) (m : MDA A) : Prop :=
  forall (d : DSA) (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA), P d -> tall (fun p : (A * DSA) * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd (fst p))) (m d s).

Record arm_dinvA (zstepD : N -> MDA Z) (zkill_def : zstrm -> deflate_state -> MDA unit)
                (zkill_inf : zstrm -> inflate_state -> MDA unit) (zkill_gz : GzStateS.gzst -> MDA unit) : Prop := mkArmDinvA {
  ad_stepA : forall k, (k < 59)%N -> k <> 27%N ->
    keeps_dinvA (fun d => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.arm_room d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d) (zstepD k);
  ad_kill_defA : forall (d : DSA) i z ds (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_def z ds) ->
    tall (fun p : (unit * DSA) * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd (fst p))) (zkill_def z ds (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr i d) s);
  ad_kill_infA : forall (d : DSA) i z st (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d -> h_p (nthN i (d_h d) h_empty) = Some (ZO_inf z st) ->
    tall (fun p : (unit * DSA) * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd (fst p))) (zkill_inf z st (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr i d) s);
  ad_kill_gzA : forall (d : DSA) i g (s : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.DPREA d -> d_alloc_n d + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31 ->
    h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    tall (fun p : (unit * DSA) * OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (snd (fst p))) (zkill_gz g (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hclr i d) s)
}.

Definition MJA (k : Z) (d0 d : DSA) : Prop := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d0 d.


Lemma OKG_eqhA : forall (d d' : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d -> d_h d' = d_h d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d'.
Proof. intros d d' H E i g Hp. rewrite E in Hp. exact (H i g Hp). Qed.


Lemma dinv_pcA : forall (d : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> d_pc d <= d_fe d.
Proof. intros d Hd. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd)) as (_ & C & _). exact C. Qed.


Lemma MJ_reflA : forall (d : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d -> MJA 0 d d.
Proof. intros d D O. split; [exact D| split; [exact O| apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA; [lia| exact (dinv_pcA d D)]]]. Qed.


Lemma MJ_transA : forall k1 k2 (d0 d1 d2 : DSA), MJA k1 d0 d1 -> MJA k2 d1 d2 -> 0 <= k1 -> 0 <= k2 -> MJA (k1 + k2) d0 d2.
Proof. intros k1 k2 d0 d1 d2 (_ & _ & F1) (D2 & O2 & F2) H1 H2. split; [exact D2| split; [exact O2| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA; eauto]]. Qed.


Lemma MJ_monoA : forall k k' (d0 d : DSA), MJA k d0 d -> k <= k' -> MJA k' d0 d.
Proof. intros k k' d0 d (D & O & F) Hk. split; [exact D| split; [exact O| eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_monoA; eauto]]. Qed.


Lemma dT_propA : forall {A} (Pr : Prop) (P : DSA -> Prop) (m : MDA A) (Q : A -> DSA -> Prop),
  (Pr -> dT P m Q) -> dT (fun d => Pr /\ P d) m Q.
Proof. intros A Pr P m Q H d s [HPr HP]. exact (H HPr d s HP). Qed.


Lemma dT_get_bindA : forall {B} (g : DSA -> MDA B) (d0 : DSA) (Q : B -> DSA -> Prop),
  dT (fun d => d = d0) (g d0) Q -> dT (fun d => d = d0) (bindD getD g) Q.
Proof.
  intros B g d0 Q H. eapply dT_bind with (R := fun a d => a = d0 /\ d = d0); [apply dT_get; intros d ->; split; reflexivity|].
  intros a. apply dT_propA. intros ->. exact H.
Qed.

Lemma dT_modify_bindA : forall {B} (f : DSA -> DSA) (g : unit -> MDA B) (d0 : DSA) (Q : B -> DSA -> Prop),
  dT (fun d => d = f d0) (g tt) Q -> dT (fun d => d = d0) (bindD (modifyD f) g) Q.
Proof.
  intros B f g d0 Q H. eapply dT_bind with (R := fun _ d => d = f d0); [apply dT_modify; intros d ->; reflexivity|].
  intros []. exact H.
Qed.


Definition JAtA {A} (j : Z) (m : MDA A) (V : A -> Prop) : Prop :=
  forall (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> dT (fun d => d = d0) m (fun a d => V a /\ MJA j d0 d).


Lemma stepJA : forall {A B} (m : MDA A) (g : A -> MDA B) j k (d0 d1 : DSA) (V : A -> Prop) (Q : B -> DSA -> Prop),
  MJA k d0 d1 -> 0 <= k -> 0 <= j -> JAtA j m V ->
  (forall a d2, V a -> MJA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q M1 Hk Hj Hm Hg. pose proof M1 as (D1 & O1 & F1).
  eapply dT_bind; [exact (Hm d1 D1 O1)|]. intros a. apply dT_at. intros d [Va M2].
  exact (Hg a d Va (MJ_transA k j d0 d1 d M1 M2 Hk Hj)).
Qed.


Lemma stepJ_atA : forall {A B} (m : MDA A) (g : A -> MDA B) j k (d0 d1 : DSA) (V : A -> Prop) (Q : B -> DSA -> Prop),
  MJA k d0 d1 -> 0 <= k -> 0 <= j -> dT (fun d => d = d1) m (fun a d => V a /\ MJA j d1 d) ->
  (forall a d2, V a -> MJA (k + j) d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof.
  intros A B m g j k d0 d1 V Q M1 Hk Hj Hm Hg.
  eapply dT_bind; [exact Hm|]. intros a. apply dT_at. intros d [Va M2].
  exact (Hg a d Va (MJ_transA k j d0 d1 d M1 M2 Hk Hj)).
Qed.


Lemma JAt_conseqA : forall {A} j j' (m : MDA A) (V V' : A -> Prop), JAtA j m V -> j <= j' -> (forall a, V a -> V' a) -> JAtA j' m V'.
Proof.
  intros A j j' m V V' H Hj HV d0 D0 O0. eapply dT_conseq; [exact (H d0 D0 O0)| intros d Hd; exact Hd|].
  intros a d [Va M]. split; [exact (HV a Va)| eapply MJ_monoA; eauto].
Qed.


Lemma JAt_bindA : forall {A B} (m : MDA A) (g : A -> MDA B) j1 j2 (V : A -> Prop) (W : B -> Prop),
  0 <= j1 -> 0 <= j2 -> JAtA j1 m V -> (forall a, V a -> JAtA j2 (g a) W) -> JAtA (j1 + j2) (bindD m g) W.
Proof.
  intros A B m g j1 j2 V W H1 H2 Hm Hg d0 D0 O0. eapply dT_bind; [exact (Hm d0 D0 O0)|].
  intros a. apply dT_at. intros d [Va M1]. pose proof M1 as (D1 & O1 & F1).
  eapply dT_conseq; [exact (Hg a Va d D1 O1)| intros x Hx; exact Hx|].
  intros b d' [Wb M2]. split; [exact Wb| exact (MJ_transA j1 j2 d0 d d' M1 M2 H1 H2)].
Qed.


Lemma JAt_bind0A : forall {A B} (m : MDA A) (g : A -> MDA B) (V : A -> Prop) (W : B -> Prop),
  JAtA 0 m V -> (forall a, V a -> JAtA 0 (g a) W) -> JAtA 0 (bindD m g) W.
Proof. intros A B m g V W Hm Hg. exact (JAt_bindA m g 0 0 V W ltac:(lia) ltac:(lia) Hm Hg). Qed.


Lemma JAt_retA : forall {A} (a : A) (V : A -> Prop), V a -> JAtA 0 (retD a) V.
Proof. intros A a V Va d0 D0 O0. apply dT_ret. intros d ->. split; [exact Va| exact (MJ_reflA d0 D0 O0)]. Qed.


Lemma u8_JA : JAtA 0 (@dsl_u8 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun b => 0 <= b < 256).
Proof.
  intros d0 Hd Ho. unfold dsl_u8. apply dT_pure. intros d ->. cbv beta. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd) as W. pose proof (dinv_pcA d0 Hd) as Hpc.
  destruct (Z.leb_spec (d_fe d0) (d_pc d0)) as [Hge|Hlt]; cbn [fst snd].
  - split; [lia| exact (MJ_reflA d0 Hd Ho)].
  - split; [apply znth_range; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_prog _ W)|]. split; [| split; [eapply OKG_eqhA; [exact Ho| destruct d0; reflexivity]|]].
    + destruct Hd as [W' L A H00 HBY HID]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    + constructor; cbn; try reflexivity; try lia; exists []; reflexivity.
Qed.


Lemma u16_JA : JAtA 0 (@dsl_u16 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun _ => True).
Proof.
  unfold dsl_u16, DslPrimD.ret. eapply JAt_bind0A; [exact u8_JA|]. intros a _.
  eapply JAt_bind0A; [exact u8_JA|]. intros b _. apply JAt_retA. exact I.
Qed.


Lemma u32_JA : JAtA 0 (@dsl_u32 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun _ => True).
Proof.
  unfold dsl_u32, DslPrimD.ret. eapply JAt_bind0A; [exact u16_JA|]. intros a _.
  eapply JAt_bind0A; [exact u16_JA|]. intros b _. apply JAt_retA. exact I.
Qed.


Lemma choice_JA : forall n, JAtA 0 (@dsl_choice OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj n) (fun c => n <> 0%N -> (c < n)%N).
Proof.
  intros n. unfold dsl_choice, DslPrimD.ret. eapply JAt_bind0A; [exact u8_JA|]. intros b _. apply JAt_retA.
  intros Hn. destruct (N.eqb_spec n 0) as [->|Hne]; [congruence|]. apply N.mod_upper_bound. exact Hne.
Qed.


Lemma flag_JA : JAtA 0 (@dsl_flag OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun _ => True).
Proof.
  intros d0 Hd Ho. unfold dsl_flag, DslPrimD.ret, DslPrimD.modify. apply dT_get_bindA.
  eapply dT_bind with (R := fun _ d => MJA 0 d0 d /\ 1 <= d_nbits d <= 8).
  - destruct (Z.eqb_spec (d_nbits d0) 0) as [E0|NE].
    + eapply dT_bind with (R := fun b d => 0 <= b < 256 /\ MJA 0 d0 d); [exact (u8_JA d0 Hd Ho)|].
      intros b. apply dT_modify. intros d2 [Hb (D2 & O2 & F2)].
      split; [| cbn; lia]. split; [| split; [eapply OKG_eqhA; [exact O2| destruct d2; reflexivity]|]].
      * destruct D2 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      * destruct d2; destruct F2; constructor; cbn in *; assumption.
    + apply dT_ret. intros d ->. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_nbits _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd)). split; [exact (MJ_reflA d0 Hd Ho)| lia].
  - intros []. apply dT_pure. intros d [(D1 & O1 & F1) Hnb]. cbn [fst snd]. split; [exact I|].
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D1) as W1. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_bits _ W1) as HB.
    assert (HS : 0 <= Z.shiftr (d_bits d) 1 < 256) by (rewrite Z.shiftr_div_pow2 by lia; change (2^1) with 2; split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).
    split; [| split; [eapply OKG_eqhA; [exact O1| destruct d; reflexivity]|]].
    + destruct D1 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    + destruct d; destruct F1; constructor; cbn in *; assumption.
Qed.


Lemma bounded_JA : forall cap, JAtA 0 (@dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Lz cap) (fun n => (n <= cap)%N).
Proof.
  intros cap. unfold dsl_bounded, DslPrimD.ret. eapply JAt_bind0A; [exact u16_JA|]. intros a _. apply JAt_retA. cbv beta zeta.
  match goal with |- (Z.to_N a mod (?c + 1) <= cap)%N => pose proof (N.mod_upper_bound (Z.to_N a) (c + 1) ltac:(lia)); destruct (N.ltb_spec (DSL_BUF_MAX Lz) cap); lia end.
Qed.


Lemma take_JA : forall cap, JAtA 0 (@dsl_take OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj Lz cap)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ (length bs <= N.to_nat cap)%nat).
Proof.
  intros cap d0 Hd Ho. unfold dsl_take.
  eapply dT_bind; [exact (bounded_JA cap d0 Hd Ho)|]. intros want.
  apply dT_pure. intros d1 [Hw (D1 & O1 & F1)]. cbv beta zeta.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D1) as W1. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_cur _ W1) as (C1 & C2 & C3).
  set (w := if d_fe d1 - d_pc d1 <? Z.of_N want then d_fe d1 - d_pc d1 else Z.of_N want).
  set (w' := if w <? 0 then 0 else w).
  assert (Hw' : 0 <= w' <= d_fe d1 - d_pc d1 /\ w' <= Z.of_N want) by (subst w' w; destruct (Z.ltb_spec (d_fe d1 - d_pc d1) (Z.of_N want)); [destruct (Z.ltb_spec (d_fe d1 - d_pc d1) 0)| destruct (Z.ltb_spec (Z.of_N want) 0)]; lia).
  clearbody w'. cbn [fst snd]. split.
  - split; [unfold zslice; apply bytes_ok_firstn, bytes_ok_skipn; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_prog _ W1)|]. unfold zslice. rewrite length_firstn. lia.
  - split; [| split; [eapply OKG_eqhA; [exact O1| destruct d1; reflexivity]|]].
    + destruct D1 as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
    + replace 0 with (0 + 0) by lia. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_transA; [exact F1| | lia| lia]. destruct d1; constructor; cbn in *; auto; try lia; exists []; reflexivity.
Qed.


Lemma fill_JA : forall n, JAtA 0 (@dsl_fill OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj n)
  (fun bs => Forall (fun b => 0 <= b < 256) bs /\ length bs = N.to_nat n).
Proof.
  intros n d0 Hd Ho. unfold dsl_fill. apply dT_pure. intros d ->. cbv beta.
  pose proof (fill_bytes_rng (N.to_nat n) (d_rng d0) [] (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_rng _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd))) as HR.
  pose proof (fill_bytes_ok (N.to_nat n) (d_rng d0) (@nil DslBytes.byte) (Forall_nil _)) as HB.
  pose proof (fill_bytes_len (N.to_nat n) (d_rng d0) (@nil DslBytes.byte)) as HBL.
  pose proof (dinv_pcA d0 Hd) as Hpc.
  destruct (fill_bytes (N.to_nat n) (d_rng d0) []) as [bs x]. cbn [fst snd length] in *.
  split; [split; [exact HB| rewrite Nat.add_0_r in HBL; exact HBL]|].
  split; [| split; [eapply OKG_eqhA; [exact Ho| destruct d0; reflexivity]| destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity]].
  destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
Qed.


Lemma tget_JSA : forall (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 ->
  dT (fun d => d = d0) (@tget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj) (fun t d => t = d_t d0 /\ MJA 0 d0 d).
Proof. intros d0 Hd Ho. unfold tget. apply dT_pure. intros d ->. cbn [fst snd]. split; [reflexivity| exact (MJ_reflA d0 Hd Ho)]. Qed.


Lemma tput_JA : forall t, JAtA 0 (@tput OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr zt zobj t) (fun _ => True).
Proof.
  intros t d0 Hd Ho. unfold tput, DslPrimD.modify. apply dT_modify. intros d ->. split; [exact I|].
  pose proof (dinv_pcA d0 Hd) as Hpc.
  split; [| split; [eapply OKG_eqhA; [exact Ho| destruct d0; reflexivity]| destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity]].
  destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
Qed.


Lemma hget_JA : forall kind, JAtA 0 (dsl_hget (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz kind)
  (fun g => forall slot e, g = Some (slot, e) -> 0 <= h_n e < 2^64 /\ forall o, h_p e = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)).
Proof.
  intros kind d0 Hd Ho. unfold dsl_hget.
  eapply dT_bind; [exact (choice_JA _ d0 Hd Ho)|]. intros start.
  apply dT_pure. intros d1 [_ M1]. pose proof M1 as (D1 & O1 & F1). cbv beta.
  assert (HE : forall slot, 0 <= h_n (nthN slot (d_h d1) h_empty) < 2^64
                            /\ forall o, h_p (nthN slot (d_h d1) h_empty) = Some o -> Forall (fun b => 0 <= b < 256) (zobj_bytes o)).
  { intros slot. rewrite nthN_nth. destruct (nth_in_or_default (N.to_nat slot) (d_h d1) h_empty) as [Hin| ->]; [| cbn; split; [lia| intros o E; discriminate E]].
    split; [exact (proj2 (proj1 (Forall_forall _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D1)) _ Hin))|].
    intros o E. pose proof (proj1 (Forall_forall _ _) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_bytes _ D1) _ Hin) as HB. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok in HB. rewrite E in HB.
    destruct o as [bs|bs|z ds|z st|g|fd]; cbn; [apply HB; left; reflexivity| apply HB; right; reflexivity| constructor| constructor| constructor| constructor]. }
  destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|]; cbn [fst snd].
  - split; [| exact M1]. intros slot' e E. inversion E; subst. apply HE.
  - split; [| exact M1]. intros slot' e E. discriminate.
Qed.


Lemma note_upd_JA : forall line (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> d_out_bytes d0 + 239 < 2^63 ->
  MJA 1 d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA Lz true line d0).
Proof.
  intros line d0 Hd Ho Hob. pose proof (zlength_note_clip Lz line) as Hn. pose proof OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Lz_line_239 as H239.
  assert (Hn0 : 0 <= zlength (note_clip Lz line)) by (unfold zlength; lia).
  pose proof (fnv_fold_range (note_clip Lz line) (d_digest d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_digest _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd))) as HF.
  pose proof (dinv_pcA d0 Hd) as Hpc.
  split; [| split].
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA. destruct Hd as [W L A H00 HBY HID]. destruct W.
    destruct (d_terse d0); [| destruct (Z.ltb_spec (Z.of_N (DSL_OUT_MAX Lz)) (d_out_written d0 + zlength (note_clip Lz line)))].
    all: (constructor; [constructor| | | | |]); cbn in *; try assumption; try lia. all: cbv [DSL_OUT_MAX Lz] in *; lia.
  - eapply OKG_eqhA; [exact Ho|]. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA. destruct (d_terse d0); [| destruct (_ <? _)]; destruct d0; reflexivity.
  - unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA. destruct d0; cbn -[note_clip Z.ltb Z.add Z.of_N fnv_fold] in *.
    destruct d_terse; [| destruct (Z.ltb_spec (Z.of_N 262144) (d_out_written + zlength (note_clip Lz line)))];
      constructor; cbn -[note_clip Z.add Z.of_N fnv_fold]; try reflexivity; try lia; try (exists []; reflexivity). eexists [_]; reflexivity.
Qed.


Lemma note_JA : forall line (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> d_out_bytes d0 + 239 < 2^63 ->
  dT (fun d => d = d0) (dsl_note OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.psa_so OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.set_so_psa Lz line) (fun _ d => MJA 1 d0 d).
Proof.
  intros line d0 Hd Ho Hob. pose proof (note_upd_JA line d0 Hd Ho Hob) as M. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.vnote_updA in M. cbv zeta in M.
  unfold dsl_note, dsl_vnote_v, emitD, DslPrimD.ret, DslPrimD.modify. cbv zeta.
  apply dT_get_bindA. apply dT_modify_bindA.
  destruct (d_terse d0) eqn:Et.
  - apply dT_ret. intros d ->. exact M.
  - destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d0 + zlength (note_clip Lz line)) eqn:Ec.
    + apply dT_ret. intros d ->. exact M.
    + apply dT_modify_bindA. apply dT_liftP. intros [] d ->. exact M.
Qed.


Lemma zalloc_JA : forall n, JAtA 0 (dsl_zalloc (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz n) (fun _ => True).
Proof.
  intros n d0 Hd Ho. unfold dsl_zalloc, DslPrimD.ret, DslPrimD.modify. cbv zeta. apply dT_get_bindA.
  destruct (DSL_BUF_MAX Lz <? n)%N eqn:E1; [apply dT_ret; intros d ->; split; [exact I| exact (MJ_reflA d0 Hd Ho)]|].
  destruct (DSL_LIVE_MAX Lz <? Z.to_N (d_live d0) + (DSL_ARENA_HDR Lz + n))%N eqn:E2;
    [apply dT_ret; intros d ->; split; [exact I| exact (MJ_reflA d0 Hd Ho)]|].
  eapply dT_bind with (R := fun _ d => d = d0); [apply dT_liftP; intros a d ->; reflexivity|].
  intros [p|]; [| apply dT_unr]. apply dT_modify_bindA. apply dT_ret. intros d ->. split; [exact I|].
  assert (Hok : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.zalloc_okA Lz n d0 = true) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.zalloc_okA; rewrite E1, E2; reflexivity).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.dinv_zalloc_push d0 n p Hd Hok) as Hd'. pose proof (dinv_pcA d0 Hd) as Hpc. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.zalloc_pushA in Hd'.
  split; [exact Hd'| split; [eapply OKG_eqhA; [exact Ho| destruct d0; reflexivity]|]].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; [exists []; reflexivity| eexists [_]; reflexivity].
Qed.


Lemma dup_JA : forall p extra, JAtA 0 (dsl_dup (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz p extra)
  (fun q => forall bs, q = Some bs -> bs = map byte_of p ++ repeatN extra 0).
Proof.
  intros p extra. unfold dsl_dup, DslPrimD.ret. cbv zeta.
  destruct (_ || _ || _)%bool; [apply JAt_retA; intros bs E; discriminate E|].
  eapply JAt_bind0A; [exact (zalloc_JA _)|]. intros ok _. apply JAt_retA. intros bs E. destruct ok; [injection E as <-; reflexivity| discriminate E].
Qed.


Lemma cstr_JA : forall cap, JAtA 0 (dsl_cstr (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) Lz cap) (fun _ => True).
Proof.
  intros cap. unfold dsl_cstr. eapply JAt_bind0A; [exact (take_JA cap)|]. intros p _.
  eapply JAt_conseqA; [exact (dup_JA p 1)| lia| intros; exact I].
Qed.


Section Replay.

  Variable dmalloc : Z -> Monad.M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA (option OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr).

  Variable dfree : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr -> Monad.M OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA unit.


  Lemma replay_JA : forall (l : list zev) (d0 : DSA),
    dT (fun d => d = d0) (replayD (T:=zt) (H:=zobj) dmalloc dfree l)
       (fun _ d => exists ps, length ps = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA l /\ d = sd_blocks d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA l ps (d_blocks d0))).
  Proof.
    induction l as [|[b req|t|b] l IH]; intros d0; cbn [replayD OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA]; unfold DslPrimD.ret, DslPrimD.modify.
    - apply dT_ret. intros d ->. exists []. split; [reflexivity| destruct d0; reflexivity].
    - eapply dT_bind with (R := fun _ d => d = d0); [apply dT_liftP; intros a d ->; reflexivity|].
      intros [p|]; [| apply dT_unr]. apply dT_modify_bindA.
      eapply dT_conseq; [apply IH| intros d E; exact E|]. intros [] d (ps & Hl & ->). exists (p :: ps).
      split; [cbn; rewrite Hl; reflexivity|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA]. destruct d0; reflexivity.
    - eapply dT_conseq; [apply IH| intros d E; exact E|]. intros [] d (ps & Hl & ->). exists ps. split; [exact Hl|]. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA]. reflexivity.
    - apply dT_get_bindA. cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA]. destruct (blk_lookup b (d_blocks d0)) as [[p q]|] eqn:E.
      + eapply dT_bind with (R := fun _ d => d = d0); [apply dT_liftP; intros a d ->; reflexivity|].
        intros []. apply dT_modify_bindA.
        eapply dT_conseq; [apply IH| intros d E'; exact E'|]. intros [] d (ps & Hl & ->). exists ps. split; [exact Hl|]. destruct d0; reflexivity.
      + eapply dT_conseq; [apply IH| intros d E'; exact E'|]. intros [] d (ps & Hl & ->). exists ps. split; [exact Hl|]. reflexivity.
  Qed.

End Replay.


Lemma blk_remove_subA : forall b (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))) x, In x (blk_remove b bs) -> In x bs.
Proof. intros b bs. induction bs as [|[b' pq] bs IH]; cbn; [tauto|]. destruct (b' =? b)%N; cbn; [tauto|]. intros x [E|H]; [left; exact E| right; exact (IH x H)]. Qed.


Lemma blk_remove_nodupA : forall b (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))), List.NoDup (map fst bs) -> List.NoDup (map fst (blk_remove b bs)).
Proof.
  intros b bs. induction bs as [|[b' pq] bs IH]; cbn; [tauto|]. intros ND. inversion ND as [|? ? Hn ND']; subst.
  destruct (b' =? b)%N; [exact ND'|]. cbn. constructor; [| exact (IH ND')].
  intros Hin. apply Hn. apply in_map_iff in Hin as (x & Ex & Hx). apply in_map_iff. exists x. split; [exact Ex| exact (blk_remove_subA b bs x Hx)].
Qed.


Lemma rapply_idsA : forall (l : list zev) ps (bs : list (N * (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr * Z))) t1,
  Forall (fun x => Z.of_N (fst x) < t1) bs -> List.NoDup (map fst bs) ->
  Forall (fun b => Z.of_N b < t1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list l) -> List.NoDup (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list l) ->
  (forall b, In b (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list l) -> ~ In b (map fst bs)) ->
  Forall (fun x => Z.of_N (fst x) < t1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA l ps bs) /\ List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA l ps bs)).
Proof.
  induction l as [|[b req|t|b] l IH]; intros ps bs t1 F ND FZ NZ Dj; cbn [OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.za_list] in *.
  - split; assumption.
  - destruct ps as [|p ps]; [split; assumption|]. inversion FZ as [|? ? Hb FZ']; subst. inversion NZ as [|? ? Hn NZ']; subst.
    apply IH; [constructor; [exact Hb| exact F]| cbn; constructor; [apply Dj; left; reflexivity| exact ND]| exact FZ'| exact NZ'|].
    intros b' Hb' [E|Hin]; [cbn in E; subst b'; exact (Hn Hb')| exact (Dj b' (or_intror Hb') Hin)].
  - apply IH; assumption.
  - destruct (blk_lookup b bs); [| apply IH; assumption]. apply IH; [| apply blk_remove_nodupA; exact ND| exact FZ| exact NZ|].
    + apply Forall_forall. intros x Hx. exact (proj1 (Forall_forall _ _) F x (blk_remove_subA b bs x Hx)).
    + intros b' Hb' Hin. apply (Dj b' Hb'). apply in_map_iff in Hin as (x & Ex & Hx). apply in_map_iff. exists x. split; [exact Ex| exact (blk_remove_subA b bs x Hx)].
Qed.


Lemma dinv_zapply_idsA : forall (d0 : DSA) (l : list zev) ps t1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.logIdsOK (d_alloc_n d0) t1 l -> d_alloc_n d0 <= t1 < 2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (sd_alloc_n (sd_blocks d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA l ps (d_blocks d0))) t1).
Proof.
  intros d0 l ps t1 Hd [FZ NZ] Ht. pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_ids _ Hd) as [Fi NDi].
  assert (R : Forall (fun x => Z.of_N (fst x) < t1) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA l ps (d_blocks d0)) /\ List.NoDup (map fst (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA l ps (d_blocks d0)))).
  { apply rapply_idsA; [| exact NDi| | exact NZ|].
    - eapply Forall_impl; [| exact Fi]. cbn. intros x Hx. lia.
    - eapply Forall_impl; [| exact FZ]. cbn. intros b Hb. lia.
    - intros b Hb Hin. apply in_map_iff in Hin as (x & Ex & Hx). subst b.
      pose proof (proj1 (Forall_forall _ _) Fi x Hx) as H1. pose proof (proj1 (Forall_forall _ _) FZ _ Hb) as H2. cbv beta in H1, H2. lia. }
  destruct R as [R1 R2].
  destruct Hd as [W L A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  split; assumption.
Qed.


Lemma dinv_liftA : forall (d0 : DSA) (L : list zev) ps t1, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> d_alloc_n d0 <= t1 < 2^31 -> length ps = OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA (rev L) ->
  (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.logIdsOK (d_alloc_n d0) t1 (rev L) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.balancedA L) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv (sd_alloc_n (sd_blocks d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA (rev L) ps (d_blocks d0))) t1).
Proof.
  intros d0 L ps t1 Hd Ht Hl [Hids|HB]; [apply dinv_zapply_idsA; assumption|].
  rewrite (HB ps (d_blocks d0)) by (rewrite Hl, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFacts.nZA_rev; apply Nat.le_refl).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_ids _ Hd) as HID'.
  destruct Hd as [W L' A H00 HBY HID]. destruct W; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.ids_ok_mono; [exact HID'| lia].
Qed.


Definition logDA (n : Z) {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) : Prop :=
  forall t sc cf a g', 0 <= t -> t + n < 2^31 -> m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') ->
    t <= zg_tick g' <= t + n /\ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvKeepD.logIdsOK t (zg_tick g') (rev (zg_log g')) \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.balancedA (zg_log g')).


Lemma zliftD_JA : forall {A} n req garb (m : zhooks zghost -> SM zghost A) (d0 : DSA), 0 <= n -> logDA n req garb m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> d_alloc_n d0 + n < 2^31 ->
  dT (fun d => d = d0) (ZHooksD.zliftD (T:=zt) (H:=zobj) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD req garb m) (fun _ d => MJA n d0 d).
Proof.
  intros A n req garb m d0 Hn LOG Hd Ho Hroom. unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bindA.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_alloc_n _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd)) as Ha. pose proof (dinv_pcA d0 Hd) as Hpc.
  destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a g]|bs k|code|k] eqn:Em; try apply dT_unr.
  destruct (LOG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) a g ltac:(lia) Hroom Em) as [Ht Hids].
  eapply dT_bind; [apply replay_JA|]. intros []. apply dT_at. intros d (ps & Hl & ->). apply dT_modify_bindA. apply dT_ret. intros d ->.
  split; [apply dinv_liftA; [exact Hd| lia| exact Hl| exact Hids]|].
  split; [eapply OKG_eqhA; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.


Lemma zliftZC_JA : forall {A} n req garb (m : zhooks zghost -> SM zghost A) (d0 : DSA), 0 <= n -> logDA n req garb m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> d_alloc_n d0 + n < 2^31 ->
  dT (fun d => d = d0) (@ZHooksS.zliftZC OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.amallocD RESV ) OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.afreeD A req garb m) (fun _ d => MJA n d0 d).
Proof.
  intros A n req garb m d0 Hn LOG Hd Ho Hroom. unfold ZHooksS.zliftZC, DslPrimD.ret, DslPrimD.modify. apply dT_get_bindA.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_alloc_n _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ Hd)) as Ha. pose proof (dinv_pcA d0 Hd) as Hpc.
  destruct (m (hooksD req garb) (mkG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) [])) as [[a g]|bs k|code|k] eqn:Em; try apply dT_unr.
  destruct (LOG (d_alloc_n d0) (d_sched32 d0) (d_cfg d0) a g ltac:(lia) Hroom Em) as [Ht Hids].
  eapply dT_bind; [apply replay_JA|]. intros []. apply dT_at. intros d (ps & Hl & ->). apply dT_modify_bindA.
  assert (M : forall t, MJA n d0 (sd_t (sd_alloc_n (sd_blocks d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA (rev (zg_log g)) ps (d_blocks d0))) (zg_tick g)) t)).
  { intros t. pose proof (dinv_liftA d0 (zg_log g) ps (zg_tick g) Hd ltac:(lia) Hl Hids) as D'.
    split; [destruct D' as [W L A' H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn in *; assumption|].
    split; [eapply OKG_eqhA; [exact Ho| destruct d0; reflexivity]|].
    destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity. }
  destruct (ZHooksS.has_deny (zg_log g)).
  - apply dT_modify_bindA. apply dT_ret. intros d ->. exact (M _).
  - eapply dT_bind with (R := fun _ d => d = sd_alloc_n (sd_blocks d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZLiftFactsA.rapplyA (rev (zg_log g)) ps (d_blocks d0))) (zg_tick g));
      [apply dT_ret; intros d E; exact E|].
    intros []. apply dT_ret. intros d ->. pose proof (M (d_t d0)) as M'. destruct d0; exact M'.
Qed.


#[local] Abbreviation KILLPA := (@z_killS OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV ) ( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV )).


Lemma kill_def_JA : forall z ds (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> dT (fun d => d = d0) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA RESV ) z ds) (fun _ d => MJA 0 d0 d).
Proof.
  intros z ds d0 Hd Ho. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKDA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_def, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => MJA 0 d0 d); [| intros a; apply dT_ret; intros d M; exact M].
  unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bindA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFactsA.deflateEnd_runSA z ds d0) as [r Er]. cbv beta in Er |- *. rewrite Er. cbn [zg_log zg_tick].
  eapply dT_bind; [apply replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bindA. apply dT_ret. intros d ->.
  pose proof (dinv_pcA d0 Hd) as Hpc.
  split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFactsA.dinv_zapplyA _ ps d0); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.frees_onlyZ_rev; rewrite app_nil_r; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.frees_only_Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.dend_log_frees| exact Hd]|].
  split; [eapply OKG_eqhA; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.


Lemma kill_inf_JA : forall z st (d0 : DSA), OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> dT (fun d => d = d0) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA RESV ) z st) (fun _ d => MJA 0 d0 d).
Proof.
  intros z st d0 Hd Ho. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKIA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsD.zkillD_inf, DslPrimD.ret.
  eapply dT_bind with (R := fun _ d => MJA 0 d0 d); [| intros a; apply dT_ret; intros d M; exact M].
  unfold ZHooksD.zliftD, DslPrimD.ret, DslPrimD.modify. apply dT_get_bindA.
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFactsA.inflateEnd_runSA z st d0) as [r Er]. cbv beta in Er |- *. rewrite Er. cbn [zg_log zg_tick].
  eapply dT_bind; [apply replay_JA|]. intros []. apply dT_at. intros d (ps & _ & ->). apply dT_modify_bindA. apply dT_ret. intros d ->.
  pose proof (dinv_pcA d0 Hd) as Hpc.
  split; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFactsA.dinv_zapplyA _ ps d0); [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.frees_onlyZ_rev; rewrite app_nil_r; apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.frees_only_Z, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZKillFacts.iend_log_frees| exact Hd]|].
  split; [eapply OKG_eqhA; [exact Ho| destruct d0; reflexivity]|].
  destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.


Definition KGZ_JA : Prop :=
  forall (d1 : DSA) g, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> GzCloseRunS.gzclose_ok g -> d_alloc_n d1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31 ->
    dT (fun d => d = d1) (( OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsModelSA.ZKGA RESV ) g) (fun _ d => MJA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S d1 d).


Lemma kill_JA : forall kind p n (d1 : DSA), KGZ_JA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1 -> d_alloc_n d1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31 ->
  (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
  dT (fun d => d = d1) (KILLPA kind p n) (fun _ d => MJA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S d1 d).
Proof.
  intros kind p n d1 KG Hd Ho Hr Hg. unfold z_killS, DslPrimD.ret.
  assert (G0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
  destruct p as [[bs|bs|z ds|z st|g|fd]|];
    try (apply dT_ret; intros d ->; exact (MJ_monoA 0 _ d1 d1 (MJ_reflA d1 Hd Ho) G0)).
  - eapply dT_conseq; [exact (kill_def_JA z ds d1 Hd Ho)| intros d E; exact E|]. intros a d M. exact (MJ_monoA 0 _ d1 d M G0).
  - eapply dT_conseq; [exact (kill_inf_JA z st d1 Hd Ho)| intros d E; exact E|]. intros a d M. exact (MJ_monoA 0 _ d1 d M G0).
  - exact (KG d1 g Hd Ho (Hg g eq_refl) Hr).
Qed.


Lemma OKG_setA : forall (d : DSA) i e, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d -> (forall g, h_p e = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA (sd_h d (set_nthN i (d_h d) e)).
Proof.
  intros d i e H He j g Hj. destruct d. cbn in Hj |- *.
  destruct (nthN_set_nthN_cases d_h i j e h_empty) as [E|E]; rewrite E in Hj; [exact (He g Hj)| exact (H j g Hj)].
Qed.


Lemma mf_set_hA : forall (d0 d : DSA) k hs, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d0 d -> 0 <= k -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA k d0 (sd_h d hs).
Proof. intros d0 d k hs F Hk. destruct d; destruct F; constructor; cbn in *; assumption. Qed.


Lemma hclear_JA : forall slot (d0 : DSA), KGZ_JA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> d_alloc_n d0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31 ->
  dT (fun d => d = d0) (dsl_hclear (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) KILLPA slot) (fun _ d => MJA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S d0 d).
Proof.
  intros slot d0 KG Hd Ho Hr. unfold dsl_hclear, handle_at, DslPrimD.ret, DslPrimD.modify.
  assert (G0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
  eapply dT_bind with (R := fun e d => e = nthN slot (d_h d0) h_empty /\ d = d0); [apply dT_pure; intros d ->; split; reflexivity|].
  intros e. apply dT_propA. intros ->.
  destruct (h_kind (nthN slot (d_h d0) h_empty) =? 0).
  - apply dT_ret. intros d ->. exact (MJ_monoA 0 _ d0 d0 (MJ_reflA d0 Hd Ho) G0).
  - apply dT_modify_bindA.
    set (d1 := sd_h d0 (set_nthN slot (d_h d0) h_empty)).
    assert (D1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.dinv_clear_slot d0 slot Hd).
    assert (O1 : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d1) by (apply OKG_setA; [exact Ho| cbn; intros g E; discriminate E]).
    assert (M1 : MJA 0 d0 d1) by (split; [exact D1| split; [exact O1| apply mf_set_hA; [apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mf_reflA; [lia| exact (dinv_pcA d0 Hd)]| lia]]]).
    assert (R1 : d_alloc_n d1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31) by (subst d1; destruct d0; cbn in *; lia).
    eapply dT_conseq; [apply (kill_JA _ _ _ d1 KG D1 O1 R1)| intros d E; exact E|].
    + intros g Eg. exact (Ho slot g Eg).
    + intros a d M. exact (MJ_transA 0 _ d0 d1 d M1 M ltac:(lia) G0).
Qed.


Lemma hput_JA : forall kind p n (d0 : DSA), KGZ_JA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> d_alloc_n d0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31 ->
  1 <= kind <= 64 -> 0 <= n < 2^64 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.hbytes_ok {| h_kind := kind; h_p := p; h_n := n |} ->
  (forall g, p = Some (ZO_gz g) -> GzCloseRunS.gzclose_ok g) ->
  dT (fun d => d = d0) (dsl_hput (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz KILLPA kind p n) (fun _ d => MJA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S d0 d).
Proof.
  intros kind p n d0 KG Hd Ho Hr Hk Hn Hb Hg. unfold dsl_hput, DslPrimD.ret, DslPrimD.modify.
  assert (G0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
  replace OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S with (0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) by lia.
  eapply dT_bind; [exact (choice_JA _ d0 Hd Ho)|]. intros slot. apply dT_at. intros d1 [_ M1]. pose proof M1 as (D1 & O1 & F1).
  assert (R1 : d_alloc_n d1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31) by (destruct F1; lia).
  eapply dT_bind; [exact (hclear_JA slot d1 KG D1 O1 R1)|]. intros []. apply dT_at. intros d2 M2. pose proof M2 as (D2 & O2 & F2).
  apply dT_modify_bindA. apply dT_ret. intros d ->.
  pose proof (MJ_transA 0 _ d0 d1 d2 M1 M2 ltac:(lia) G0) as M3. destruct M3 as (_ & _ & F3).
  split; [| split; [apply OKG_setA; [exact O2| cbn; exact Hg]| apply mf_set_hA; [exact F3| lia]]].
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.dinv_set_h; [exact D2| rewrite length_set_nthN; exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h_len _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D2))| | |].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.VmRepA.vw_h _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_wf _ D2))| cbn; lia].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_h0 _ D2)| cbn; intros; lia].
  - rewrite set_nthN_set_nth. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.SpinePureSA.Forall_set_nth; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.di_bytes _ D2)| exact Hb].
Qed.


Lemma hdrop_JA : forall kind (d0 : DSA), KGZ_JA -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d0 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.DinvLiftA.OKGA d0 -> d_alloc_n d0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31 ->
  dT (fun d => d = d0) (dsl_hdrop (St:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.PStateA) (ptr:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr) (T:=zt) (H:=zobj) Lz KILLPA kind) (fun _ d => MJA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S d0 d).
Proof.
  intros kind d0 KG Hd Ho Hr. unfold dsl_hdrop, DslPrimD.ret.
  assert (G0 : 0 <= OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S; lia).
  replace OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S with (0 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S) by lia.
  eapply dT_bind; [exact (choice_JA _ d0 Hd Ho)|]. intros start. apply dT_at. intros d1 [_ M1]. pose proof M1 as (D1 & O1 & F1).
  assert (R1 : d_alloc_n d1 + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.GZCLOSE_TICKS_S < 2^31) by (destruct F1; lia).
  apply dT_get_bindA. cbv beta. destruct (hscan Lz (N.to_nat (DSL_HANDLES Lz)) 0 start kind (d_h d1)) as [slot|].
  - eapply dT_bind; [exact (hclear_JA slot d1 KG D1 O1 R1)|]. intros []. apply dT_ret. intros d M2.
    exact (MJ_transA 0 _ d0 d1 d M1 M2 ltac:(lia) G0).
  - apply dT_ret. intros d ->. exact (MJ_transA 0 _ d0 d1 d1 M1 (MJ_monoA 0 _ d1 d1 (MJ_reflA d1 D1 O1) G0) ltac:(lia) G0).
Qed.

End DinvKeepDA_R.
