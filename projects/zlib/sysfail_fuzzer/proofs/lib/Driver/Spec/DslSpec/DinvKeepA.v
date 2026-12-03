(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzCloseRunS GzCloseRunNoWf.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio PState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts ByteFacts VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsD ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import BudKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import DinvLift DinvKeepD DinvKeepW.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require DinvKeepGz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Export DslZlibDS.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

Lemma tget_JA : JAt 0 (@tget PState bptr zt zobj) (fun _ => True).
Proof.
  intros d0 D O. eapply dT_conseq; [exact (tget_J d0 D O)| intros d E; exact E|]. intros t d [_ M]. split; [exact I| exact M].
Qed.

 
Lemma stage_J : forall cap kind, JAt 0 (@stageD PState bptr cap kind) (fun bs => Forall (fun b => 0 <= b < 256) bs).
Proof.
  intros cap kind. unfold stageD, DslPrimD.ret. eapply JAt_bind0; [exact (choice_J 3)|]. intros pick _.
  eapply JAt_bind0 with (V := fun r => forall bs, r = Some bs -> Forall (fun b => 0 <= b < 256) bs).
  - destruct (_ && _)%bool.
    + eapply JAt_bind0; [exact (hget_J kind)|]. intros g Hg. destruct g as [[s e]|]; [| apply JAt_ret; discriminate].
      destruct (h_p e) as [o|] eqn:Ep; [| apply JAt_ret; discriminate]. cbv zeta. apply JAt_ret.
      intros bs E. injection E as <-. unfold zfirstn. apply bytes_ok_firstn. exact (proj2 (Hg s e eq_refl) o Ep).
    + apply JAt_ret. discriminate.
  - intros r Hr. destruct r as [bs|]; [apply JAt_ret; exact (Hr bs eq_refl)|].
    destruct (pick =? 1)%N; [eapply JAt_conseq; [exact (take_J cap)| lia| intros a [Ha _]; exact Ha]|].
    eapply JAt_bind0; [exact (bounded_J cap)|]. intros n _. destruct (n =? 0)%N; [apply JAt_ret; constructor|].
    eapply JAt_conseq; [exact (fill_J n)| lia| intros a [Ha _]; exact Ha].
Qed.

 
Lemma logD_of_log_lemma : forall {A} n req garb (m : zhooks zghost -> SM zghost A), 0 <= n -> log_lemma n req garb m -> logD n req garb m.
Proof.
  intros A n req garb m Hn LOG t sc cf a g' Ht Hr E.
  destruct (LOG (mkG t sc cf []) eq_refl) as (a0 & g0 & E0 & LT). rewrite E in E0. injection E0 as -> ->.
  destruct (lt_tick _ _ _ LT) as (k & Ek & Hk). cbn [zg_tick] in Ek. rewrite ticks_eq in Ek by lia.
  split; [lia| right; exact (lt_bal _ _ _ LT)].
Qed.

 
Lemma stepWW : forall {A B} (m : MDP A) (g : A -> MDP B) k' (d0 d1 : DS) (Q : B -> DS -> Prop),
  dT (fun d => d = d1) m (fun _ d => W k' d0 d) -> (forall a d2, W k' d0 d2 -> dT (fun d => d = d2) (g a) Q) ->
  dT (fun d => d = d1) (bindD m g) Q.
Proof. intros A B m g k' d0 d1 Q Hm Hg. eapply dT_bind; [exact Hm|]. intros a. apply dT_at. intros d W2. exact (Hg a d W2). Qed.

 
Lemma keepW : forall kind p k (d0 d1 : DS), KGZ_J -> W k d0 d1 -> k + GZCLOSE_TICKS_S <= ARM_TICKS_MAX ->
  1 <= kind <= 64 -> (kind = K_RAW \/ kind = K_ZBUF) ->
  dT (fun d => d = d1) (@keepD PState bptr raw_malloc raw_free kind p) (fun _ d => W (k + GZCLOSE_TICKS_S) d0 d).
Proof.
  intros kind p k d0 d1 KG W1 Hk Hkind Hk2. unfold keepD, DslPrimD.ret.
  assert (HG0 : 0 <= GZCLOSE_TICKS_S) by (unfold GZCLOSE_TICKS_S; lia).
  destruct p as [|x p']; [apply dT_ret; intros d ->; eapply W_mono; [exact W1| lia]|]. cbv zeta.
  eapply (stepW _ _ 0 k d0 d1 _ _ W1 ltac:(lia) (dup_J _ _)). intros q d2 Hq W2.
  destruct q as [bs|]; [| apply dT_ret; intros d ->; eapply W_mono; [exact W2| lia]].
  assert (Hbs : Forall (fun b => 0 <= b < 256) bs).
  { rewrite (Hq bs eq_refl), repeatN_repeat. apply Forall_app. split; [apply map_byte_of_bytes| constructor]. }
  eapply (hputW _ _ _ _ (k + 0) d0 d2 _ KG W2 ltac:(lia) Hkind).
  - assert (HL : (length bs <= N.to_nat KEEP_MAX)%nat).
    { rewrite (Hq bs eq_refl), repeatN_repeat. cbn [N.to_nat repeat]. rewrite app_nil_r, length_map. apply length_ltakeN_le. }
    apply Nat2Z.inj_le in HL. rewrite N_nat_Z in HL. rewrite lengthN_length, nat_N_Z.
    assert (HK : Z.of_N KEEP_MAX < 2^64) by (vm_compute; reflexivity). lia.
  - intros bs' [E|E]; cbn [h_p] in E; unfold obj_of_kind in E; destruct (_ =? K_ZBUF); inversion E; subst; exact Hbs.
  - intros g E. unfold obj_of_kind in E. destruct (_ =? K_ZBUF); discriminate E.
  - intros slot d3 W3. apply dT_ret. intros d ->. eapply W_mono; [exact W3| lia].
Qed.

 
 
 
Lemma op26_W : forall (d0 : DS), dinv d0 -> OKG d0 -> arm_room d0 ->
  dT (fun d => d = d0) opD_checksumP (fun _ d => dinv d).
Proof.
  intros d0 D O R. unfold opD_checksumP, opD_checksum, znote, DslPrimD.ret.
  pose proof (W_start d0 D O R) as W0.
  eapply (stepW _ _ 0 0 d0 d0 _ _ W0 ltac:(lia) tget_JA). intros t d1 _ W1.
  destruct (negb (zt_in_ok t)); [exact (retW _ _ d0 d1 W1)|].
  eapply (stepW _ _ 0 _ d0 d1 _ _ W1 ltac:(lia) (stage_J _ _)). intros inb d2 _ W2.
  eapply (stepW _ _ 0 _ d0 d2 _ _ W2 ltac:(lia) (bounded_J _)). intros ct d3 _ W3. cbv zeta.
  apply (noteW _ _ _ d0 d3 _ W3 ltac:(unfold ARM_TICKS_MAX; lia)). intros d4 W4.
  apply (noteW _ _ _ d0 d4 _ W4 ltac:(unfold ARM_TICKS_MAX; lia)). intros d5 W5.
  apply (noteW _ _ _ d0 d5 _ W5 ltac:(unfold ARM_TICKS_MAX; lia)). intros d6 W6.
  exact (retW _ _ d0 d6 W6).
Qed.

 
 
 
Lemma op0_W : forall (d0 : DS), dinv d0 -> OKG d0 -> arm_room d0 ->
  dT (fun d => d = d0) (z_stepD_allP 0) (fun _ d => dinv d).
Proof.
  intros d0 D O R. unfold z_stepD_allP, z_stepD_all, op_info_r2, znote, zreport, dsl_report, DslPrimD.ret.
  pose proof (W_start d0 D O R) as W0.
  eapply (stepW _ _ 0 0 d0 d0 _ _ W0 ltac:(lia) u32_J). intros sl d1 _ W1. cbv zeta.
  apply (noteW _ _ _ d0 d1 _ W1 ltac:(unfold ARM_TICKS_MAX; lia)). intros d2 W2.
  apply (noteW _ _ _ d0 d2 _ W2 ltac:(unfold ARM_TICKS_MAX; lia)). intros d3 W3.
  exact (retW _ _ d0 d3 W3).
Qed.

 
 
 
Lemma op25_W : forall (d0 : DS), KGZ_J -> dinv d0 -> OKG d0 -> arm_room d0 ->
  dT (fun d => d = d0) (z_stepD_allP 25) (fun _ d => dinv d).
Proof.
  intros d0 KG D O R. unfold z_stepD_allP, z_stepD_all, op_end, znote, DslPrimD.ret.
  pose proof (W_start d0 D O R) as W0.
  eapply (stepW _ _ 0 0 d0 d0 _ _ W0 ltac:(lia) flag_J). intros which d1 _ W1.
  pose proof W1 as ((D1 & O1 & F1) & (_ & Han & _) & _).
  eapply (stepW_at _ _ GZCLOSE_TICKS_S _ d0 d1 (fun _ => True) _ W1 ltac:(unfold GZCLOSE_TICKS_S; lia)).
  { eapply dT_conseq; [apply hdrop_J; [exact KG| exact D1| exact O1|]| intros d E; exact E| intros a d M; split; [exact I| exact M]].
    destruct F1. unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *. lia. }
  intros dropped d2 _ W2.
  apply (noteW _ _ _ d0 d2 _ W2 ltac:(unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX; lia)). intros d3 W3.
  exact (retW _ _ d0 d3 W3).
Qed.

 
 
 
Lemma ad_step_0 : keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 0).
Proof. intros d s (D & R & Hp). exact (op0_W d D (DPRE_okg d Hp) R d s eq_refl). Qed.

Lemma ad_step_25 : GzCloseRunNoWf.gzclose_run_nowf_stmt ->
  keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 25).
Proof. intros RUN d s (D & R & Hp). exact (op25_W d (DinvKeepGz.KGZ_J_of_run RUN) D (DPRE_okg d Hp) R d s eq_refl). Qed.

Lemma ad_step_26 : keeps_dinv (fun d => dinv d /\ arm_room d /\ DPRE d) (z_stepD_allP 26).
Proof. intros d s (D & R & Hp). exact (op26_W d D (DPRE_okg d Hp) R d s eq_refl). Qed.
