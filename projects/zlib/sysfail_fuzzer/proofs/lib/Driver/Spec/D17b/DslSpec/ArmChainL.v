(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate Uncompr InflateHead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZInfKeep. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import ArmChainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsD. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Export ZArmsGen.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

 
 
 
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).
#[local] Abbreviation ST X k d0 := (stQ X (MPL k d0)).

 
Definition armQ {A} (X : list (bptr * Z)) (k : Z) (d0 : DS) (m : MDP A) (Q : A -> DS -> assn PState) : Prop :=
  forall d, MPL k d0 d -> dspecL (atQ X d) m Q.
 
Definition QKL (X : list (bptr * Z)) (K : Z) (d0 : DS) : Z -> DS -> assn PState := stQv X (fun rc d' => MPL K d0 d' /\ 0 <= rc <= 2).
 
Definition QVL {A} (X : list (bptr * Z)) (k : Z) (d0 : DS) (V : A -> Prop) : A -> DS -> assn PState := stQv X (fun a d' => V a /\ MPL k d0 d').

Lemma MPL_join : forall k j (d0 d1 d2 : DS), MPL k d0 d1 -> MPL j d1 d2 -> 0 <= k -> 0 <= j -> MPL (k + j) d0 d2.
Proof.
  intros k j d0 d1 d2 (D1 & L1 & F1) (D2 & L2 & F2) Hk Hj. split; [exact D2|]. split; [exact L2|]. eapply mfL_trans; [exact F1| exact F2| exact Hk| exact Hj].
Qed.
Lemma MPL_join0 : forall k (d0 d1 d2 : DS), MPL k d0 d1 -> MPL 0 d1 d2 -> MPL k d0 d2.
Proof. intros k d0 d1 d2 M1 M2. replace k with (k + 0) by lia. eapply MPL_join; [exact M1| exact M2| destruct M1 as (_ & _ & F); destruct F; lia| lia]. Qed.
Lemma MPL_mono : forall k k' (d0 d : DS), MPL k d0 d -> k <= k' -> MPL k' d0 d.
Proof. intros k k' d0 d (D & L & F) Hk. split; [exact D|]. split; [exact L|]. eapply mfL_mono; [exact F| exact Hk]. Qed.
Lemma MPL_k0 : forall k (d0 d : DS), MPL k d0 d -> 0 <= k.
Proof. intros k d0 d (_ & _ & F). destruct F; lia. Qed.
Lemma MPL_start : forall d0 : DS, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 -> MPL 0 d0 d0.
Proof. intros d0 D L P. split; [exact D|]. split; [exact L| apply mfL_refl; lia]. Qed.

 
Lemma armQ_step : forall {A B} (m : MDP A) (g : A -> MDP B) X k (d0 : DS) Q,
  (forall d, dinv d -> libinvZ d -> d_pc d <= d_fe d -> dspecL (atQ X d) m (ST X 0 d)) ->
  (forall a, armQ X k d0 (g a) Q) ->
  armQ X k d0 (bindD m g) Q.
Proof. intros A B m g X k d0 Q Hm Hg d M. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.step_mf libinvZ _ _ X k d0 d _ M Hm). intros a d2 M2. exact (Hg a d2 M2). Qed.

 
Lemma armQ_stepv : forall {A B} (m : MDP A) (g : A -> MDP B) X k (d0 : DS) (V : A -> Prop) Q,
  (forall d, dinv d -> libinvZ d -> d_pc d <= d_fe d -> dspecL (atQ X d) m (QVL X 0 d V)) ->
  (forall a, V a -> armQ X k d0 (g a) Q) ->
  armQ X k d0 (bindD m g) Q.
Proof. intros A B m g X k d0 V Q Hm Hg d M. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.stepv_mf libinvZ _ _ X k d0 d V _ M Hm). intros a d2 Va M2. exact (Hg a Va d2 M2). Qed.

 
Lemma armQ_block : forall {A B} (m : MDP A) (g : A -> MDP B) X k j (d0 : DS) (V : A -> Prop) Q,
  0 <= j -> (forall d1, MPL k d0 d1 -> armQ X 0 d1 m (QVL X j d1 V)) ->
  (forall a, V a -> armQ X (k + j) d0 (g a) Q) ->
  armQ X k d0 (bindD m g) Q.
Proof.
  intros A B m g X k j d0 V Q Hj Hm Hg d M. eapply bind_stQv; [apply (Hm d M d); apply MPL_start; [| | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.MPL_pc; exact M]; destruct M as (D & L & _); assumption|].
  intros a d2 [Va M2]. apply (Hg a Va d2). eapply MPL_join; [exact M| exact M2| eapply MPL_k0; exact M| exact Hj].
Qed.

 
Lemma armQ_note (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : forall {B} (g : unit -> MDP B) X k (d0 : DS) line Q,
  0 <= k -> d_out_bytes d0 + 239 * (k + 1) < 2^63 ->
  armQ X (k + 1) d0 (g tt) Q ->
  armQ X k d0 (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line) g) Q.
Proof. intros B g X k d0 line Q Hk Hob Hg d M. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.note_step_mf _ _ _ _ _ (AMZ GZ) _ X k d0 d line _ M Hk Hob). intros d2 M2. exact (Hg d2 M2). Qed.
Lemma armQ_znote (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : forall {B} (g : unit -> MDP B) X k (d0 : DS) line Q,
  0 <= k -> d_out_bytes d0 + 239 * (k + 1) < 2^63 ->
  armQ X (k + 1) d0 (g tt) Q ->
  armQ X k d0 (bindD (znote (ptr:=bptr) ps_so set_so_ps line) g) Q.
Proof. intros. unfold znote. apply (armQ_note GZ); assumption. Qed.
Lemma armQ_zreport (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : forall {B} (g : unit -> MDP B) X k (d0 : DS) what rc p Q,
  0 <= k -> d_out_bytes d0 + 239 * (k + 1) < 2^63 ->
  armQ X (k + 1) d0 (g tt) Q ->
  armQ X k d0 (bindD (zreport (ptr:=bptr) ps_so set_so_ps what rc p) g) Q.
Proof. intros. unfold zreport, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_report. apply (armQ_note GZ); assumption. Qed.
 

 
Lemma armQ_zlift (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 : DS) (req garb : Z -> Z -> Z) Q,
  0 <= k -> 0 <= n <= 7 -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  log_lemma n req garb m ->
  (forall a, armQ X (k + n) d0 (g a) Q) ->
  armQ X k d0 (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof. intros A B m g X k n d0 req garb Q Hk Hn Hkn Hr LOG Hg d M. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLiftKit.zliftD_mfL _ _ _ _ _ (AMZ GZ) m g X k n d0 d req garb Q M Hk Hn Hkn Hr LOG). intros a d2 M2. exact (Hg a d2 M2). Qed.
Lemma armQ_zliftv (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : forall {A B} (m : zhooks zghost -> SM zghost A) (g : A -> MDP B) X k n (d0 : DS) (req garb : Z -> Z -> Z) (R : A -> Prop) Q,
  0 <= k -> 0 <= n <= 7 -> k + n <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  log_lemmaR n req garb m R ->
  (forall a, R a -> armQ X (k + n) d0 (g a) Q) ->
  armQ X k d0 (bindD (ZHooksD.zliftD raw_malloc raw_free req garb m) g) Q.
Proof. intros A B m g X k n d0 req garb R Q Hk Hn Hkn Hr LOG Hg d M. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec.ZLiftKit.zliftD_mfLv _ _ _ _ _ (AMZ GZ) m g X k n d0 d req garb R Q M Hk Hn Hkn Hr LOG). intros a d2 Ra M2. exact (Hg a Ra d2 M2). Qed.

 
Lemma armQ_ret : forall X k K (d0 : DS) rc, k <= K -> 0 <= rc <= 2 -> armQ X k d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret rc) (QKL X K d0).
Proof. intros X k K d0 rc Hk Hrc d M. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.ret_rc_mf _ X k K d0 d rc M Hk Hrc). Qed.
Lemma rc_okZ_rangeL' : forall rc, 0 <= rc_okZ rc <= 2.
Proof. intros rc. unfold rc_okZ, DSL_OK, DSL_LIBERR. destruct (rc =? Z_OK); lia. Qed.
Lemma armQ_ret_okZ : forall X k K (d0 : DS) rc, k <= K -> armQ X k d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret (rc_okZ rc)) (QKL X K d0).
Proof. intros X k K d0 rc Hk. apply armQ_ret; [exact Hk| apply rc_okZ_rangeL']. Qed.
 
Lemma armQ_retv : forall {A} X k j (d0 : DS) (V : A -> Prop) (a : A), k <= j -> V a -> armQ X k d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret a) (QVL X j d0 V).
Proof. intros A X k j d0 V a Hk Va d M. eapply resQ_stQv; [apply ret_Q|]. split; [exact Va| eapply MPL_mono; [exact M| exact Hk]]. Qed.

 
Lemma armQ_last : forall {A} (m : MDP A) X k j (d0 : DS),
  (forall d, dinv d -> libinvZ d -> d_pc d <= d_fe d -> dspecL (atQ X d) m (ST X 0 d)) -> k <= j ->
  armQ X k d0 m (QVL X j d0 (fun _ => True)).
Proof.
  intros A m X k j d0 Hm Hk d M. eapply dspecL_post; [apply Hm; [| | eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.MPL_pc; exact M]; destruct M as (D & L & _); assumption|].
  intros a d' s mo [M' HG]. split; [| exact HG]. split; [exact I|]. eapply MPL_mono; [eapply MPL_join0; [exact M| exact M']| exact Hk].
Qed.
 
Lemma armQ_note_last (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : forall X k j (d0 : DS) line,
  0 <= k -> d_out_bytes d0 + 239 * (k + 1) < 2^63 -> k + 1 <= j ->
  armQ X k d0 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line) (QVL X j d0 (fun _ => True)).
Proof.
  intros X k j d0 line Hk Hob Hj d M. destruct M as (D & L & F).
  eapply dspecL_post; [apply (ArmKitL.dsl_note_mf _ _ _ _ _ (AMZ GZ)); [exact D| exact L| destruct F; lia| destruct F; lia]|].
  intros a d' s mo [M' HG]. split; [| exact HG]. split; [exact I|].
  eapply MPL_mono; [eapply (MPL_join k 1); [split; [exact D| split; [exact L| exact F]]| exact M'| exact Hk| lia]| exact Hj].
Qed.
 
Lemma dspecL_extm : forall {A} (m m' : MDP A) P Q, (forall d s, m d s = m' d s) -> dspecL P m Q -> dspecL P m' Q.
Proof. intros A m m' P Q E H d s mo HP. rewrite <- E. exact (H d s mo HP). Qed.
 
Lemma twl_ebind_assoc : forall {A B C} (W : Z) (t : itree node (exc A)) (f : A -> itree node (exc B)) (g : B -> itree node (exc C)) mo P,
  twl W (ebind t (fun a => ebind (f a) g)) mo P -> twl W (ebind (ebind t f) g) mo P.
Proof.
  intros A B C W t f g. induction t as [r|n k IH]; intros mo P H.
  - destruct r as [|a]; [rewrite !ebind_ret_unr in *; exact H| rewrite !ebind_ret_ok in *; exact H].
  - rewrite !ebind_vis in *. cbn [twl] in *. destruct H as [HN Hk]. split; [exact HN|].
    intros rsp mo' evs Hst. destruct (Hk rsp mo' evs Hst) as [HB Hk']. split; [exact HB|]. apply IH. exact Hk'.
Qed.
Lemma dspecL_assoc : forall {A B C} (m : MDP A) (f : A -> MDP B) (g : B -> MDP C) P Q,
  dspecL P (bindD m (fun a => bindD (f a) g)) Q -> dspecL P (bindD (bindD m f) g) Q.
Proof.
  intros A B C m f g P Q H d s mo HP. pose proof (H d s mo HP) as H1. unfold etwl, bindD, mbind in *.
  apply twl_ebind_assoc. exact H1.
Qed.
Lemma armQ_assoc : forall {A B C} (m : MDP A) (f : A -> MDP B) (g : B -> MDP C) X k d0 Q,
  armQ X k d0 (bindD m (fun a => bindD (f a) g)) Q -> armQ X k d0 (bindD (bindD m f) g) Q.
Proof. intros A B C m f g X k d0 Q H d M. apply dspecL_assoc. exact (H d M). Qed.

 
Lemma armQ_if : forall {A} (b : bool) X k (d0 : DS) (m1 m2 : MDP A) Q,
  (b = true -> armQ X k d0 m1 Q) -> (b = false -> armQ X k d0 m2 Q) -> armQ X k d0 (if b then m1 else m2) Q.
Proof. intros A b X k d0 m1 m2 Q H1 H2. destruct b; [apply H1| apply H2]; reflexivity. Qed.
Lemma armQ_mono : forall {A} X k k' (d0 : DS) (m : MDP A) Q, armQ X k' d0 m Q -> k <= k' -> armQ X k d0 m Q.
Proof. intros A X k k' d0 m Q H Hk d M. apply H. eapply MPL_mono; [exact M| exact Hk]. Qed.
 
Lemma armQ_enter : forall {A} X (d0 : DS) (m : MDP A) Q, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 -> armQ X 0 d0 m Q -> dspecL (atQ X d0) m Q.
Proof. intros A X d0 m Q D L P H. apply H. apply MPL_start; assumption. Qed.
 
Lemma armQ_specL : forall X K (d0 : DS) (m : MDP Z), dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 -> callerX X -> 239 * K <= ARM_OUT_MAX ->
  armQ X 0 d0 m (QKL X K d0) ->
  mspecL LBUDGET (QD X d0) (m d0)
         (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinvZ d' /\ arm_frame d0 d' /\ 0 <= rc <= 2).
Proof.
  intros X K d0 m D L P HX HK H. eapply mspecL_conseq; [exact (armQ_enter X d0 m _ D L P H d0)| intros s mo HG; split; [reflexivity| split; [exact HG| exact HX]]|].
  intros [rc d'] s mo [[(D' & L' & F') Hrc] [HG _]]. cbn in *. split; [exact HG|]. split; [exact D'|]. split; [exact L'|]. split; [| exact Hrc].
  eapply mfL_arm_frame; [exact F'| exact HK].
Qed.

 
 
 
#[local] Abbreviation KILLP := (@z_killS PState bptr zkillD_defP zkillD_infP zkillD_gzP).    

Lemma tget_mfL : forall X (d0 : DS), dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 -> dspecL (atQ X d0) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget PState bptr zt zobj) (ST X 0 d0).
Proof. intros X d0 D L P. eapply dspecL_post; [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.tget_mfv libinvZ X d0 D L P)|]. intros a d s mo [[_ M] G]. split; [exact M| exact G]. Qed.
Lemma tget_mfLv' : forall X (d0 : DS), dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  dspecL (atQ X d0) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget PState bptr zt zobj) (QVL X 0 d0 (fun t => t = d_t d0)).
Proof. intros X d0 D L P. exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.tget_mfv libinvZ X d0 D L P). Qed.
 
Lemma tput_mfLZ : forall X (d0 : DS) t, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 -> dspecL (atQ X d0) (@OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput PState bptr zt zobj t) (ST X 0 d0).
Proof.
  intros X d0 t D L P. apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.tput_mf libinvZ X d0 t D); [| exact P].
  destruct L as (A & B & C). split; [destruct d0; exact A| split; [destruct d0; exact B| destruct d0; exact C]].
Qed.

 
 
Lemma dsl_hdrop_mfL (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : forall X (d0 : DS) kind, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  d_alloc_n d0 + GZCLOSE_TICKS_S < 2^31 ->
  dspecL (atQ X d0) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop Lz KILLP kind) (ST X GZCLOSE_TICKS_S d0).
Proof.
  intros X d0 kind D L P R. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop.
  replace GZCLOSE_TICKS_S with (0 + GZCLOSE_TICKS_S) by lia.
  eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.bind_mf libinvZ _ _ X 0 GZCLOSE_TICKS_S); [apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); auto| | lia| unfold GZCLOSE_TICKS_S; lia]. intros start d1 M1.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.MPL_pc _ _ _ _ M1) as P1. destruct M1 as (D1 & L1 & F1).
  assert (Hr1 : d_alloc_n d1 + GZCLOSE_TICKS_S < 2^31) by (destruct F1; lia).
  eapply bind_Q; [apply getD_Q|].
  destruct (hscan Lz _ 0 start kind (d_h d1)) as [slot|].
  - eapply (bind_stQ _ _ X _ (MPL GZCLOSE_TICKS_S d1)).
    + eapply stQ_weaken; [apply (dsl_hclear_L ZDUM zkillD_defP zkillD_infP zkillD_gzP libinvZ (AMZ GZ)); [exact D1| exact L1| exact Hr1]|].
      intros d2 [[D2 L2] HR].
      split; [exact D2|]. split; [exact L2|].
      destruct HR as [[_ ->]|[_ [[E _]|[E _ T]]]]; [apply mfL_refl; [unfold GZCLOSE_TICKS_S; lia| lia]| |].
      * rewrite E. destruct d1; constructor; cbn in *; try reflexivity; try lia; unfold GZCLOSE_TICKS_S; try lia; exists []; reflexivity.
      * rewrite E. destruct d1; constructor; cbn in *; try reflexivity; try lia; unfold GZCLOSE_TICKS_S in *; try lia; exists []; reflexivity.
    + intros [] d2 M2. eapply resQ_stQ; [apply ret_Q|]. exact M2.
  - eapply resQ_stQ; [apply ret_Q|]. split; [exact D1| split; [exact L1| apply mfL_refl; [unfold GZCLOSE_TICKS_S; lia| lia]]].
Qed.

 
Lemma armQ_hdrop (GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt) : forall {B} (g : bool -> MDP B) X k (d0 : DS) kind Q,
  0 <= k -> k + GZCLOSE_TICKS_S <= ARM_TICKS_MAX -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31 ->
  (forall b, armQ X (k + GZCLOSE_TICKS_S) d0 (g b) Q) ->
  armQ X k d0 (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop Lz KILLP kind) g) Q.
Proof.
  intros B g X k d0 kind Q Hk Hkn Hroom Hg d M.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.MPL_pc _ _ _ _ M) as Pd.
  pose proof M as (D & L & F).
  eapply (bind_stQ _ _ X _ (MPL GZCLOSE_TICKS_S d)); [apply (dsl_hdrop_mfL GZ X d kind D L Pd); destruct F; lia|].
  intros b d2 M2. apply (Hg b). eapply MPL_join; [exact M| exact M2| exact Hk| unfold GZCLOSE_TICKS_S; lia].
Qed.

 
Lemma hstore_mfLZ : forall X (d0 : DS) (i : N) kind (o o' : zobj) n n',
  dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  h_p (nthN i (d_h d0) h_empty) = Some o -> (N.to_nat i < 16)%nat ->
  obj_blks (Some o') = obj_blks (Some o) -> lib_payload (Some o') = true -> OI_D o' ->
  1 <= kind <= 64 -> 0 <= n' < 2^64 -> h_kind (nthN i (d_h d0) h_empty) = kind -> h_n (nthN i (d_h d0) h_empty) = n ->
  dspecL (atQ X d0) (hstore (ptr:=bptr) i kind o' n') (ST X 0 d0).
Proof.
  intros X d0 i kind o o' n n' D L P Ho Hi Hblks Hlib HOI Hk Hn' Hkind Hn. unfold hstore.
  pose proof (vw_h_len _ (di_wf _ D)) as Hlen.
  eapply resQ_stQ; [apply modify_Q; reflexivity|].
  split; [| split].
  - apply dinv_set_h; [exact D| rewrite length_set_nthN; exact Hlen| | |].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (vw_h _ (di_wf _ D))| cbn; lia].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_h0 _ D)| cbn; intros; lia].
    + rewrite set_nthN_set_nth. apply Forall_set_nth; [exact (di_bytes _ D)| intros bs [E|E]; injection E as E2; subst o'; discriminate Hlib].
  - unfold libinvZ. replace (sd_h d0 (set_nthN i (d_h d0) {| h_kind := kind; h_p := Some o'; h_n := n' |}))
      with (sd_h (sd_blocks d0 ([] ++ d_blocks d0)) (set_nthN i (d_h d0) {| h_kind := kind; h_p := Some o'; h_n := n' |})) by (destruct d0; reflexivity).
    apply (LI_slot_ok0 OI_D d0 i _); [exact L| rewrite Hlen; exact Hi| intros o2 E _; cbn [h_p] in E; injection E as <-; exact HOI| | constructor].
    cbn [map app h_p]. rewrite Ho, Hblks. apply Permutation_refl.
  - destruct d0; constructor; cbn in *; try reflexivity; try lia; exists []; reflexivity.
Qed.

 
 
 
 
Lemma room_outL : forall (d0 : DS) k, arm_room d0 -> k + 1 <= ARM_NOTES_MAX -> d_out_bytes d0 + 239 * (k + 1) < 2^63.
Proof. intros d0 k (_ & _ & H) Hk. unfold ARM_OUT_MAX, ARM_NOTES_MAX in *. lia. Qed.
Lemma room_ticksL : forall (d0 : DS), arm_room d0 -> d_alloc_n d0 + ARM_TICKS_MAX < 2^31.
Proof. intros d0 (_ & H & _). exact H. Qed.

 
Ltac latom :=
  idtac;
   
  lazymatch goal with GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt |- _ =>
  lazymatch goal with
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.ret_mf libinvZ); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u8) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_u8_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u16) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_u16_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_u32) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_u32_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_choice _) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_choice_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_flag) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_flag_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_bounded _ _) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_bounded_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_take _ _) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_take_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_fill _ _) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_fill_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (DslPrimD.dsl_dup _ _ _ _) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitL.dsl_dup_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tget) _ => apply tget_mfL; assumption
  | |- dspecL _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.tput _) _ => apply tput_mfLZ; assumption
  | |- dspecL _ (stageD _ _) _ => apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsFactsL.stageD_mf _ _ _ _ _ (AMZ GZ)); assumption
  | |- dspecL _ (keepD _ _ _ _) _ => apply (keepD_mfL _ _ (AMZ GZ)); [assumption| assumption| assumption| cbv; split; discriminate]
  end end.    

 
Ltac lstep :=
  idtac;
  lazymatch goal with GZ : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzCloseRunNoWf.gzclose_run_nowf_stmt |- _ =>
  lazymatch goal with
  | |- armQ _ _ _ (let x := _ in _) _ => cbv zeta
  | |- armQ _ _ _ (bindD (znote _ _ _) _) _ => apply (armQ_znote GZ); [lia| eapply room_outL; [eassumption| cbv; discriminate]|]
  | |- armQ _ _ _ (bindD (zreport _ _ _ _ _) _) _ => apply (armQ_zreport GZ); [lia| eapply room_outL; [eassumption| cbv; discriminate]|]
  | |- armQ _ _ _ (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_note _ _ _ _) _) _ => apply (armQ_note GZ); [lia| eapply room_outL; [eassumption| cbv; discriminate]|]
  | |- armQ _ _ _ (bindD (bindD _ _) _) _ => apply armQ_assoc
  | |- armQ _ _ _ (bindD (if ?b then _ else _) _) _ => destruct b eqn:?
  | |- armQ _ _ _ (bindD (match ?x with _ => _ end) _) _ => destruct x eqn:?
  | |- armQ _ _ _ (bindD (hd_get _) _) _ => unfold hd_get
  | |- armQ _ _ _ (bindD (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_hdrop _ _ _) _) _ =>
      apply (armQ_hdrop GZ); [lia| unfold GZCLOSE_TICKS_S, ARM_TICKS_MAX in *; lia| eapply room_ticksL; eassumption| intros ?]
  | |- armQ _ _ _ (bindD _ _) _ => apply armQ_step; [intros; latom| intros ?]
  | |- armQ _ _ _ (znote _ _ _) (QVL _ _ _ _) => unfold znote; apply (armQ_note_last GZ); [lia| eapply room_outL; [eassumption| cbv; discriminate]| lia]
  | |- armQ _ _ _ (zreport _ _ _ _ _) (QVL _ _ _ _) => unfold zreport, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.dsl_report; apply (armQ_note_last GZ); [lia| eapply room_outL; [eassumption| cbv; discriminate]| lia]
  | |- armQ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) (QVL _ _ _ _) => apply armQ_retv; [lia| exact I]
  | |- armQ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret (if ?b then _ else _)) _ => destruct b eqn:?
  | |- armQ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret (rc_okZ _)) (QKL _ _ _) => apply armQ_ret_okZ; lia
  | |- armQ _ _ _ (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec.DslPrimD.ret _) (QKL _ _ _) => apply armQ_ret; [lia| cbv; split; discriminate]
  | |- armQ _ _ _ (if ?b then _ else _) _ => apply armQ_if; intros ?
  | |- armQ _ _ _ (match ?x with _ => _ end) _ => destruct x eqn:?
  | |- armQ _ _ _ _ (QVL _ _ _ _) => apply armQ_last; [intros; latom| lia]
  end end.
Ltac lsteps := repeat lstep.

 
Definition armLZ (k : N) : Prop := forall (d : DS) (X : list (bptr * Z)), dinv d -> libinvZ d -> arm_room d -> callerX X ->
  mspecL LBUDGET (QD X d) (z_stepD_allP k d)
         (fun r s mo => let '(rc, d') := r in QD X d' s mo /\ dinv d' /\ libinvZ d' /\ arm_frame d d' /\ 0 <= rc <= 2).
