(* [comment removed for export]



 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Prog ZIface DeflateState Deflate InflateState Inflate.
Import -(notations) ZIface DeflateState Deflate InflateState Inflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv KEvP ModelInv
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc StepB.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWantL. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmLockP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MPL := (ArmKitL.MPL libinvZ).
#[local] Abbreviation ST X k d0 := (stQ X (MPL k d0)).

(* ===================================================================== *)
(** ** Conjunction of two live-byte triples *)
(* ===================================================================== *)
Lemma twl_conj : forall {R} B (t : itree node R) mo (P1 P2 : R -> Model -> Prop),
  twl B t mo P1 -> twl B t mo P2 -> twl B t mo (fun r mo1 => P1 r mo1 /\ P2 r mo1).
Proof.
  intros R B t. induction t as [r|n k IH]; intros mo P1 P2 H1 H2; cbn -[StepB.NF] in *.
  - split; assumption.
  - destruct H1 as [Hn Hk1]. destruct H2 as [_ Hk2]. split; [exact Hn|].
    intros rsp mo' evs Hst. destruct (Hk1 rsp mo' evs Hst) as [HB K1]. destruct (Hk2 rsp mo' evs Hst) as [_ K2]. split; [exact HB| apply IH; assumption].
Qed.
Lemma mspecL_conj {A} (P : assn PState) (m : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.Monad.M PState A) (Q1 Q2 : A -> assn PState) :
  mspecL LBUDGET P m Q1 -> mspecL LBUDGET P m Q2 -> mspecL LBUDGET P m (fun a s mo => Q1 a s mo /\ Q2 a s mo).
Proof.
  intros H1 H2 s mo HP. unfold etwl. eapply twl_mono; [apply (twl_conj _ _ _ _ _ (H1 s mo HP) (H2 s mo HP))|].
  intros [|[a s']] mo1; cbn; tauto.
Qed.
Lemma dspecL_conj : forall {A} (P : dassn PState bptr zt zobj) (m : MDP A) Q1 Q2,
  dspecL P m Q1 -> dspecL P m Q2 -> dspecL P m (fun a d s mo => Q1 a d s mo /\ Q2 a d s mo).
Proof.
  intros A P m Q1 Q2 H1 H2 d. eapply mspecL_conseq; [apply (mspecL_conj _ _ _ _ (H1 d) (H2 d))| auto|].
  intros [a d'] s mo [X Y]; cbn in *. auto.
Qed.

(* ===================================================================== *)
(** ** HKL0 / HKL: a program keeps the handle table (live-byte logic) *)
(* ===================================================================== *)
Definition HKL0 {A} (m : MDP A) : Prop := forall (X : list (bptr * Z)) (d : DS), dspecL (atQ X d) m (stQ X (fun d' => d_h d' = d_h d)).
Definition HKL {A} (m : MDP A) : Prop :=
  forall (X : list (bptr * Z)) (d : DS), dinv d -> libinvZ d -> dspecL (atQ X d) m (stQ X (fun d' => d_h d' = d_h d)).
Lemma HKL_of0 : forall {A} (m : MDP A), HKL0 m -> HKL m.
Proof. intros A m H X d _ _. apply H. Qed.

Lemma HKL0_ret : forall {A} (a : A), HKL0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a).
Proof. intros A a X d. eapply resQ_stQ; [apply ret_Q| reflexivity]. Qed.
Lemma HKL0_bind : forall {A B} (m : MDP A) (f : A -> MDP B), HKL0 m -> (forall a, HKL0 (f a)) -> HKL0 (bindD m f).
Proof.
  intros A B m f Hm Hf X d. eapply bind_stQ; [apply Hm|]. intros a d1 E1.
  eapply stQ_weaken; [apply Hf| intros d2 E2; cbv beta in *; congruence].
Qed.
Lemma HKL_bind0 : forall {A B} (m : MDP A) (f : A -> MDP B), HKL m -> (forall a, HKL0 (f a)) -> HKL (bindD m f).
Proof.
  intros A B m f Hm Hf X d D L. eapply bind_stQ; [apply (Hm X d D L)|]. intros a d1 E1.
  eapply stQ_weaken; [apply Hf| intros d2 E2; cbv beta in *; congruence].
Qed.
Lemma HKL0_if : forall {A} (b : bool) (m1 m2 : MDP A), HKL0 m1 -> HKL0 m2 -> HKL0 (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma HKL_if : forall {A} (b : bool) (m1 m2 : MDP A), HKL m1 -> HKL m2 -> HKL (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma HKL0_pure : forall {A} (f : DS -> A * DS), (forall d, held (snd (f d)) = held d /\ d_h (snd (f d)) = d_h d) -> HKL0 (pureD f).
Proof. intros A f Hf X d. destruct (Hf d) as [E1 E2]. eapply resQ_stQ; [apply pure_Q; exact E1| exact E2]. Qed.
Lemma HKL0_modify : forall (f : DS -> DS), (forall d, held (f d) = held d /\ d_h (f d) = d_h d) -> HKL0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f).
Proof. intros f Hf X d. destruct (Hf d) as [E1 E2]. eapply resQ_stQ; [apply modify_Q; exact E1| exact E2]. Qed.
Lemma HKL0_getD_bind : forall {B} (f : DS -> MDP B), (forall d, HKL0 (f d)) -> HKL0 (bindD getD f).
Proof. intros B f Hf X d. eapply bind_Q; [apply getD_Q|]. apply Hf. Qed.

Lemma HKL0_dsl_u8 : HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 PState bptr zt zobj).
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8. apply HKL0_pure. intros d. cbn [snd]. destruct (d_fe d <=? d_pc d); [split; reflexivity| split; destruct d; reflexivity]. Qed.
Lemma HKL0_dsl_u16 : HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 PState bptr zt zobj).
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16. apply HKL0_bind; [apply HKL0_dsl_u8| intros a]. apply HKL0_bind; [apply HKL0_dsl_u8| intros b]. apply HKL0_ret. Qed.
Lemma HKL0_dsl_u32 : HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 PState bptr zt zobj).
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32. apply HKL0_bind; [apply HKL0_dsl_u16| intros a]. apply HKL0_bind; [apply HKL0_dsl_u16| intros b]. apply HKL0_ret. Qed.
Lemma HKL0_dsl_choice : forall n, HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice PState bptr zt zobj n).
Proof. intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice. apply HKL0_bind; [apply HKL0_dsl_u8| intros b]. apply HKL0_ret. Qed.
Lemma HKL0_dsl_bounded : forall L cap, HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded PState bptr zt zobj L cap).
Proof. intros L cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded. apply HKL0_bind; [apply HKL0_dsl_u16| intros b]. apply HKL0_ret. Qed.
Lemma HKL0_dsl_flag : HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag PState bptr zt zobj).
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag. apply HKL0_getD_bind. intros d. apply HKL0_bind.
  - destruct (d_nbits d =? 0); [| apply HKL0_ret]. apply HKL0_bind; [apply HKL0_dsl_u8| intros b]. apply HKL0_modify. intros d'; split; destruct d'; reflexivity.
  - intros []. apply HKL0_pure. intros d'. cbn [snd]. split; destruct d'; reflexivity.
Qed.
Lemma HKL0_tget : HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget PState bptr zt zobj).
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply HKL0_pure. intros d; split; reflexivity. Qed.
Lemma HKL0_tput : forall t, HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput PState bptr zt zobj t).
Proof. intros t. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. apply HKL0_modify. intros d; split; destruct d; reflexivity. Qed.
Lemma HKL0_hd_get : forall id, HKL0 (hd_get (St:=PState) (ptr:=bptr) id).
Proof. intros id. unfold hd_get. apply HKL0_bind; [apply HKL0_tget| intros t]. apply HKL0_ret. Qed.
Lemma HKL0_dsl_hget : forall L kind, HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget PState bptr zt zobj L kind).
Proof.
  intros L kind. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget. apply HKL0_bind; [apply HKL0_dsl_choice| intros start].
  apply HKL0_pure. intros d. cbn [snd]. destruct (hscan _ _ _ _ _ _); split; reflexivity.
Qed.
Lemma HKL0_dsl_take : forall L cap, HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take PState bptr zt zobj L cap).
Proof.
  intros L cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take. apply HKL0_bind; [apply HKL0_dsl_bounded| intros want].
  apply HKL0_pure. intros d. cbn [snd]. destruct (d_fe d <=? d_pc d); [split; reflexivity|]. split; destruct d; reflexivity.
Qed.
Lemma HKL0_dsl_fill : forall n, HKL0 (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill PState bptr zt zobj n).
Proof. intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill. apply HKL0_pure. intros d. destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. cbn [snd]. split; destruct d; reflexivity. Qed.
Lemma HKL0_note : forall line, HKL0 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line).
Proof.
  intros line X d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note. eapply resQ_stQ; [apply dsl_vnote_v_L|].
  unfold vnote_upd. destruct (d_terse d); [| destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d + zlength (note_clip Lz line))]; destruct d; reflexivity.
Qed.
Lemma HKL0_znote : forall line, HKL0 (znote (ptr:=bptr) ps_so set_so_ps line).
Proof. intros line. unfold znote. apply HKL0_note. Qed.
Lemma HKL0_zreport : forall what rc p, HKL0 (zreport (ptr:=bptr) ps_so set_so_ps what rc p).
Proof. intros what rc p. unfold zreport, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report. apply HKL0_note. Qed.
Lemma HKL0_stageD : forall cap kind, HKL0 (stageD (St:=PState) (ptr:=bptr) cap kind).
Proof.
  intros cap kind. unfold stageD. apply HKL0_bind; [apply HKL0_dsl_choice| intros pick]. apply HKL0_bind.
  - apply HKL0_if; [| apply HKL0_ret]. apply HKL0_bind; [apply HKL0_dsl_hget| intros g]. destruct g as [[slot e]|]; [destruct (h_p e)|]; apply HKL0_ret.
  - intros r. destruct r; [apply HKL0_ret|]. apply HKL0_if; [apply HKL0_dsl_take|].
    apply HKL0_bind; [apply HKL0_dsl_bounded| intros n]. apply HKL0_if; [apply HKL0_ret| apply HKL0_dsl_fill].
Qed.
(** the arena atoms need the room facts: premises used *)
Lemma HKL_dsl_zalloc : forall n, HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n).
Proof.
  intros n X d D L. eapply dspecL_post; [apply dsl_zalloc_L; [exact D| exact (LI_facts_ok OI_D _ D L)]|].
  intros b d' s mo [(-> & _ & -> & HG)|(-> & _ & p & -> & HG)]; (split; [| exact HG]); [reflexivity| destruct d; reflexivity].
Qed.
Lemma HKL_dsl_dup : forall p extra, HKL (DslPrimD.dsl_dup raw_malloc Lz p extra).
Proof.
  intros p extra. unfold DslPrimD.dsl_dup. cbv zeta. apply HKL_if; [apply HKL_of0; apply HKL0_ret|].
  apply HKL_bind0; [apply HKL_dsl_zalloc| intros ok]. apply HKL0_ret.
Qed.
Lemma HKL_zliftD : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A),
  (forall t sc cf, exists a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') /\ Forall req_okT (zg_log g') /\ (nZA (zg_log g') <= 7)%nat) ->
  HKL (ZHooksD.zliftD raw_malloc raw_free req garb m).
Proof.
  intros A req garb m RUN X d D L. destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (a & g' & E & F & N7).
  eapply dspecL_post; [apply (zliftD_L X d req garb m a g' E F D); apply lib_transient_start; [exact (LI_facts_ok OI_D _ D L)| lia]|].
  intros a' d' s mo (-> & (ps & _ & ->) & HG). split; [| exact HG]. unfold zapply. destruct d; reflexivity.
Qed.
Lemma HKL_zliftD_log : forall {A} n (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A), log_lemma n req garb m -> n <= 7 ->
  HKL (ZHooksD.zliftD raw_malloc raw_free req garb m).
Proof.
  intros A n req garb m LOG Hn. apply HKL_zliftD. intros t sc cf. destruct (LOG (mkG t sc cf []) eq_refl) as (a & g' & E & LT).
  exists a, g'. split; [exact E|]. split; [exact (lt_req _ _ _ LT)| pose proof (lt_nza _ _ _ LT); lia].
Qed.
Lemma HKL_zliftD_new : forall {A} n (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) Rf Rs, run_lemmaN n req garb m Rf Rs -> n <= 7 ->
  HKL (ZHooksD.zliftD raw_malloc raw_free req garb m).
Proof.
  intros A n req garb m Rf Rs RUN Hn. apply HKL_zliftD. intros t sc cf. destruct (RUN t sc cf) as (a & g' & E & _ & _ & CASES).
  exists a, g'. split; [exact E|]. destruct CASES as [[LT _]|(CH & Hlen & _)].
  - split; [exact (lt_req _ _ _ LT)| pose proof (lt_nza _ _ _ LT); lia].
  - pose proof (chrono_nZA _ _ _ CH) as Hn2. rewrite nZA_rev, length_rev in Hn2.
    split; [rewrite <- (rev_involutive (zg_log g')); apply Forall_rev; eapply chrono_req; exact CH| rewrite Hn2; lia].
Qed.

Ltac hklatom :=
  idtac;
  lazymatch goal with
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) => apply HKL_of0; apply HKL0_ret
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8) => apply HKL_of0; apply HKL0_dsl_u8
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16) => apply HKL_of0; apply HKL0_dsl_u16
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32) => apply HKL_of0; apply HKL0_dsl_u32
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice _) => apply HKL_of0; apply HKL0_dsl_choice
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag) => apply HKL_of0; apply HKL0_dsl_flag
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded _ _) => apply HKL_of0; apply HKL0_dsl_bounded
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take _ _) => apply HKL_of0; apply HKL0_dsl_take
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill _ _) => apply HKL_of0; apply HKL0_dsl_fill
  | |- HKL (DslPrimD.dsl_dup _ _ _ _) => apply HKL_dsl_dup
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget) => apply HKL_of0; apply HKL0_tget
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput _) => apply HKL_of0; apply HKL0_tput
  | |- HKL (hd_get _) => apply HKL_of0; apply HKL0_hd_get
  | |- HKL (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget _ _) => apply HKL_of0; apply HKL0_dsl_hget
  | |- HKL (stageD _ _) => apply HKL_of0; apply HKL0_stageD
  | |- HKL (znote _ _ _) => apply HKL_of0; apply HKL0_znote
  | |- HKL (zreport _ _ _ _ _) => apply HKL_of0; apply HKL0_zreport
  end.

(* ===================================================================== *)
(** ** The locked chain (L) *)
(* ===================================================================== *)
Definition armQH {A} (X : list (bptr * Z)) (k : Z) (d0 : DS) (H : list (handle zobj)) (m : MDP A) (Q : A -> DS -> assn PState) : Prop :=
  forall d, MPL k d0 d -> d_h d = H -> dspecL (atQ X d) m Q.

Lemma armQH_drop : forall {A} X k d0 H (m : MDP A) Q, armQ X k d0 m Q -> armQH X k d0 H m Q.
Proof. intros A X k d0 H m Q G d M _. exact (G d M). Qed.

Lemma armQH_step : forall {A B} (m : MDP A) (g : A -> MDP B) X k (d0 : DS) H Q,
  (forall d, dinv d -> libinvZ d -> d_pc d <= d_fe d -> dspecL (atQ X d) m (ST X 0 d)) -> HKL m ->
  (forall a, armQH X k d0 H (g a) Q) ->
  armQH X k d0 H (bindD m g) Q.
Proof.
  intros A B m g X k d0 H Q Hm Hk Hg d M E. destruct M as (D & L & F). pose proof (conj D (conj L F)) as M.
  eapply bind_stQ with (K := fun d' => MPL 0 d d' /\ d_h d' = d_h d).
  - eapply dspecL_post; [apply (dspecL_conj _ _ _ _ (Hm d D L ltac:(destruct F; lia)) (Hk X d D L))|].
    intros a d' s mo [[M1 HG] [E1 _]]. split; [split; [exact M1| exact E1]| exact HG].
  - intros a d2 [M2 E2]. apply (Hg a d2); [eapply MPL_join0; [exact M| exact M2]| congruence].
Qed.

Lemma armQH_stepv : forall {A B} (m : MDP A) (g : A -> MDP B) X k (d0 : DS) H (V : A -> Prop) Q,
  (forall d, dinv d -> libinvZ d -> d_pc d <= d_fe d -> dspecL (atQ X d) m (QVL X 0 d V)) -> HKL m ->
  (forall a, V a -> armQH X k d0 H (g a) Q) ->
  armQH X k d0 H (bindD m g) Q.
Proof.
  intros A B m g X k d0 H V Q Hm Hk Hg d M E. destruct M as (D & L & F). pose proof (conj D (conj L F)) as M.
  eapply bind_stQv with (K := fun a d' => (V a /\ MPL 0 d d') /\ d_h d' = d_h d).
  - eapply dspecL_post; [apply (dspecL_conj _ _ _ _ (Hm d D L ltac:(destruct F; lia)) (Hk X d D L))|].
    intros a d' s mo [[M1 HG] [E1 _]]. split; [split; [exact M1| exact E1]| exact HG].
  - intros a d2 [[Va M2] E2]. apply (Hg a Va d2); [eapply MPL_join0; [exact M| exact M2]| congruence].
Qed.

Lemma armQH_note : forall {B} (g : unit -> MDP B) X k (d0 : DS) H line Q,
  0 <= k -> d_out_bytes d0 + 239 * (k + 1) < 2^63 ->
  armQH X (k + 1) d0 H (g tt) Q ->
  armQH X k d0 H (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line) g) Q.
Proof.
  intros B g X k d0 H line Q Hk Hob Hg d M E. destruct M as (D & L & F).
  eapply bind_stQ with (K := fun d' => MPL (k + 1) d0 d' /\ d_h d' = d_h d).
  - eapply dspecL_post; [apply (dspecL_conj _ _ _ _ (ArmKitL.dsl_note_mf _ _ _ _ AMZ X d line D L ltac:(destruct F; lia) ltac:(destruct F; lia)) (HKL0_note line X d))|].
    intros a d' s mo [[M1 HG] [E1 _]]. split; [| exact HG]. split; [| exact E1].
    eapply (MPL_join k 1); [split; [exact D| split; [exact L| exact F]]| exact M1| exact Hk| lia].
  - intros [] d2 [M2 E2]. apply (Hg d2 M2). congruence.
Qed.

Lemma armQH_ret : forall X k K (d0 : DS) H rc, k <= K -> 0 <= rc <= 2 -> armQH X k d0 H (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret rc) (QKL X K d0).
Proof. intros X k K d0 H rc Hk Hrc d M _. exact (armQ_ret X k K d0 rc Hk Hrc d M). Qed.
Lemma armQH_if : forall {A} (b : bool) X k d0 H (m1 m2 : MDP A) Q,
  (b = true -> armQH X k d0 H m1 Q) -> (b = false -> armQH X k d0 H m2 Q) -> armQH X k d0 H (if b then m1 else m2) Q.
Proof. intros A b X k d0 H m1 m2 Q H1 H2. destruct b; [apply H1| apply H2]; reflexivity. Qed.
Lemma armQH_assoc : forall {A B C} (m : MDP A) (f : A -> MDP B) (g : B -> MDP C) X k d0 H Q,
  armQH X k d0 H (bindD m (fun a => bindD (f a) g)) Q -> armQH X k d0 H (bindD (bindD m f) g) Q.
Proof. intros A B C m f g X k d0 H Q G d M E. eapply dspecL_extm; [intros d' s; symmetry; apply bindD_assoc| exact (G d M E)]. Qed.

Lemma armQH_hstore : forall {B} (g : unit -> MDP B) X k (d0 : DS) H (i : N) kind (o o' : zobj) n n' Q,
  (i < 16)%N -> h_p (nthN i H h_empty) = Some o -> h_kind (nthN i H h_empty) = kind -> h_n (nthN i H h_empty) = n ->
  obj_blks (Some o') = obj_blks (Some o) -> lib_payload (Some o') = true -> OI_D o' -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  armQ X k d0 (g tt) Q ->
  armQH X k d0 H (bindD (hstore (ptr:=bptr) i kind o' n') g) Q.
Proof.
  intros B g X k d0 H i kind o o' n n' Q Hi Ho Hk Hn Hb Hl HOI Hkind Hn' Hg d M E. subst H.
  eapply bind_stQ; [apply (hstore_mfLZ X d i kind o o' n n'); try assumption; [| | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmKitL.MPL_pc; exact M| lia]; destruct M as (D & L & _); assumption|].
  intros [] d2 M2. apply Hg. eapply MPL_join0; [exact M| exact M2].
Qed.

Lemma armQ_want_def_lock : forall {B} (g : option defh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 6 <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w H, WDEFt w H -> armQH X (k + 6) d0 H (g w) Q) ->
  armQ X k d0 (bindD (want_def raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros B g X k d0 Q Hk HK HR Hg. apply armQ_want_def_st; [exact Hk| exact HK| exact HR|].
  intros w d' W M'. apply (Hg w (d_h d') (proj1 (WDEF_t w d') W) d' M' eq_refl).
Qed.

Ltac lhstep :=
  idtac;
  lazymatch goal with
  | |- armQH _ _ _ _ (let x := _ in _) _ => cbv zeta
  | |- armQH _ _ _ _ (bindD (znote _ _ _) _) _ => unfold znote at 1; apply armQH_note; [lia| eapply room_outL; [eassumption| cbv; discriminate]|]
  | |- armQH _ _ _ _ (bindD (zreport _ _ _ _ _) _) _ => unfold zreport at 1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report at 1; apply armQH_note; [lia| eapply room_outL; [eassumption| cbv; discriminate]|]
  | |- armQH _ _ _ _ (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note _ _ _ _) _) _ => apply armQH_note; [lia| eapply room_outL; [eassumption| cbv; discriminate]|]
  | |- armQH _ _ _ _ (bindD (bindD _ _) _) _ => apply armQH_assoc
  | |- armQH _ _ _ _ (bindD (if ?b then _ else _) _) _ => destruct b eqn:?
  | |- armQH _ _ _ _ (bindD (match ?x with _ => _ end) _) _ => destruct x eqn:?
  | |- armQH _ _ _ _ (bindD (hd_get _) _) _ => unfold hd_get at 1
  | |- armQH _ _ _ _ (bindD _ _) _ => apply armQH_step; [intros; latom| hklatom| intros ?]
  | |- armQH _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (if ?b then _ else _)) _ => destruct b eqn:?
  | |- armQH _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (rc_okZ _)) (QKL _ _ _) => apply armQH_ret; [lia| apply rc_okZ_rangeL']
  | |- armQH _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) (QKL _ _ _) => apply armQH_ret; [lia| cbv; split; discriminate]
  | |- armQH _ _ _ _ (if ?b then _ else _) _ => apply armQH_if; intros ?
  | |- armQH _ _ _ _ (match ?x with _ => _ end) _ => destruct x eqn:?
  end.
Ltac lhsteps := repeat lhstep.

(* ===================================================================== *)
(** ** Arms that store twice (4 [def_params], 8 [def_header]): re-file AND KEEP the lock; a bound [ret]; the arena request *)
(* ===================================================================== *)
Lemma hstore_hL : forall X (d : DS) i kind (o' : zobj) n',
  dspecL (atQ X d) (hstore (ptr:=bptr) i kind o' n') (stQ X (fun d' => d_h d' = set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof. intros X d i kind o' n'. unfold hstore. eapply resQ_stQ; [apply modify_Q; reflexivity| reflexivity]. Qed.

Lemma armQH_hstore_relock : forall {B} (g : unit -> MDP B) X k (d0 : DS) H (i : N) kind (o o' : zobj) n n' Q,
  (i < 16)%N -> h_p (nthN i H h_empty) = Some o -> h_kind (nthN i H h_empty) = kind -> h_n (nthN i H h_empty) = n ->
  obj_blks (Some o') = obj_blks (Some o) -> lib_payload (Some o') = true -> OI_D o' -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  (forall H', nthN i H' h_empty = {| h_kind := kind; h_p := Some o'; h_n := n' |} -> armQH X k d0 H' (g tt) Q) ->
  armQH X k d0 H (bindD (hstore (ptr:=bptr) i kind o' n') g) Q.
Proof.
  intros B g X k d0 H i kind o o' n n' Q Hi Ho Hk Hn Hb Hl HOI Hkind Hn' Hg d M E. subst H.
  pose proof (vw_h_len _ (di_wf _ (proj1 M))) as Hlen.
  eapply bind_stQ with (K := fun d' => MPL k d0 d' /\ d_h d' = set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |}).
  - eapply dspecL_post.
    + apply dspecL_conj; [| apply hstore_hL].
      apply (hstore_mfLZ X d i kind o o' n n'); try assumption; [| | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmKitL.MPL_pc; exact M| lia]; destruct M as (D & L & _); assumption.
    + intros [] d' s mo [[M1 HG] [E1 _]]. split; [split; [eapply MPL_join0; [exact M| exact M1]| exact E1]| exact HG].
  - intros [] d2 [M2 E2]. apply (Hg (d_h d2)); [| exact M2| reflexivity].
    rewrite E2, nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. rewrite Hlen. lia.
Qed.

Lemma armQH_ret_bind : forall {A B} (a : A) (g : A -> MDP B) X k d0 H Q, armQH X k d0 H (g a) Q -> armQH X k d0 H (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) g) Q.
Proof. intros A B a g X k d0 H Q G d M E. apply (dspecL_extm (g a)); [intros d' s; reflexivity| exact (G d M E)]. Qed.
Lemma armQ_ret_bind : forall {A B} (a : A) (g : A -> MDP B) X k d0 Q, armQ X k d0 (g a) Q -> armQ X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) g) Q.
Proof. intros A B a g X k d0 Q G d M. apply (dspecL_extm (g a)); [intros d' s; reflexivity| exact (G d M)]. Qed.

Lemma dsl_zalloc_mfLZ : forall X (d0 : DS) n, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  dspecL (atQ X d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) (ST X 0 d0).
Proof.
  intros X d0 n Hd Hl Hpc. eapply (dsl_zalloc_stQ ZDUM zkillD_defP zkillD_infP libinvZ AMZ); [exact Hd| exact Hl|]. intros d' Hd' [->|[q ->]].
  - split; [exact Hd| split; [exact Hl| apply mfL_refl; lia]].
  - split; [exact Hd'|]. split; [eapply (SpinePure.libinv_zalloc_push ZDUM zkillD_defP zkillD_infP libinvZ AMZ); exact Hl|].
    unfold zalloc_push. destruct d0; constructor; cbn in *; try reflexivity; try lia; [exists []; reflexivity| eexists [_]; reflexivity].
Qed.
Lemma armQH_zalloc : forall {B} (g : bool -> MDP B) X k (d0 : DS) H n Q,
  (forall ok, armQH X k d0 H (g ok) Q) -> armQH X k d0 H (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 H n Q Hg. apply armQH_step; [intros; apply dsl_zalloc_mfLZ; assumption| apply HKL_dsl_zalloc| exact Hg]. Qed.
