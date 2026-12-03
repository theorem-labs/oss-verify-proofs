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
     LB_Tables LB_Inv LB_StmtA LB_Raw LB_Logic LB_Alloc.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ByteFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslLogic. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import CapsD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmSpec. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslPrimDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslRunDFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpinePure. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import SpineFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LiveD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ArmKitP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZHooksD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZLiftFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZArmsFactsP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZKillFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZLiftKit. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZArmsFacts12. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvD. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import LibInvX. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import ZDefStatus. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import OIdef. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmChainP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ArmPendP. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DslSpec Require Import ZWant.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export ZArmsD ZArmsGen.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).
#[local] Abbreviation MP := (ArmKitP.MP libinvZ).
#[local] Abbreviation ST X k d0 := (stG X (MP k d0)).

(* ===================================================================== *)
(** ** Conjunction of two triples *)
(* ===================================================================== *)
Lemma dspecP_conj : forall {A} (P : dassn PState bptr zt zobj) (m : MDP A) Q1 Q2,
  dspecP P m Q1 -> dspecP P m Q2 -> dspecP P m (fun a d s mo => Q1 a d s mo /\ Q2 a d s mo).
Proof.
  intros A P m Q1 Q2 H1 H2 d. eapply mspecP_conseq; [apply (mspecP_conj _ _ _ _ (H1 d) (H2 d))| auto|].
  intros [a d'] s mo [X Y]; cbn in *. auto.
Qed.

(* ===================================================================== *)
(** ** HK: a program keeps the handle table *)
(* ===================================================================== *)
Definition HK {A} (m : MDP A) : Prop := forall X (d : DS), dspecP (atG X d) m (stG X (fun d' => d_h d' = d_h d)).

Lemma HK_ret : forall {A} (a : A), HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a).
Proof. intros A a X d. eapply resG_stG; [apply ret_G| reflexivity]. Qed.
Lemma HK_bind : forall {A B} (m : MDP A) (f : A -> MDP B), HK m -> (forall a, HK (f a)) -> HK (bindD m f).
Proof.
  intros A B m f Hm Hf X d. eapply bind_stG; [apply Hm|]. intros a d1 E1.
  eapply stG_weaken; [apply Hf| intros d2 E2; cbv beta in *; congruence].
Qed.
Lemma HK_if : forall {A} (b : bool) (m1 m2 : MDP A), HK m1 -> HK m2 -> HK (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.
Lemma HK_pure : forall {A} (f : DS -> A * DS), (forall d, dheld (snd (f d)) = dheld d /\ d_h (snd (f d)) = d_h d) -> HK (pureD f).
Proof. intros A f Hf X d. destruct (Hf d) as [E1 E2]. eapply resG_stG; [apply pure_G; exact E1| exact E2]. Qed.
Lemma HK_modify : forall (f : DS -> DS), (forall d, dheld (f d) = dheld d /\ d_h (f d) = d_h d) -> HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.modify f).
Proof. intros f Hf X d. destruct (Hf d) as [E1 E2]. eapply resG_stG; [apply modify_G; exact E1| exact E2]. Qed.
Lemma HK_getD_bind : forall {B} (f : DS -> MDP B), (forall d, HK (f d)) -> HK (bindD getD f).
Proof. intros B f Hf X d. eapply bind_G; [apply getD_G|]. apply Hf. Qed.

Lemma HK_dsl_u8 : HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8 PState bptr zt zobj).
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8. apply HK_pure. intros d. cbn [snd]. destruct (d_fe d <=? d_pc d); [split; reflexivity| split; destruct d; reflexivity]. Qed.
Lemma HK_dsl_u16 : HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16 PState bptr zt zobj).
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16. apply HK_bind; [apply HK_dsl_u8| intros a]. apply HK_bind; [apply HK_dsl_u8| intros b]. apply HK_ret. Qed.
Lemma HK_dsl_u32 : HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32 PState bptr zt zobj).
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32. apply HK_bind; [apply HK_dsl_u16| intros a]. apply HK_bind; [apply HK_dsl_u16| intros b]. apply HK_ret. Qed.
Lemma HK_dsl_choice : forall n, HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice PState bptr zt zobj n).
Proof. intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice. apply HK_bind; [apply HK_dsl_u8| intros b]. apply HK_ret. Qed.
Lemma HK_dsl_bounded : forall L cap, HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded PState bptr zt zobj L cap).
Proof. intros L cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded. apply HK_bind; [apply HK_dsl_u16| intros b]. apply HK_ret. Qed.
Lemma HK_dsl_flag : HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag PState bptr zt zobj).
Proof.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag. apply HK_getD_bind. intros d. apply HK_bind.
  - destruct (d_nbits d =? 0); [| apply HK_ret]. apply HK_bind; [apply HK_dsl_u8| intros b]. apply HK_modify. intros d'; split; destruct d'; reflexivity.
  - intros []. apply HK_pure. intros d'. cbn [snd]. split; destruct d'; reflexivity.
Qed.
Lemma HK_tget : HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget PState bptr zt zobj).
Proof. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget. apply HK_pure. intros d; split; reflexivity. Qed.
Lemma HK_tput : forall t, HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput PState bptr zt zobj t).
Proof. intros t. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput. apply HK_modify. intros d; split; destruct d; reflexivity. Qed.
Lemma HK_hd_get : forall id, HK (hd_get (St:=PState) (ptr:=bptr) id).
Proof. intros id. unfold hd_get. apply HK_bind; [apply HK_tget| intros t]. apply HK_ret. Qed.
Lemma HK_dsl_hget : forall L kind, HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget PState bptr zt zobj L kind).
Proof.
  intros L kind. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget. apply HK_bind; [apply HK_dsl_choice| intros start].
  apply HK_pure. intros d. cbn [snd]. destruct (hscan _ _ _ _ _ _); split; reflexivity.
Qed.
Lemma HK_dsl_take : forall L cap, HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take PState bptr zt zobj L cap).
Proof.
  intros L cap. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take. apply HK_bind; [apply HK_dsl_bounded| intros want].
  apply HK_pure. intros d. cbn [snd]. destruct (d_fe d <=? d_pc d); [split; reflexivity|]. split; destruct d; reflexivity.
Qed.
Lemma HK_dsl_fill : forall n, HK (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill PState bptr zt zobj n).
Proof. intros n. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill. apply HK_pure. intros d. destruct (fill_bytes (N.to_nat n) (d_rng d) []) as [bs x]. cbn [snd]. split; destruct d; reflexivity. Qed.
Lemma HK_note : forall line, HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line).
Proof.
  intros line X d. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note. eapply resG_stG; [apply dsl_vnote_v_G; apply Lz_line_ok|].
  unfold vnote_upd. destruct (d_terse d); [| destruct (Z.of_N (DSL_OUT_MAX Lz) <? d_out_written d + zlength (note_clip Lz line))]; destruct d; reflexivity.
Qed.
Lemma HK_znote : forall line, HK (znote (ptr:=bptr) ps_so set_so_ps line).
Proof. intros line. unfold znote. apply HK_note. Qed.
Lemma HK_zreport : forall what rc p, HK (zreport (ptr:=bptr) ps_so set_so_ps what rc p).
Proof. intros what rc p. unfold zreport, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report. apply HK_note. Qed.
Lemma HK_dsl_zalloc : forall n, HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n).
Proof.
  intros n X d. eapply dspecP_post; [apply dsl_zalloc_G; cbv; reflexivity|].
  intros b d' s mo [(-> & _ & -> & HG)|(-> & _ & p & -> & HG)]; (split; [| exact HG]); [reflexivity| destruct d; reflexivity].
Qed.
Lemma HK_dsl_dup : forall p extra, HK (DslPrimD.dsl_dup raw_malloc Lz p extra).
Proof.
  intros p extra. unfold DslPrimD.dsl_dup. cbv zeta. apply HK_if; [apply HK_ret|].
  apply HK_bind; [apply HK_dsl_zalloc| intros ok]. apply HK_ret.
Qed.
Lemma HK_stageD : forall cap kind, HK (stageD (St:=PState) (ptr:=bptr) cap kind).
Proof.
  intros cap kind. unfold stageD. apply HK_bind; [apply HK_dsl_choice| intros pick]. apply HK_bind.
  - apply HK_if; [| apply HK_ret]. apply HK_bind; [apply HK_dsl_hget| intros g]. destruct g as [[slot e]|]; [destruct (h_p e)|]; apply HK_ret.
  - intros r. destruct r; [apply HK_ret|]. apply HK_if; [apply HK_dsl_take|].
    apply HK_bind; [apply HK_dsl_bounded| intros n]. apply HK_if; [apply HK_ret| apply HK_dsl_fill].
Qed.
(** a zmodel entry point whose run is total and library-sized keeps the table (the replay touches d_blocks / d_alloc_n only) *)
Lemma HK_zliftD : forall {A} (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A),
  (forall t sc cf, exists a g', m (hooksD req garb) (mkG t sc cf []) = Prog.MRet (a, g') /\ Forall req_okT (zg_log g')) ->
  HK (ZHooksD.zliftD raw_malloc raw_free req garb m).
Proof.
  intros A req garb m RUN X d. destruct (RUN (d_alloc_n d) (d_sched32 d) (d_cfg d)) as (a & g' & E & F).
  eapply dspecP_post; [apply (zliftD_G X d req garb m a g' E); apply req_okT_P_all; exact F|].
  intros a' d' s mo (-> & (ps & _ & ->) & HG). split; [| exact HG]. unfold zapply. destruct d; reflexivity.
Qed.
Lemma HK_zliftD_log : forall {A} n (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A), log_lemma n req garb m ->
  HK (ZHooksD.zliftD raw_malloc raw_free req garb m).
Proof.
  intros A n req garb m LOG. apply HK_zliftD. intros t sc cf. destruct (LOG (mkG t sc cf []) eq_refl) as (a & g' & E & LT).
  exists a, g'. split; [exact E| exact (lt_req _ _ _ LT)].
Qed.
Lemma HK_zliftD_new : forall {A} n (req garb : Z -> Z -> Z) (m : zhooks zghost -> SM zghost A) Rf Rs, run_lemmaN n req garb m Rf Rs ->
  HK (ZHooksD.zliftD raw_malloc raw_free req garb m).
Proof.
  intros A n req garb m Rf Rs RUN. apply HK_zliftD. intros t sc cf. destruct (RUN t sc cf) as (a & g' & E & _ & _ & CASES).
  exists a, g'. split; [exact E|]. destruct CASES as [[LT _]|(CH & _)]; [exact (lt_req _ _ _ LT)|].
  rewrite <- (rev_involutive (zg_log g')). apply Forall_rev. eapply chrono_req. exact CH.
Qed.

(** the atom table for HK *)
Ltac hkatom :=
  idtac;
  lazymatch goal with
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) => apply HK_ret
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u8) => apply HK_dsl_u8
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u16) => apply HK_dsl_u16
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_u32) => apply HK_dsl_u32
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_choice _) => apply HK_dsl_choice
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_flag) => apply HK_dsl_flag
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_bounded _ _) => apply HK_dsl_bounded
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_take _ _) => apply HK_dsl_take
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_fill _ _) => apply HK_dsl_fill
  | |- HK (DslPrimD.dsl_dup _ _ _ _) => apply HK_dsl_dup
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tget) => apply HK_tget
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.tput _) => apply HK_tput
  | |- HK (hd_get _) => apply HK_hd_get
  | |- HK (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_hget _ _) => apply HK_dsl_hget
  | |- HK (stageD _ _) => apply HK_stageD
  | |- HK (znote _ _ _) => apply HK_znote
  | |- HK (zreport _ _ _ _ _) => apply HK_zreport
  end.

(* ===================================================================== *)
(** ** The locked chain *)
(* ===================================================================== *)
Definition armGH {A} (X : list bptr) (k : Z) (d0 : DS) (H : list (handle zobj)) (m : MDP A) (Q : A -> DS -> assn PState) : Prop :=
  forall d, MP k d0 d -> d_h d = H -> dspecP (atG X d) m Q.

Lemma armGH_drop : forall {A} X k d0 H (m : MDP A) Q, armG X k d0 m Q -> armGH X k d0 H m Q.
Proof. intros A X k d0 H m Q G d M _. exact (G d M). Qed.

Lemma armGH_step : forall {A B} (m : MDP A) (g : A -> MDP B) X k (d0 : DS) H Q,
  (forall d, dinv d -> libinvZ d -> d_pc d <= d_fe d -> dspecP (atG X d) m (ST X 0 d)) -> HK m ->
  (forall a, armGH X k d0 H (g a) Q) ->
  armGH X k d0 H (bindD m g) Q.
Proof.
  intros A B m g X k d0 H Q Hm Hk Hg d M E.
  eapply bind_stG with (K := fun d' => MP 0 d d' /\ d_h d' = d_h d).
  - eapply dspecP_post; [apply (dspecP_conj _ _ _ _ (Hm d ltac:(destruct M as (D & _); exact D) ltac:(destruct M as (_ & L & _); exact L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmKitP.MP_pc _ _ _ _ M)) (Hk X d))|].
    intros a d' s mo [[M1 HG] [E1 _]]. split; [split; [exact M1| exact E1]| exact HG].
  - intros a d2 [M2 E2]. apply (Hg a d2); [eapply MP_join0; [exact M| exact M2]| congruence].
Qed.

Lemma armGH_stepv : forall {A B} (m : MDP A) (g : A -> MDP B) X k (d0 : DS) H (V : A -> Prop) Q,
  (forall d, dinv d -> libinvZ d -> d_pc d <= d_fe d -> dspecP (atG X d) m (QV X 0 d V)) -> HK m ->
  (forall a, V a -> armGH X k d0 H (g a) Q) ->
  armGH X k d0 H (bindD m g) Q.
Proof.
  intros A B m g X k d0 H V Q Hm Hk Hg d M E.
  eapply bind_stGv with (K := fun a d' => (V a /\ MP 0 d d') /\ d_h d' = d_h d).
  - eapply dspecP_post; [apply (dspecP_conj _ _ _ _ (Hm d ltac:(destruct M as (D & _); exact D) ltac:(destruct M as (_ & L & _); exact L) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmKitP.MP_pc _ _ _ _ M)) (Hk X d))|].
    intros a d' s mo [[M1 HG] [E1 _]]. split; [split; [exact M1| exact E1]| exact HG].
  - intros a d2 [[Va M2] E2]. apply (Hg a Va d2); [eapply MP_join0; [exact M| exact M2]| congruence].
Qed.

Lemma armGH_note : forall {B} (g : unit -> MDP B) X k (d0 : DS) H line Q,
  0 <= k -> d_out_bytes d0 + 239 * (k + 1) < 2^63 ->
  armGH X (k + 1) d0 H (g tt) Q ->
  armGH X k d0 H (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note ps_so set_so_ps Lz line) g) Q.
Proof.
  intros B g X k d0 H line Q Hk Hob Hg d M E. destruct M as (D & L & F).
  eapply bind_stG with (K := fun d' => MP (k + 1) d0 d' /\ d_h d' = d_h d).
  - eapply dspecP_post; [apply (dspecP_conj _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmKitP.dsl_note_mf _ _ _ _ AMZ X d line D L ltac:(destruct F; lia) ltac:(destruct F; lia)) (HK_note line X d))|].
    intros a d' s mo [[M1 HG] [E1 _]]. split; [| exact HG]. split; [| exact E1].
    eapply (MP_join k 1); [split; [exact D| split; [exact L| exact F]]| exact M1| exact Hk| lia].
  - intros [] d2 [M2 E2]. apply (Hg d2 M2). congruence.
Qed.

Lemma armGH_ret : forall X k K (d0 : DS) H rc, k <= K -> 0 <= rc <= 2 -> armGH X k d0 H (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret rc) (QK X K d0).
Proof. intros X k K d0 H rc Hk Hrc d M _. exact (armG_ret X k K d0 rc Hk Hrc d M). Qed.

Lemma armGH_if : forall {A} (b : bool) X k d0 H (m1 m2 : MDP A) Q,
  (b = true -> armGH X k d0 H m1 Q) -> (b = false -> armGH X k d0 H m2 Q) -> armGH X k d0 H (if b then m1 else m2) Q.
Proof. intros A b X k d0 H m1 m2 Q H1 H2. destruct b; [apply H1| apply H2]; reflexivity. Qed.
Lemma armGH_assoc : forall {A B C} (m : MDP A) (f : A -> MDP B) (g : B -> MDP C) X k d0 H Q,
  armGH X k d0 H (bindD m (fun a => bindD (f a) g)) Q -> armGH X k d0 H (bindD (bindD m f) g) Q.
Proof. intros A B C m f g X k d0 H Q G d M E. eapply dspecP_extm; [intros d' s; symmetry; apply bindD_assoc| exact (G d M E)]. Qed.

(* [comment removed for export] *)
Lemma armGH_hstore : forall {B} (g : unit -> MDP B) X k (d0 : DS) H (i : N) kind (o o' : zobj) n n' Q,
  (i < 16)%N -> h_p (nthN i H h_empty) = Some o -> h_kind (nthN i H h_empty) = kind -> h_n (nthN i H h_empty) = n ->
  obj_blks (Some o') = obj_blks (Some o) -> lib_payload (Some o') = true -> OI_D o' -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  armG X k d0 (g tt) Q ->
  armGH X k d0 H (bindD (hstore (ptr:=bptr) i kind o' n') g) Q.
Proof.
  intros B g X k d0 H i kind o o' n n' Q Hi Ho Hk Hn Hb Hl HOI Hkind Hn' Hg d M E. subst H.
  eapply bind_stG; [apply (hstore_mfZ X d i kind o o' n n'); try assumption; [| | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmKitP.MP_pc; exact M| lia]; destruct M as (D & L & _); assumption|].
  intros [] d2 M2. apply Hg. eapply MP_join0; [exact M| exact M2].
Qed.

(** entering the lock from [want_def]: [WDEF] only reads [d_h], so restate it over the table *)
Definition WDEFt (w : option defh) (H : list (handle zobj)) : Prop :=
  match w with
  | None => True
  | Some (slot, hn, z, ds) =>
      (slot < 16)%N /\ h_p (nthN slot H h_empty) = Some (ZO_def z ds) /\ h_kind (nthN slot H h_empty) = K_DEF
      /\ h_n (nthN slot H h_empty) = hn /\ 0 <= hn < 2^64 /\ dleg ds /\ dsz ds
  end.
Lemma WDEF_t : forall w d, WDEF w d <-> WDEFt w (d_h d).
Proof. intros [[[[slot hn] z] ds]|] d; cbn; tauto. Qed.

Lemma armG_want_def_lock : forall {B} (g : option defh -> MDP B) X k (d0 : DS) Q,
  0 <= k -> k + 6 <= ARM_NOTES_MAX -> arm_room d0 ->
  (forall w H, WDEFt w H -> armGH X (k + 6) d0 H (g w) Q) ->
  armG X k d0 (bindD (want_def raw_malloc raw_free ps_so set_so_ps) g) Q.
Proof.
  intros B g X k d0 Q Hk HK HR Hg. apply armG_want_def_st; [exact Hk| exact HK| exact HR|].
  intros w d' W M'. apply (Hg w (d_h d') (proj1 (WDEF_t w d') W) d' M' eq_refl).
Qed.

(* ===================================================================== *)
(** ** The driver for the locked stretch *)
(* ===================================================================== *)
Ltac hstep :=
  idtac;
  lazymatch goal with
  | |- armGH _ _ _ _ (let x := _ in _) _ => cbv zeta
  | |- armGH _ _ _ _ (bindD (znote _ _ _) _) _ => unfold znote at 1; apply armGH_note; [lia| eapply room_out; [eassumption| cbv; discriminate]|]
  | |- armGH _ _ _ _ (bindD (zreport _ _ _ _ _) _) _ => unfold zreport at 1; unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_report at 1; apply armGH_note; [lia| eapply room_out; [eassumption| cbv; discriminate]|]
  | |- armGH _ _ _ _ (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_note _ _ _ _) _) _ => apply armGH_note; [lia| eapply room_out; [eassumption| cbv; discriminate]|]
  | |- armGH _ _ _ _ (bindD (bindD _ _) _) _ => apply armGH_assoc
  | |- armGH _ _ _ _ (bindD (if ?b then _ else _) _) _ => destruct b eqn:?
  | |- armGH _ _ _ _ (bindD (match ?x with _ => _ end) _) _ => destruct x eqn:?
  | |- armGH _ _ _ _ (bindD (hd_get _) _) _ => unfold hd_get at 1
  | |- armGH _ _ _ _ (bindD _ _) _ => apply armGH_step; [intros; patom| hkatom| intros ?]
  | |- armGH _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (if ?b then _ else _)) _ => destruct b eqn:?
  | |- armGH _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret (rc_okZ _)) (QK _ _ _) => apply armGH_ret; [lia| apply rc_okZ_range']
  | |- armGH _ _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret _) (QK _ _ _) => apply armGH_ret; [lia| cbv; split; discriminate]
  | |- armGH _ _ _ _ (if ?b then _ else _) _ => apply armGH_if; intros ?
  | |- armGH _ _ _ _ (match ?x with _ => _ end) _ => destruct x eqn:?
  end.
Ltac hsteps := repeat hstep.

(* ===================================================================== *)
(** ** Arms that store twice (4 [def_params], 8 [def_header]): re-file AND KEEP the lock; a bound [ret]; the arena request *)
(* ===================================================================== *)
(** the raw effect of [hstore] on the table *)
Lemma hstore_h : forall X (d : DS) i kind (o' : zobj) n',
  dspecP (atG X d) (hstore (ptr:=bptr) i kind o' n') (stG X (fun d' => d_h d' = set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |})).
Proof. intros X d i kind o' n'. unfold hstore. eapply resG_stG; [apply modify_G; reflexivity| reflexivity]. Qed.

(* [comment removed for export] *)
Lemma armGH_hstore_relock : forall {B} (g : unit -> MDP B) X k (d0 : DS) H (i : N) kind (o o' : zobj) n n' Q,
  (i < 16)%N -> h_p (nthN i H h_empty) = Some o -> h_kind (nthN i H h_empty) = kind -> h_n (nthN i H h_empty) = n ->
  obj_blks (Some o') = obj_blks (Some o) -> lib_payload (Some o') = true -> OI_D o' -> 1 <= kind <= 64 -> 0 <= n' < 2^64 ->
  (forall H', nthN i H' h_empty = {| h_kind := kind; h_p := Some o'; h_n := n' |} -> armGH X k d0 H' (g tt) Q) ->
  armGH X k d0 H (bindD (hstore (ptr:=bptr) i kind o' n') g) Q.
Proof.
  intros B g X k d0 H i kind o o' n n' Q Hi Ho Hk Hn Hb Hl HOI Hkind Hn' Hg d M E. subst H.
  pose proof (vw_h_len _ (di_wf _ (proj1 M))) as Hlen.
  eapply bind_stG with (K := fun d' => MP k d0 d' /\ d_h d' = set_nthN i (d_h d) {| h_kind := kind; h_p := Some o'; h_n := n' |}).
  - eapply dspecP_post.
    + apply dspecP_conj; [| apply hstore_h].
      apply (hstore_mfZ X d i kind o o' n n'); try assumption; [| | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.ArmKitP.MP_pc; exact M| lia]; destruct M as (D & L & _); assumption.
    + intros [] d' s mo [[M1 HG] [E1 _]]. split; [split; [eapply MP_join0; [exact M| exact M1]| exact E1]| exact HG].
  - intros [] d2 [M2 E2]. apply (Hg (d_h d2)); [| exact M2| reflexivity].
    rewrite E2, nthN_nth, set_nthN_set_nth. apply nth_set_nth_same. rewrite Hlen. lia.
Qed.

(** [x <- ret a ;; g x] is [g a] (definitionally) *)
Lemma armGH_ret_bind : forall {A B} (a : A) (g : A -> MDP B) X k d0 H Q, armGH X k d0 H (g a) Q -> armGH X k d0 H (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) g) Q.
Proof. intros A B a g X k d0 H Q G d M E. apply (dspecP_extm (g a)); [intros d' s; reflexivity| exact (G d M E)]. Qed.
Lemma armG_ret_bind : forall {A B} (a : A) (g : A -> MDP B) X k d0 Q, armG X k d0 (g a) Q -> armG X k d0 (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.ret a) g) Q.
Proof. intros A B a g X k d0 Q G d M. apply (dspecP_extm (g a)); [intros d' s; reflexivity| exact (G d M)]. Qed.

(** the arena request as a frame-neutral atom (the arms only test its success) *)
Lemma dsl_zalloc_mfZ : forall X (d0 : DS) n, dinv d0 -> libinvZ d0 -> d_pc d0 <= d_fe d0 ->
  dspecP (atG X d0) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) (ST X 0 d0).
Proof.
  intros X d0 n Hd Hl Hpc. eapply dsl_zalloc_stG; [exact Hd|]. intros d' Hd' [->|[q ->]].
  - split; [exact Hd| split; [exact Hl| apply mf_refl; lia]].
  - split; [exact Hd'|]. split; [eapply (SpinePure.libinv_zalloc_push ZDUM zkillD_defP zkillD_infP libinvZ AMZ); exact Hl|].
    unfold zalloc_push. destruct d0; constructor; cbn in *; try reflexivity; try lia; [exists []; reflexivity| eexists [_]; reflexivity].
Qed.
Lemma armGH_zalloc : forall {B} (g : bool -> MDP B) X k (d0 : DS) H n Q,
  (forall ok, armGH X k d0 H (g ok) Q) -> armGH X k d0 H (bindD (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec.DslPrimD.dsl_zalloc raw_malloc Lz n) g) Q.
Proof. intros B g X k d0 H n Q Hg. apply armGH_step; [intros; apply dsl_zalloc_mfZ; assumption| apply HK_dsl_zalloc| exact Hg]. Qed.
