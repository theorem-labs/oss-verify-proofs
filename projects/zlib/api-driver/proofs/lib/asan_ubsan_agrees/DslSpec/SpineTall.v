(* [comment removed for export]







 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Specs Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import ITree Nodes Decode.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad MSafe MSafeP Stdio Malloc PState KEv ModelInv.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Keeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts DslLogic VmRep CapsD ArmSpec DslPrimDFacts DslRunDFacts SpinePure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require RefuseDFacts.   (*             patch 13x's serializer refusal *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Export DslZlibD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

#[local] Abbreviation DS := (dstate bptr zt zobj).
#[local] Abbreviation MDP := (DslMonad.MD PState bptr zt zobj).

(* ===================================================================== *)
(** ** The tall logic over [MD] *)
(* ===================================================================== *)
Definition tassn : Type := DS -> PState -> Prop.
Definition dspecT {A} (P : tassn) (m : MDP A) (Q : A -> tassn) : Prop :=
  forall d s, P d s -> tall (fun p => Q (fst (fst p)) (snd (fst p)) (snd p)) (m d s).

Definition atT (d0 : DS) : tassn := fun d _ => d = d0.
Definition resT {A} (a1 : A) (d1 : DS) : A -> tassn := fun a d _ => a = a1 /\ d = d1.
Definition stT {A} (K : DS -> Prop) : A -> tassn := fun _ d _ => K d.
Definition stTv {A} (K : A -> DS -> Prop) : A -> tassn := fun a d _ => K a d.

Lemma tall_true' : forall {R} (t : itree node (exc R)), tall (fun _ => True) t.
Proof. induction t as [[|r]|n k IH]; cbn; auto. Qed.

Lemma dspecT_post : forall {A} (m : MDP A) P (Q Q' : A -> tassn),
  dspecT P m Q -> (forall a d s, Q a d s -> Q' a d s) -> dspecT P m Q'.
Proof. intros A m P Q Q' Hm HQ d s HP. eapply tall_mono; [exact (Hm d s HP)|]. intros [[a d'] s'] H; cbn in *; auto. Qed.
Lemma dspecT_pre : forall {A} (m : MDP A) (P P' : tassn) (Q : A -> tassn),
  dspecT P m Q -> (forall d s, P' d s -> P d s) -> dspecT P' m Q.
Proof. intros A m P P' Q Hm HP d s H. apply Hm. apply HP. exact H. Qed.
Lemma dspecT_bind : forall {A B} (m : MDP A) (f : A -> MDP B) P (Q1 : A -> tassn) (Q : B -> tassn),
  dspecT P m Q1 -> (forall a, dspecT (Q1 a) (f a) Q) -> dspecT P (bindD m f) Q.
Proof.
  intros A B m f P Q1 Q Hm Hf d s HP. unfold bindD, Monad.mbind. eapply tall_ebind; [exact (Hm d s HP)|].
  intros [[a d'] s'] H1. cbn in H1 |- *. exact (Hf a d' s' H1).
Qed.
Lemma dspecT_pointwise : forall {A} (P : tassn) (m : MDP A) (Q : A -> tassn),
  (forall d s, P d s -> dspecT (fun d' s' => d' = d /\ s' = s) m Q) -> dspecT P m Q.
Proof. intros A P m Q H d s HP. apply (H d s HP). auto. Qed.

Lemma bind_T : forall {A B} (m : MDP A) (f : A -> MDP B) (P : tassn) (a1 : A) (d1 : DS) (Q : B -> tassn),
  dspecT P m (resT a1 d1) -> dspecT (atT d1) (f a1) Q -> dspecT P (bindD m f) Q.
Proof.
  intros A B m f P a1 d1 Q Hm Hf. eapply dspecT_bind; [exact Hm|]. intros a d s (-> & ->). apply Hf. reflexivity.
Qed.
Lemma conseq_T : forall {A} (m : MDP A) (d0 : DS) (a1 a2 : A) (d1 d2 : DS),
  dspecT (atT d0) m (resT a1 d1) -> a1 = a2 -> d1 = d2 -> dspecT (atT d0) m (resT a2 d2).
Proof. intros A m d0 a1 a2 d1 d2 Hm -> ->. exact Hm. Qed.
Lemma pure_T : forall {A} (f : DS -> A * DS) (d0 : DS), dspecT (atT d0) (pureD f) (resT (fst (f d0)) (snd (f d0))).
Proof. intros A f d0 d s ->. unfold pureD, Monad.mret. cbn -[fst snd]. unfold resT. destruct (f d0) as [a d1]. cbn. split; reflexivity. Qed.
Lemma modify_T : forall (f : DS -> DS) (d0 : DS), dspecT (atT d0) (modify f) (resT tt (f d0)).
Proof. intros f d0 d s ->. cbn -[resT]. split; reflexivity. Qed.
Lemma ret_T : forall {A} (a : A) (d0 : DS), dspecT (atT d0) (ret a) (resT a d0).
Proof. intros A a d0 d s ->. cbn -[resT]. split; reflexivity. Qed.
Lemma getD_T : forall (d0 : DS), dspecT (atT d0) getD (resT d0 d0).
Proof. intros d0 d s ->. cbn -[resT]. split; reflexivity. Qed.
Lemma put_T : forall (d0 d1 : DS), dspecT (atT d0) (putD d1) (resT tt d1).
Proof. intros d0 d1 d s ->. cbn -[resT]. split; reflexivity. Qed.
(** every effect-only action keeps the D-state, whatever the kernel answers *)
Lemma liftP_T : forall {A} (ma : Monad.M PState A) (d0 : DS), dspecT (atT d0) (liftP ma) (stTv (fun _ d => d = d0)).
Proof.
  intros A ma d0 d s ->. unfold liftP, Monad.mbind. eapply tall_ebind; [apply tall_true'|]. intros [a s'] _. cbn. reflexivity.
Qed.
Lemma emitD_T : forall (d0 : DS) bs, dspecT (atT d0) (emitD ps_so set_so_ps bs) (resT tt d0).
Proof. intros d0 bs. eapply dspecT_post; [apply liftP_T|]. intros [] d s ->. split; reflexivity. Qed.
Lemma unr_T : forall {A} (P : tassn) (Q : A -> tassn), dspecT P (unrD (A:=A)) Q.
Proof. intros A P Q d s _. exact I. Qed.

Lemma bind_stT : forall {A B} (m : MDP A) (f : A -> MDP B) (P : tassn) (K : DS -> Prop) (Q : B -> tassn),
  dspecT P m (stT K) -> (forall a d1, K d1 -> dspecT (atT d1) (f a) Q) -> dspecT P (bindD m f) Q.
Proof. intros A B m f P K Q Hm Hf. eapply dspecT_bind; [exact Hm|]. intros a d s HK. apply (Hf a d HK). reflexivity. Qed.
Lemma bind_stTv : forall {A B} (m : MDP A) (f : A -> MDP B) (P : tassn) (K : A -> DS -> Prop) (Q : B -> tassn),
  dspecT P m (stTv K) -> (forall a d1, K a d1 -> dspecT (atT d1) (f a) Q) -> dspecT P (bindD m f) Q.
Proof. intros A B m f P K Q Hm Hf. eapply dspecT_bind; [exact Hm|]. intros a d s HK. apply (Hf a d HK). reflexivity. Qed.
Lemma resT_stT : forall {A} (m : MDP A) P (a1 : A) (d1 : DS) (K : DS -> Prop),
  dspecT P m (resT a1 d1) -> K d1 -> dspecT P m (stT K).
Proof. intros A m P a1 d1 K Hm HK. eapply dspecT_post; [exact Hm|]. intros a d s (-> & ->). exact HK. Qed.
Lemma resT_stTv : forall {A} (m : MDP A) P (a1 : A) (d1 : DS) (K : A -> DS -> Prop),
  dspecT P m (resT a1 d1) -> K a1 d1 -> dspecT P m (stTv K).
Proof. intros A m P a1 d1 K Hm HK. eapply dspecT_post; [exact Hm|]. intros a d s (-> & ->). exact HK. Qed.
Lemma stT_weaken : forall {A} (m : MDP A) P (K K' : DS -> Prop),
  dspecT P m (stT K) -> (forall d, K d -> K' d) -> dspecT P m (stT (A:=A) K').
Proof. intros A m P K K' Hm HK. eapply dspecT_post; [exact Hm|]. intros a d s H. apply HK. exact H. Qed.
Lemma stTv_weaken : forall {A} (m : MDP A) P (K K' : A -> DS -> Prop),
  dspecT P m (stTv K) -> (forall a d, K a d -> K' a d) -> dspecT P m (stTv K').
Proof. intros A m P K K' Hm HK. eapply dspecT_post; [exact Hm|]. intros a d s H. apply HK. exact H. Qed.

Lemma mrep_aux_stT : forall {A} (f : N -> MDP A) (Inv : N -> DS -> Prop) k i acc (d0 : DS),
  (forall j d, (i <= j < i + N.of_nat k)%N -> Inv j d -> dspecT (atT d) (f j) (stT (Inv (N.succ j)))) ->
  Inv i d0 -> dspecT (atT d0) (mrep_aux k i f acc) (stT (Inv (i + N.of_nat k)%N)).
Proof.
  intros A f Inv k. induction k as [|k IH]; intros i acc d0 Hf H0; cbn [mrep_aux].
  - eapply resT_stT; [apply ret_T|]. rewrite N.add_0_r. exact H0.
  - eapply bind_stT; [apply Hf; [lia| exact H0]|]. intros y d1 H1.
    replace (i + N.of_nat (S k))%N with (N.succ i + N.of_nat k)%N by lia.
    apply IH; [| exact H1]. intros j d Hj. apply Hf. lia.
Qed.
Lemma mrep_stT : forall {A} (f : N -> MDP A) (Inv : N -> DS -> Prop) n (d0 : DS),
  (forall j d, (j < n)%N -> Inv j d -> dspecT (atT d) (f j) (stT (Inv (N.succ j)))) ->
  Inv 0%N d0 -> dspecT (atT d0) (mrep n f) (stT (Inv n)).
Proof.
  intros A f Inv n d0 Hf H0. unfold mrep. replace n with (0 + N.of_nat (N.to_nat n))%N at 2 by lia.
  apply mrep_aux_stT; [| exact H0]. intros j d Hj. apply Hf. lia.
Qed.

(** the bridge to the machine: a refinement of [m d] is strengthened by a tall fact about [m] at [d] *)
Lemma implMD_tall : forall segs {A} (m : MDP A) (d : DS) (s : PState) (K : A -> DS -> Prop)
    (Q : A * DS -> PState -> machine_state -> Prop) ms,
  implM segs (m d) s Q ms -> dspecT (atT d) m (stTv K) ->
  implM segs (m d) s (fun r s' ms' => Q r s' ms' /\ K (fst r) (snd r)) ms.
Proof.
  intros segs A m d s K Q ms Hm HT. unfold implM in *.
  eapply impl_epost_mono; [eapply impl_tall; [exact Hm| exact (HT d s eq_refl)]|].
  intros [[a d'] s'] ms' [HQ HK]. cbn in *. auto.
Qed.

Lemma implMD_tallR : forall segs {A} (m : MDP A) (d : DS) (s : PState) (a1 : A) (d1 : DS)
    (Q : A * DS -> PState -> machine_state -> Prop) ms,
  implM segs (m d) s Q ms -> dspecT (atT d) m (resT a1 d1) ->
  implM segs (m d) s (fun r s' ms' => Q r s' ms' /\ (fst r = a1 /\ snd r = d1)) ms.
Proof. intros segs A m d s a1 d1 Q ms Hm HT. apply (implMD_tall segs m d s (fun a d' => a = a1 /\ d' = d1) Q ms Hm). exact HT. Qed.

Lemma implMD_tallS : forall segs {A} (m : MDP A) (d : DS) (s : PState) (K : DS -> Prop)
    (Q : A * DS -> PState -> machine_state -> Prop) ms,
  implM segs (m d) s Q ms -> dspecT (atT d) m (stT K) ->
  implM segs (m d) s (fun r s' ms' => Q r s' ms' /\ K (snd r)) ms.
Proof. intros segs A m d s K Q ms Hm HT. apply (implMD_tall segs m d s (fun _ d' => K d') Q ms Hm). exact HT. Qed.

(* ===================================================================== *)
(* [comment removed for export] *)
(* ===================================================================== *)
Lemma dsl_vnote_v_T : forall L (d0 : DS) fold line,
  dspecT (atT d0) (dsl_vnote_v ps_so set_so_ps L fold line) (resT tt (vnote_upd L fold line d0)).
Proof.
  intros L d0 fold line. unfold dsl_vnote_v.
  eapply bind_T; [apply getD_T|].
  eapply bind_T; [apply modify_T|].
  unfold vnote_upd. destruct (d_terse d0) eqn:Et.
  - apply ret_T.
  - destruct (Z.of_N (DSL_OUT_MAX L) <? d_out_written d0 + zlength (note_clip L line)) eqn:Ec.
    + apply ret_T.
    + eapply bind_T; [apply modify_T|]. cbn [d_out_written d_out d_digest d_out_bytes sd_out_bytes sd_digest].
      eapply conseq_T; [apply emitD_T| reflexivity|]. destruct d0; reflexivity.
Qed.

Lemma dsl_zalloc_T : forall L (d0 : DS) n,
  dspecT (atT d0) (dsl_zalloc raw_malloc L n)
         (fun b d s => (b = false /\ zalloc_ok L n d0 = false /\ d = d0) \/ (b = true /\ zalloc_ok L n d0 = true /\ exists p, d = zalloc_push L n p d0)).
Proof.
  intros L d0 n. unfold dsl_zalloc, zalloc_ok.
  eapply bind_T; [apply getD_T|].
  destruct (DSL_BUF_MAX L <? n)%N eqn:E1.
  { eapply dspecT_post; [apply ret_T|]. intros b d s [-> ->]. left. auto. }
  destruct (DSL_LIVE_MAX L <? Z.to_N (d_live d0) + (DSL_ARENA_HDR L + n))%N eqn:E2.
  { eapply dspecT_post; [apply ret_T|]. intros b d s [-> ->]. left. auto. }
  eapply bind_stTv; [apply liftP_T|]. intros [p|] d1 ->.
  - eapply bind_T; [apply modify_T|]. eapply dspecT_post; [apply ret_T|]. intros b d s [-> ->]. right.
    split; [reflexivity|]. split; [reflexivity|]. exists p. reflexivity.
  - apply unr_T.
Qed.

(* ===================================================================== *)
(** ** VM steps as [vf] triples (cf. SpineFactsP) *)
(* ===================================================================== *)
#[local] Abbreviation VF k c f d0 := (stT (vf k c f d0)).

Lemma bind_vfT : forall {A B} (m : MDP A) (g : A -> MDP B) k1 c1 f1 k2 c2 f2 (d0 : DS),
  dspecT (atT d0) m (VF k1 c1 f1 d0) ->
  (forall a d1, vf k1 c1 f1 d0 d1 -> dspecT (atT d1) (g a) (VF k2 c2 f2 d1)) ->
  0 <= k1 -> 0 <= c1 -> 0 <= f1 ->
  dspecT (atT d0) (bindD m g) (VF (k1 + k2) (c1 + c2) (f1 + f2) d0).
Proof.
  intros A B m g k1 c1 f1 k2 c2 f2 d0 Hm Hg Hk Hc Hf. eapply bind_stT; [exact Hm|]. intros a d1 V1.
  eapply stT_weaken; [apply Hg; exact V1|]. intros d V2. eapply vf_trans; eauto.
Qed.
Lemma weaken_vfT : forall {A} (m : MDP A) k c f k' c' f' (d0 : DS),
  dspecT (atT d0) m (VF k c f d0) -> k <= k' -> c <= c' -> f <= f' -> dspecT (atT d0) m (VF k' c' f' d0).
Proof. intros A m k c f k' c' f' d0 Hm Hk Hc Hf. eapply stT_weaken; [exact Hm|]. intros d V. eapply vf_mono; eauto. Qed.
Lemma pure_vfT : forall {A} (g : DS -> A * DS) (d0 : DS), vf 0 0 0 d0 (snd (g d0)) -> dspecT (atT d0) (pureD g) (VF 0 0 0 d0).
Proof. intros A g d0 V. eapply resT_stT; [apply pure_T| exact V]. Qed.
Lemma same_vfT : forall {A} (m : MDP A) (a : A) (d0 : DS), dspecT (atT d0) m (resT a d0) -> dspecT (atT d0) m (VF 0 0 0 d0).
Proof. intros A m a d0 Hm. eapply resT_stT; [exact Hm| apply vf_refl; lia]. Qed.
Lemma ret_vfT : forall {A} (a : A) (d0 : DS), dspecT (atT d0) (ret a) (VF 0 0 0 d0).
Proof. intros A a d0. eapply same_vfT. apply ret_T. Qed.
Lemma getD_vfT : forall (d0 : DS), dspecT (atT d0) getD (VF 0 0 0 d0).
Proof. intros d0. eapply same_vfT. apply getD_T. Qed.

Ltac vfT_by_cases d0 := destruct d0; cbn; constructor; cbn; try reflexivity; try lia; try (exists []; reflexivity).

Lemma dsl_u8_vfT : forall (d0 : DS), dspecT (atT d0) (@dsl_u8 PState bptr zt zobj) (VF 0 0 0 d0).
Proof.
  intros d0. unfold dsl_u8. apply pure_vfT. cbn [snd].
  destruct (d_fe d0 <=? d_pc d0) eqn:E; [apply vf_refl; lia|]. apply Z.leb_gt in E. destruct d0; cbn in E |- *.
  constructor; cbn; try reflexivity; try lia. exists []; reflexivity.
Qed.

Ltac vatomT_basic :=
  idtac;
  lazymatch goal with
  | |- dspecT _ (pureD _) _ => fail
  | |- dspecT _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vfT
  | |- dspecT _ (ret _) _ => apply ret_vfT
  | |- dspecT _ (retD _) _ => apply ret_vfT
  | |- dspecT _ getD _ => apply getD_vfT
  end.
Ltac vchainT_with atom :=
  cbv beta;
  lazymatch goal with
  | |- dspecT _ (bindD _ _) _ => eapply bind_vfT; [ atom | intros; vchainT_with atom | lia | lia | lia ]
  | |- _ => atom
  end.
Ltac vsolveT_with atom := eapply weaken_vfT; [ vchainT_with atom | cbn; lia | cbn; lia | cbn; lia ].

Lemma dsl_u16_vfT : forall (d0 : DS), dspecT (atT d0) (@dsl_u16 PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold dsl_u16. vsolveT_with vatomT_basic. Qed.
Ltac vatomT2 := idtac; lazymatch goal with |- dspecT _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vfT | |- _ => vatomT_basic end.
Lemma dsl_u32_vfT : forall (d0 : DS), dspecT (atT d0) (@dsl_u32 PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold dsl_u32. vsolveT_with vatomT2. Qed.
Ltac vatomT3 := idtac; lazymatch goal with |- dspecT _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vfT | |- _ => vatomT2 end.
Lemma dsl_u64_vfT : forall (d0 : DS), dspecT (atT d0) (@dsl_u64 PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold dsl_u64. vsolveT_with vatomT3. Qed.
Lemma fr_avail_vfT : forall (d0 : DS), dspecT (atT d0) (@fr_avail PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold fr_avail. apply pure_vfT. cbn [snd]. apply vf_refl; lia. Qed.
Lemma handle_at_vfT : forall (d0 : DS) i, dspecT (atT d0) (@handle_at PState bptr zt zobj i) (VF 0 0 0 d0).
Proof. intros d0 i. unfold handle_at. apply pure_vfT. cbn [snd]. apply vf_refl; lia. Qed.
Lemma tget_vfT : forall (d0 : DS), dspecT (atT d0) (@tget PState bptr zt zobj) (VF 0 0 0 d0).
Proof. intros d0. unfold tget. apply pure_vfT. cbn [snd]. apply vf_refl; lia. Qed.
Lemma chk_enter_vfT : forall (d0 : DS), dspecT (atT d0) (@chk_enter PState bptr zt zobj) (VF 0 1 0 d0).
Proof. intros d0. unfold chk_enter. eapply resT_stT; [apply modify_T|]. vfT_by_cases d0. Qed.
Lemma chk_fail_vfT : forall (d0 : DS), dspecT (atT d0) (@chk_fail PState bptr zt zobj) (VF 0 0 1 d0).
Proof. intros d0. unfold chk_fail. eapply resT_stT; [apply modify_T|]. vfT_by_cases d0. Qed.
Lemma dsl_vnote_vfT : forall (d0 : DS) line, dspecT (atT d0) (dsl_vnote ps_so set_so_ps Lz line) (VF 1 0 0 d0).
Proof.
  intros d0 line. unfold dsl_vnote. eapply resT_stT; [apply dsl_vnote_v_T|]. apply vnote_upd_vf; [apply Lz_line_239| apply Lz_out_max].
Qed.
Lemma if_vfT : forall {A} (b : bool) (m1 m2 : MDP A) k1 c1 f1 k2 c2 f2 (d0 : DS) P,
  dspecT P m1 (VF k1 c1 f1 d0) -> dspecT P m2 (VF k2 c2 f2 d0) ->
  dspecT P (if b then m1 else m2) (VF (Z.max k1 k2) (Z.max c1 c2) (Z.max f1 f2) d0).
Proof.
  intros A b m1 m2 k1 c1 f1 k2 c2 f2 d0 P H1 H2. destruct b.
  - eapply stT_weaken; [exact H1|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
  - eapply stT_weaken; [exact H2|]. intros d V. eapply vf_mono; [exact V| lia| lia| lia].
Qed.

Section T.
  Variable zstepD : N -> MDP Z.
  Variable zkill_def : zstrm -> deflate_state -> MDP unit.
  Variable zkill_inf : zstrm -> inflate_state -> MDP unit.
  Variable zser_def : zt -> Z -> zstrm -> deflate_state -> list Z.
  Variable zser_inf : zt -> Z -> zstrm -> inflate_state -> list Z.
  #[local] Abbreviation TGT := (zlib_targetDP zstepD zkill_def zkill_inf zser_def zser_inf).

  Lemma z_serD_vfT : forall (d0 : DS) kind p n,
    dspecT (atT d0) (@z_serD PState bptr ps_so set_so_ps zser_def zser_inf kind p n) (VF 0 0 0 d0).
  Proof.
    intros d0 kind p n. unfold z_serD. destruct p as [[bs|bs|z ds|z st]|]; try apply ret_vfT.
    - destruct (dslp_win13 ds).   (*           , patch 13x: the refusal never returns *)
      { intros d s _. apply RefuseDFacts.refuseD_tall. }
      vsolveT_with ltac:(idtac; lazymatch goal with |- dspecT _ (@tget _ _ _ _) _ => apply tget_vfT | |- _ => vatomT_basic end).
    - vsolveT_with ltac:(idtac; lazymatch goal with |- dspecT _ (@tget _ _ _ _) _ => apply tget_vfT | |- _ => vatomT_basic end).
  Qed.

  Ltac vatomT_gen self :=
    idtac;
    lazymatch goal with
    | |- dspecT _ (@dsl_u8 _ _ _ _) _ => apply dsl_u8_vfT
    | |- dspecT _ (@dsl_u16 _ _ _ _) _ => apply dsl_u16_vfT
    | |- dspecT _ (@dsl_u32 _ _ _ _) _ => apply dsl_u32_vfT
    | |- dspecT _ (@dsl_u64 _ _ _ _) _ => apply dsl_u64_vfT
    | |- dspecT _ (@fr_avail _ _ _ _) _ => apply fr_avail_vfT
    | |- dspecT _ (@handle_at _ _ _ _ _) _ => apply handle_at_vfT
    | |- dspecT _ (@tget _ _ _ _) _ => apply tget_vfT
    | |- dspecT _ (@chk_enter _ _ _ _) _ => apply chk_enter_vfT
    | |- dspecT _ (@chk_fail _ _ _ _) _ => apply chk_fail_vfT
    | |- dspecT _ (dsl_vnote _ _ _ _) _ => apply dsl_vnote_vfT
    | |- dspecT _ (@z_serD _ _ _ _ _ _ _ _ _) _ => apply z_serD_vfT
    | |- dspecT _ (ret _) _ => apply ret_vfT
    | |- dspecT _ (retD _) _ => apply ret_vfT
    | |- dspecT _ getD _ => apply getD_vfT
    | |- dspecT _ (if _ then _ else _) _ => eapply if_vfT; [vchainT_with self | vchainT_with self]
    | |- dspecT _ (match ?x with _ => _ end) _ => destruct x; vchainT_with self
    end.
  Ltac vatomT := idtac; vatomT_gen vatomT.
  Ltac vsolveT := vsolveT_with vatomT.

  Lemma vop_checkD_vfT : forall (d0 : DS) sub, dspecT (atT d0) (vop_checkD ps_so set_so_ps TGT sub) (VF 1 0 0 d0).
  Proof. intros d0 sub. unfold vop_checkD. cbn [dtD_serialize zlib_targetDP zlib_targetD dtD_limits]. vsolveT. Qed.

  Lemma snap_slotD_vfT : forall (d0 : DS) i, dspecT (atT d0) (snap_slotD ps_so set_so_ps TGT i) (VF 1 0 0 d0).
  Proof. intros d0 i. unfold snap_slotD. cbn [dtD_serialize zlib_targetDP zlib_targetD dtD_limits]. vsolveT. Qed.

  Lemma snap_slots_vfT : forall (d0 : DS), dspecT (atT d0) (mrep 16 (snap_slotD ps_so set_so_ps TGT)) (VF 16 0 0 d0).
  Proof.
    intros d0. eapply stT_weaken.
    - apply (mrep_stT _ (fun j d => vf (Z.of_N j) 0 0 d0 d)); [| apply vf_refl; lia].
      intros j d Hj Vj. eapply stT_weaken; [apply snap_slotD_vfT|]. intros d' V'.
      replace (Z.of_N (N.succ j)) with (Z.of_N j + 1) by lia. replace 0 with (0 + 0) by lia. eapply vf_trans; [exact Vj| exact V'| lia| lia| lia].
    - intros d V. exact V.
  Qed.

  Ltac vatomT_snap := idtac; lazymatch goal with |- dspecT _ (mrep _ _) _ => apply snap_slots_vfT | |- _ => vatomT_gen vatomT_snap end.
  Lemma dsl_snapD_vfT : forall (d0 : DS), dspecT (atT d0) (dsl_snapD ps_so set_so_ps TGT) (VF 17 0 0 d0).
  Proof. intros d0. unfold dsl_snapD. cbn [dtD_limits zlib_targetDP zlib_targetD]. vsolveT_with vatomT_snap. Qed.

  Ltac vatomT_vop := idtac; lazymatch goal with
                     | |- dspecT _ (dsl_snapD _ _ _) _ => apply dsl_snapD_vfT
                     | |- dspecT _ (vop_checkD _ _ _ _) _ => apply vop_checkD_vfT
                     | |- _ => vatomT_gen vatomT_vop end.
  (** THE tall fact of a VM frame: at most 17 lines, 1 check, 1 failure; cursor within the frame; VM-private fields kept *)
  Theorem dsl_vopD_vfT : forall (d0 : DS), dspecT (atT d0) (dsl_vopD ps_so set_so_ps TGT) (VF 17 1 1 d0).
  Proof. intros d0. unfold dsl_vopD. cbn [dtD_limits zlib_targetDP zlib_targetD]. vsolveT_with vatomT_vop. Qed.

  (** the summary: arena := [], live := 0, the line consed (and emitted) *)
  Lemma summaryD_T : forall (d0 : DS) rep,
    dspecT (atT d0) (summaryD ps_so set_so_ps TGT rep) (resT tt (summary_state zstepD zkill_def zkill_inf zser_def zser_inf rep d0)).
  Proof.
    intros d0 rep. unfold summaryD, summary_state.
    eapply bind_T; [apply modify_T|]. eapply bind_T; [apply getD_T|]. unfold emit_raw.
    eapply bind_T; [apply modify_T|]. eapply conseq_T; [apply emitD_T| reflexivity| reflexivity].
  Qed.

  (** what the VM's own post-loop code keeps: everything the glue's bookkeeping reads later *)
  Record ukeep (d0 d' : DS) : Prop := mkUkeep {
    uk_alloc_n : d_alloc_n d' = d_alloc_n d0;  uk_arena : d_arena d' = d_arena d0;  uk_blocks : d_blocks d' = d_blocks d0;
    uk_h : d_h d' = d_h d0;  uk_t : d_t d' = d_t d0;  uk_prog : d_prog d' = d_prog d0;  uk_cfg : d_cfg d' = d_cfg d0;
    uk_repeats : d_repeats d' = d_repeats d0;  uk_terse : d_terse d' = d_terse d0;  uk_step_max : d_step_max d' = d_step_max d0;
    uk_sched32 : d_sched32 d' = d_sched32 d0;  uk_live : d_live d' = d_live d0 }.
  Lemma ukeep_refl : forall d, ukeep d d.  Proof. intros d. constructor; reflexivity. Qed.

  #[local] Abbreviation libT := (fun _ : DS => True).

  (** the unreached walk: the pure walk then at most one line *)
  Theorem dsl_unreachedD_T : forall nb (d0 : DS), LI libT nb d0 -> loop_live d0 = false ->
    dspecT (atT d0) (dsl_unreachedD ps_so set_so_ps TGT) (stT (fun d' => dinv d' /\ ukeep d0 d')).
  Proof.
    intros nb d0 HLI Hdead. destruct HLI as [Hd Hl Hnb Hsm Han Hob Hnc Hnf]. pose proof (di_wf _ Hd) as W.
    unfold dsl_unreachedD. cbn [dtD_limits zlib_targetDP zlib_targetD].
    eapply bind_T; [apply getD_T|].
    destruct (Z.leb_spec (zlength (d_prog d0)) (d_pc d0)) as [Hge|Hlt].
    - eapply resT_stT; [apply ret_T|]. split; [exact Hd| apply ukeep_refl].
    - pose proof (vw_cur _ W) as Hcur. pose proof (vw_prog _ W) as HB.
      destruct (uloop_fun_total (length (d_prog d0)) 0 d0 HB ltac:(lia) ltac:(unfold zlength; lia)) as [[n d1] E1].
      pose proof (uloop_fun_frame _ _ _ _ _ HB ltac:(lia) E1) as ([Ueq Upc Ucur] & Un & Uend).
      assert (Hc1 : 0 <= d_op_off d1 <= d_pc d1 /\ d_pc d1 <= d_fe d1 <= zlength (d_prog d0)).
      { destruct Ucur as [E|C]; [rewrite E; lia| lia]. }
      eapply bind_T.
      { intros d s ->. rewrite unreached_loopD_eq, E1. cbn -[resT]. split; reflexivity. }
      destruct (Z.eqb_spec n 0) as [->|Hn].
      + eapply resT_stT; [apply ret_T|]. rewrite Ueq. split; [| constructor; reflexivity].
        destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; try lia.
      + set (g := fun d : DS => sd_failed (sd_n_fail (sd_n_chk d (d_n_chk d + n)) (d_n_fail d + n)) true).
        assert (Hd2 : dinv (g d1)).
        { subst g. rewrite Ueq. pose proof (vw_prog_len _ W). pose proof (vw_budget _ W).
          destruct Hd as [W' L A H00]. destruct W'; constructor; [constructor| | | | |]; cbn in *; try assumption; unfold zlength in *; try lia. }
        eapply bind_T; [apply (modify_T g)|].
        eapply bind_T; [apply getD_T|].
        eapply resT_stT; [apply dsl_vnote_v_T|].
        match goal with |- context [vnote_upd Lz false ?l (g d1)] => pose proof (vnote_upd_vf Lz l (g d1) Lz_line_239 Lz_out_max) as V end.
        split.
        * eapply (dinv_vf 1 0 0 (g d1)); [exact Hd2| exact V| lia| lia| lia| | |];
            subst g; rewrite Ueq; cbn; pose proof (vw_prog_len _ W); pose proof (vw_budget _ W); unfold FRAME_OUT, zlength in *; lia.
        * destruct V. subst g. rewrite Ueq in *. cbn in *. constructor; cbn; congruence.
  Qed.

  (** the repeat prologue: what [rinitD]'s result satisfies (SpinePure.rinit_post at the trivial library invariant) plus which
      fields carry over from the previous repeat *)
  Theorem rinitD_T : forall nb (d0 : DS) config payload repeats terse step_max,
    inputs_ok config payload -> 1 <= repeats <= 4 -> step_max_ok step_max ->
    ginv libT nb d0 -> d_arena d0 = [] -> d_blocks d0 = [] ->
    dspecT (atT d0) (rinitD TGT config payload repeats terse step_max)
           (stT (fun d' => rinit_post libT (d_alloc_n d0) config payload repeats terse step_max d'
                           /\ d_pc d' = 0 /\ d_sched32 d' = d_sched32 d0 /\ d_blocks d' = d_blocks d0 /\ d_out_written d' = 0 /\ d_failed d' = false
                           /\ d_saw_liberr d' = false /\ slots_empty d'
                           /\ (zt_heads (d_t d') = [] /\ zt_ibufs (d_t d') = [] /\ zt_ihdr (d_t d') = 0 /\ 1 <= zt_next_hid (d_t d'))   (* next id: LibRepU revision 3 (          ) *)
                           /\ (zt_in_ok (d_t d') = true /\ zt_out_ok (d_t d') = true /\ zt_dict_ok (d_t d') = true /\ zt_win_ok (d_t d') = true)
                           /\ (exists ar, d_arena d' = ar /\ (length ar <= 4)%nat)
                           /\ zt_win (d_t d') = arr_make (Z.of_N SC_WIN) 0)).   (* last conjunct added            for the revised lr_begin *)
  Proof.
    intros nb d0 config payload repeats terse step_max IO Hr Hs G Har Hbl0. unfold step_max_ok in Hs. unfold rinitD.
    eapply bind_T; [apply getD_T|].
    cbn [dtD_begin dtD_limits zlib_targetDP zlib_targetD].
    set (d1 := fresh_dstate _ config payload repeats terse step_max (d_out d0) (d_sched32 d0) (d_alloc_n d0) (d_arena_calls d0) (d_blocks d0) (d_t d0)).
    assert (Hd1 : dinv d1) by (subst d1; eapply (dinv_fresh zstepD zkill_def zkill_inf zser_def zser_inf); eauto).  (* Hbl0 by eauto *)
    eapply bind_T; [apply put_T|].
    unfold z_beginD.
    set (Q := fun (k : nat) (d : DS) => d_budget d = 0 /\ d_step_max d = step_max /\ d_prog d = payload /\ d_cfg d = config /\ d_repeats d = repeats
                          /\ d_terse d = terse /\ d_alloc_n d = d_alloc_n d0 /\ d_out_bytes d = 0 /\ d_n_chk d = 0 /\ d_n_fail d = 0 /\ d_pc d = 0
                          /\ slots_empty d /\ d_sched32 d = d_sched32 d0 /\ d_blocks d = d_blocks d0 /\ d_out_written d = 0 /\ d_failed d = false
                          /\ d_saw_liberr d = false /\ exists ar, d_arena d = ar /\ (length ar <= k)%nat).
    assert (HQ1 : Q 0%nat d1).
    { subst Q d1. cbv beta. repeat (split; [reflexivity|]). exists []. split; reflexivity. }
    assert (QZ : forall k d n p, Q k d -> Q (S k) (zalloc_push Lz n p d)).
    { intros k d n p. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QE & Q12 & Q13 & Q14 & Q15 & Q16 & (ar & Ear & Lar)).
      unfold zalloc_push, slots_empty in *. destruct d; cbn -[Z.add Z.of_N N.add N.succ] in *.
      repeat (split; [assumption|]). exists ((p, Z.of_N (DSL_ARENA_HDR Lz + n)) :: ar). subst. split; [reflexivity| cbn; lia]. }
    assert (QT : forall k d t, Q k d -> Q k (sd_t d t)).
    { intros k d t. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QE & Q12 & Q13 & Q14 & Q15 & Q16 & Har').
      unfold slots_empty in *. destruct d; cbn in *. repeat (split; [assumption|]). exact Har'. }
    assert (QW : forall k k' d, Q k d -> (k <= k')%nat -> Q k' d).
    { intros k k' d. subst Q. cbv beta. intros (Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & QE & Q12 & Q13 & Q14 & Q15 & Q16 & (ar & Ear & Lar)) Hk.
      repeat (split; [assumption|]). exists ar. split; [assumption| lia]. }
    (* every one of the four grants succeeds (live = 0, 8208, 24608, 57392 < the caps): the exact state is kept *)
    assert (STEP : forall k (d : DS) n, dinv d -> Q k d -> zalloc_ok Lz n d = true ->
      dspecT (atT d) (dsl_zalloc raw_malloc Lz n) (stTv (fun b d' => b = true /\ exists p, d' = zalloc_push Lz n p d))).
    { intros k d n Hd HQ Hok. eapply dspecT_post; [apply dsl_zalloc_T|].
      intros b d' s [(-> & Hok' & ->)|(-> & _ & p & ->)]; [rewrite Hok in Hok'; discriminate|]. split; [reflexivity| exists p; reflexivity]. }
    eapply bind_stTv; [apply (STEP 0%nat); [exact Hd1| exact HQ1| subst d1; reflexivity]|]. intros a d2 (-> & p1 & ->).
    pose proof (dinv_zalloc_push _ SC_IN p1 Hd1 ltac:(subst d1; reflexivity)) as Hd2. pose proof (QZ _ _ SC_IN p1 HQ1) as HQ2.
    eapply bind_stTv; [apply (STEP 1%nat); [exact Hd2| exact HQ2| subst d1; reflexivity]|]. intros b d3 (-> & p2 & ->).
    pose proof (dinv_zalloc_push _ SC_OUT p2 Hd2 ltac:(subst d1; reflexivity)) as Hd3. pose proof (QZ _ _ SC_OUT p2 HQ2) as HQ3.
    eapply bind_stTv; [apply (STEP 2%nat); [exact Hd3| exact HQ3| subst d1; reflexivity]|]. intros c d4 (-> & p3 & ->).
    pose proof (dinv_zalloc_push _ SC_DICT p3 Hd3 ltac:(subst d1; reflexivity)) as Hd4. pose proof (QZ _ _ SC_DICT p3 HQ3) as HQ4.
    eapply bind_stTv; [apply (STEP 3%nat); [exact Hd4| exact HQ4| subst d1; reflexivity]|]. intros w d5 (-> & p4 & ->).
    pose proof (dinv_zalloc_push _ SC_WIN p4 Hd4 ltac:(subst d1; reflexivity)) as Hd5. pose proof (QZ _ _ SC_WIN p4 HQ4) as HQ5.
    set (d5 := zalloc_push Lz SC_WIN p4 _) in *.
    unfold tput. eapply resT_stT; [apply modify_T|].
    match goal with |- _ (sd_t d5 ?t) /\ _ => pose proof (QT _ d5 t HQ5) as HQ6; set (d6 := sd_t d5 t) in * end.
    assert (Hd6 : dinv d6) by (subst d6; destruct Hd5 as [W L A H00 HBY HID]; destruct W; constructor; [constructor| | | | |]; cbn; assumption).
    assert (HT6 : (zt_heads (d_t d6) = [] /\ zt_ibufs (d_t d6) = [] /\ zt_ihdr (d_t d6) = 0 /\ 1 <= zt_next_hid (d_t d6))
                  /\ (zt_in_ok (d_t d6) = true /\ zt_out_ok (d_t d6) = true /\ zt_dict_ok (d_t d6) = true /\ zt_win_ok (d_t d6) = true))
      by (subst d6; cbn; repeat split; try reflexivity; lia).
    assert (HW6 : zt_win (d_t d6) = arr_make (Z.of_N SC_WIN) 0) by (subst d6; reflexivity).
    clearbody d6. subst Q. cbv beta in HQ6. destruct HQ6 as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8 & E9 & E10 & E11 & HE6 & E12 & E13 & E14 & E15 & E16 & E17).
    destruct G as [GL GH GS GA GNB].
    destruct HT6 as [HT6a HT6b].
    split; [| split; [exact E11|]; repeat (split; [assumption|]); exact HW6].
    unfold rinit_post. rewrite E1, E2, E3, E4, E5, E6.
    split; [| repeat apply conj; try reflexivity].
    - constructor; try assumption; try exact I; rewrite ?E1, ?E2, ?E7, ?E8, ?E9, ?E10; unfold ARM_TICKS_MAX, FRAME_OUT, NB_MAX in *; try lia.
    - unfold loop_live. rewrite E11, E3, E1, E2. reflexivity.
  Qed.
End T.
