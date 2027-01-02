(* RELOCATED Src_zlib_checksum_fuzzer_dsl -> Src_zlib_checksum_fuzzer_dsl (cross-target law dp7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]


 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Prelim Monad PState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import DslMonad DslPrimD.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section MDP.
  Context {rc : runConstT} {T H : Type}.
  Variable segs : list Segment.
  #[local] Abbreviation DS0 := (dstate bptr T H).

  (** extend an [implM] post by silent machine steps (the machine runs a few instructions after the model's last action) *)
  Lemma implM_post_evt : forall {A} (c : Monad.M PState A) s Q Q' ms,
    implM segs c s Q ms -> (forall a s' ms', Q a s' ms' -> evt segs (Q' a s') ms') -> implM segs c s Q' ms.
  Proof.
    intros A c s Q Q' ms H0 K. unfold implM in *. revert ms H0. generalize (c s). intros t.
    induction t as [r|n k IH]; intros ms H0; cbn in *.
    - eapply evt_cut; [exact H0|]. intros ms' HQ. destruct r as [|[a s']]; cbn in *; [apply evt_done; exact I| apply K; exact HQ].
    - eapply evt_mono; [exact H0|]. intros ms1 [Hat Hk]. split; [exact Hat|]. intros rsp. apply IH. apply Hk.
  Qed.

  (** run a silent machine prefix inside an [implM] goal *)
  Lemma implM_prefix : forall {A} (c : Monad.M PState A) s Q ms,
    evt segs (fun ms' => implM segs c s Q ms') ms -> implM segs c s Q ms.
  Proof. intros A c s Q ms H0. eapply implM_evt; [exact H0|]. intros ms' H'; exact H'. Qed.

  (** [d0 <- getD ;; f d0] at [d] is [f d d] *)
  Lemma implM_getD : forall {A} (f : DS0 -> MD PState bptr T H A) d s Q ms,
    implM segs (f d d) s Q ms -> implM segs (bindD getD f d) s Q ms.
  Proof.
    intros A f d s Q ms H0. unfold bindD, getD.
    eapply implM_bind with (Q1 := fun a s' ms' => a = (d, d) /\ s' = s /\ ms' = ms).
    - apply implM_ret. apply evt_done. auto.
    - intros a s' ms' (-> & -> & ->). cbn [fst snd]. exact H0.
  Qed.

  (** [modify f ;;; ret b] at [d] *)
  Lemma implM_modify_ret : forall {B} (f : DS0 -> DS0) (b : B) d s (Q : B * DS0 -> PState -> machine_state -> Prop) ms,
    evt segs (Q (b, f d) s) ms -> implM segs (bindD (modify f) (fun _ => ret b) d) s Q ms.
  Proof.
    intros B f b d s Q ms H0. unfold modify, ret. eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = s /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). inversion E; subst. apply implMD_ret. exact H0.
  Qed.

  Lemma implMD_modify_bind : forall {B} (f : DS0 -> DS0) (k : unit -> MD PState bptr T H B) (d : DS0) st Q ms,
    implM segs (k tt (f d)) st Q ms -> implM segs (bindD (DslPrimD.modify f) k d) st Q ms.
  Proof.
    intros B f k d st Q ms H0. unfold DslPrimD.modify.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, f d) /\ s' = st /\ ms' = ms).
    - apply implMD_modify. apply evt_done. auto.
    - intros [] d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.

  Lemma implMD_put_bind : forall {B} (d' d : DS0) (k : unit -> MD PState bptr T H B) st Q ms,
    implM segs (k tt d') st Q ms -> implM segs (bindD (putD d') k d) st Q ms.
  Proof.
    intros B d' d k st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (tt, d') /\ s' = st /\ ms' = ms).
    - unfold putD. apply implM_ret. apply evt_done. auto.
    - intros [] d0 s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.

  Lemma implMD_pure_bind : forall {A B} (f : DS0 -> A * DS0) (k : A -> MD PState bptr T H B) (d : DS0) st Q ms,
    implM segs (k (fst (f d)) (snd (f d))) st Q ms -> implM segs (bindD (pureD f) k d) st Q ms.
  Proof.
    intros A B f k d st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = f d /\ s' = st /\ ms' = ms).
    - apply implMD_pure. destruct (f d). apply evt_done. auto.
    - intros a d' s' ms' (E & -> & ->). destruct (f d) as [a0 d0]. inversion E; subst. exact H0.
  Qed.

  (** [ret a] inside a bind: continue with the pure value *)
  Lemma implMD_ret_bind : forall {A B} (a : A) (k : A -> MD PState bptr T H B) (d : DS0) st Q ms,
    implM segs (k a d) st Q ms -> implM segs (bindD (ret a) k d) st Q ms.
  Proof.
    intros A B a k d st Q ms H0.
    eapply implMD_bind with (Q1 := fun p s' ms' => p = (a, d) /\ s' = st /\ ms' = ms).
    - apply implMD_ret. apply evt_done. auto.
    - intros a' d' s' ms' (E & -> & ->). inversion E; subst. exact H0.
  Qed.
End MDP.
