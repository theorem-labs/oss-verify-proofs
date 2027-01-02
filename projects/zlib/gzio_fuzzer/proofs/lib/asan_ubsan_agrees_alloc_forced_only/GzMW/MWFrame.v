(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWFrame — the allocator keeps the ghost (gzio model side, D)

    [GzInst.GzSt.lift] runs a [PState] action on [gs_p] and leaves the ghost (the fd table and file system) as it
    was.  So any fact [R] of the ghost alone ([ghost_only]) survives the gz layer's allocator: [mspec_lift_frame],
    [g_malloc_spec_R], [g_free_spec_R].  The write handle's file facts ([GzSt.wr_roomb], [GzM.MHandle.flen]) are such
    facts, which the model needs across gz_init's and gz_error's allocations. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section Frame.
Context {CE__ : Ceiling}.

(** A fact of the ghost alone: any [PState] keeps it. *)
Definition ghost_only (R : GSt -> Prop) : Prop := forall s p, R s -> R (set_p p s).

Lemma ghost_only_wr : forall fd n, ghost_only (fun s => wr_roomb s fd 0 = true /\ flen s fd = n).
Proof. intros fd n s p H. exact H. Qed.

Lemma mspec_lift_frame : forall {A} (c : M PState A) (P : assn GSt) (Q : A -> assn GSt) (R : GSt -> Prop),
  ghost_only R -> mspec P (lift c) Q -> mspec (fun s mo => P s mo /\ R s) (lift c) (fun a s mo => Q a s mo /\ R s).
Proof.
  intros A c P Q R HR H s mo [HP Hr]. specialize (H s mo HP). clear HP. unfold etwf, lift, ebind in *.
  revert mo H. generalize (c (gs_p s)) as t.
  induction t as [r|n k IH|k IH]; intros mo H; cbn in *.
  - destruct r as [|[a p]]; cbn in *; [exact H|]. split; [exact H | apply HR; exact Hr].
  - destruct H as [Hs Hk]. split; [exact Hs|]. intros rsp mo' evs Hst. apply IH. exact (Hk rsp mo' evs Hst).
  - intros bs. apply IH. exact (H bs).
Qed.

Lemma g_malloc_spec_R : forall X n (R : GSt -> Prop), ghost_only R -> 0 <= n ->
  mspec (fun s mo => own_g X s mo /\ R s) (g_malloc n)
        (fun r s mo => (match r with Some p => own_g (fst p :: X) s mo /\ n < 2 ^ 63 | None => own_g X s mo end)
                       /\ R s).
Proof.
  intros X n R HR Hn. unfold g_malloc.
  eapply mspec_bind; [exact (mspec_lift_frame _ _ _ R HR (g_raw_malloc_spec X n Hn))|].
  intros [b|]; cbv beta iota.
  - unfold pick_z.
    eapply mspec_bind with (Q1 := fun _ s mo => (own_g (b :: X) s mo /\ n < 2 ^ 63) /\ R s).
    + eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [H _]. exact H.
    + intros a. apply mspec_ret. intros s mo H. exact H.
  - apply mspec_ret. intros s mo H. exact H.
Qed.

Lemma g_free_spec_R : forall X p (R : GSt -> Prop), ghost_only R ->
  mspec (fun s mo => own_g (fst p :: X) s mo /\ R s) (g_free (Some p)) (fun _ s mo => own_g X s mo /\ R s).
Proof. intros X p R HR. unfold g_free. exact (mspec_lift_frame _ _ _ R HR (g_raw_free_spec X (fst p))). Qed.

(** A fact of the state carried through a spec that leaves the state alone. *)
Lemma mspec_frame_pick : forall (P : assn GSt) (R : GSt -> Prop) n,
  mspec (fun s mo => P s mo /\ R s) (mpick n) (fun bs s mo => (P s mo /\ length bs = Z.to_nat n) /\ R s).
Proof.
  intros P R n. eapply mspec_post; [apply mspec_pick|]. intros bs s mo [[HP Hr] Hl]. split; [split; assumption | exact Hr].
Qed.

End Frame.
