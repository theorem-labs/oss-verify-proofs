(** * MgP.MgKI — the invariant S3's callees keep, for S3 at an instance of the TD record (lps #2049), NEW

    S3 (Mg3.MgS3T and the texts it uses) is stated over any TD record [T].  At the instance the callee facts need two
    things S3 does not carry: the fd table's shape (for the free lowest fd the #2049 hub asks of every open) and the
    file system's [Mg3.MgKpFs.KpFs] (for the walks of IN_NAME and OUT_NAME).  [kinst KI T] carries them in every pre
    and post, so each callee fact at the instance is the fact at [T] plus a SALL fact that keeps [KI]:
    - [JF s]: every live fd is lps's starting one ([GzM.MDriver.md_fds0], the three channels) or holds a file;
      [KI s] = [JF s] /\ [KpFs (gs_fs s)] /\ the file system sorted ([Fs.fs_sorted], Fs.wf_fs's first conjunct).
    - [free_of_nolive_but] / [free_of_nolive]: with [JF] and no live fd but [k0] holding a file, open's lowest free
      fd is free ([alloc_free2]).
    - [write_ghost_KI], [close_ghost_KI]: the ghost's write (the fd keeps its inode, the inode's bytes change) and
      close keep [KI].
    - [kinst], [kinst_in], [kinst_inK]: the record with [Kp] in every pre and post (MgP.MgKInv's KInst section, word
      for word), and the two ways in: a callee fact at [T] (unconditional, or under [Kp] of the start state) with a
      SALL fact that keeps [Kp].
    No Axiom, no Admitted. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF WalkDevKeep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgS3TD MgS3U MgKpFs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require TdOpen.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** ** The invariant *)

Definition JF (s : GSt) : Prop :=
  forall k e, fd_lookup (gs_fds s) k = Some e ->
    fd_lookup MDriver.md_fds0 k = Some e \/ exists i, entry_ino e = Some i.

Definition KI (s : GSt) : Prop := JF s /\ KpFs (gs_fs s) /\ fs_sorted (gs_fs s) = true.

Lemma md0_ino : forall k e, fd_lookup MDriver.md_fds0 k = Some e -> entry_ino e = None.
Proof.
  intros k e. unfold MDriver.md_fds0. cbn [fd_lookup].
  destruct (bv_eqb (wz 0) k); [intros H; injection H as <-; reflexivity|].
  destruct (bv_eqb (wz 1) k); [intros H; injection H as <-; reflexivity|].
  destruct (bv_eqb (wz 2) k); [intros H; injection H as <-; reflexivity|].
  intros H. discriminate H.
Qed.

Lemma md0_key : forall k e, fd_lookup MDriver.md_fds0 k = Some e -> bv_unsigned k < 3.
Proof.
  intros k e. unfold MDriver.md_fds0. cbn [fd_lookup].
  destruct (bv_eqb (wz 0) k) eqn:E0; [intros _; apply bv_eqb_eq in E0; subst k; rewrite unsigned_lit by lia; lia|].
  destruct (bv_eqb (wz 1) k) eqn:E1; [intros _; apply bv_eqb_eq in E1; subst k; rewrite unsigned_lit by lia; lia|].
  destruct (bv_eqb (wz 2) k) eqn:E2; [intros _; apply bv_eqb_eq in E2; subst k; rewrite unsigned_lit by lia; lia|].
  intros H. discriminate H.
Qed.

Lemma JF_md0 : forall s, (forall k, fd_lookup (gs_fds s) k = fd_lookup MDriver.md_fds0 k) -> JF s.
Proof. intros s H k e E. left. rewrite <- H. exact E. Qed.

Lemma nolive_md0 : forall s p, (forall k, fd_lookup (gs_fds s) k = fd_lookup MDriver.md_fds0 k) -> nolive s p.
Proof. intros s p H k e E. rewrite H in E. apply fe_names_none. exact (md0_ino _ _ E). Qed.

(** One fd changed, to an entry that holds a file or to the one it had. *)
Lemma JF_frame : forall s s' kf, JF s ->
  (forall k, k <> kf -> fd_lookup (gs_fds s') k = fd_lookup (gs_fds s) k) ->
  (forall e, fd_lookup (gs_fds s') kf = Some e -> fd_lookup (gs_fds s) kf = Some e \/ exists i, entry_ino e = Some i) ->
  JF s'.
Proof.
  intros s s' kf H Hk Hf k e E. destruct (bv_eqb k kf) eqn:Ek.
  - apply bv_eqb_eq in Ek. subst k. destruct (Hf e E) as [E0 | Hn]; [exact (H kf e E0)| right; exact Hn].
  - apply bv_neq_of in Ek. rewrite (Hk k Ek) in E. exact (H k e E).
Qed.

(** ** The free lowest fd *)

(** Open's lowest free fd, with every live fd below 3 or [kg] (MgP.MgKInv's [alloc_free2], word for word). *)
Lemma alloc_free2 : forall fds kg, (forall k e, fd_lookup fds k = Some e -> bv_unsigned k < 3 \/ k = kg) ->
  fd_lookup fds (alloc_fd fds) = None.
Proof.
  intros fds kg H. unfold alloc_fd.
  rewrite TdOpen.alloc_aux_S. destruct (fd_lookup fds (wz 0)) eqn:E0; [| exact E0].
  replace (wz 0 + Z_to_bv 64 1)%bv with (wz 1) by (apply bv_eq; reflexivity).
  rewrite TdOpen.alloc_aux_S. destruct (fd_lookup fds (wz 1)) eqn:E1; [| exact E1].
  replace (wz 1 + Z_to_bv 64 1)%bv with (wz 2) by (apply bv_eq; reflexivity).
  rewrite TdOpen.alloc_aux_S. destruct (fd_lookup fds (wz 2)) eqn:E2; [| exact E2].
  replace (wz 2 + Z_to_bv 64 1)%bv with (wz 3) by (apply bv_eq; reflexivity).
  rewrite TdOpen.alloc_aux_S. destruct (fd_lookup fds (wz 3)) eqn:E3; [| exact E3].
  replace (wz 3 + Z_to_bv 64 1)%bv with (wz 4) by (apply bv_eq; reflexivity).
  rewrite TdOpen.alloc_aux_S. destruct (fd_lookup fds (wz 4)) eqn:E4; [| exact E4].
  exfalso.
  destruct (H _ _ E3) as [L3 | K3]; [rewrite unsigned_lit in L3 by lia; lia|].
  destruct (H _ _ E4) as [L4 | K4]; [rewrite unsigned_lit in L4 by lia; lia|].
  rewrite <- K4 in K3. apply (f_equal (@bv_unsigned 64)) in K3. rewrite !unsigned_lit in K3 by lia. lia.
Qed.

Lemma free_of_nolive_but : forall s k0 p, JF s -> nolive_but k0 s p ->
  fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None.
Proof.
  intros s k0 p HJ HN. apply (alloc_free2 _ k0). intros k e E.
  destruct (HJ k e E) as [E0 | (i & Ei)]; [left; exact (md0_key _ _ E0)|].
  destruct (bv_eqb k k0) eqn:Ek; [right; apply bv_eqb_eq; exact Ek|].
  apply bv_neq_of in Ek. pose proof (HN k e Ek E) as F. apply fe_names_false in F. rewrite Ei in F. discriminate F.
Qed.

Lemma free_of_nolive : forall s p, JF s -> nolive s p -> fd_lookup (gs_fds s) (alloc_fd (gs_fds s)) = None.
Proof. intros s p HJ HN. apply (free_of_nolive_but s (wz 0) p HJ). intros k e _ E. exact (HN k e E). Qed.

(** ** The ghost's write and close keep [KI] *)

Lemma write_ghost_KI : forall s fd bs, KI s -> KI (write_ghost fd bs s).
Proof.
  intros s fd bs HK. pose proof HK as (HJ & HP & HS). unfold write_ghost. cbv zeta.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [e|] eqn:E; [| exact HK].
  destruct e; cbv iota;
    lazymatch goal with
    | |- KI (set_ghost _ _ _) => idtac
    | |- _ => exact HK
    end.
  all: split; [| split; cbn [gs_fs gs_fds set_ghost]; [apply KpFs_data; exact HP| rewrite fs_sorted_keep_set_ino_data; exact HS]].
  all: apply (JF_frame s _ (wz fd) HJ); cbn [gs_fds set_ghost];
       [ intros k Hk; rewrite fd_lookup_insert; destruct (bv_eqb (wz fd) k) eqn:Eb;
         [apply bv_eqb_eq in Eb; congruence| reflexivity]
       | intros e' E'; rewrite fd_lookup_insert, bv_eqb_refl in E'; injection E' as <-; right; eexists; reflexivity ].
Qed.

Lemma close_ghost_KI : forall k s, KI s -> KI (close_ghost k s).
Proof.
  intros k s (HJ & HP & HS). split; [| split; [exact HP| exact HS]].
  intros k' e E. unfold close_ghost in E. cbn [gs_fds set_ghost] in E. rewrite fd_lookup_remove in E.
  destruct (bv_eqb (wz k) k'); [discriminate E| exact (HJ k' e E)].
Qed.

(** ** [Kp] in every pre and post (MgP.MgKInv's KInst section, word for word, and [kinst_inK]) *)

Section KInst.
Variable Kp : GSt -> Prop.
Variable T : TDOI.

Definition ktdo {A : Type} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop) : Prop :=
  tdo T O (fun s => Inv s /\ Kp s) m O' (fun a s => P a s /\ Kp s).

Lemma ktdo_ret : forall {A} (O : list bptr) (Inv : GSt -> Prop) (a : A) (P : A -> GSt -> Prop),
  (forall s, Inv s -> P a s) -> ktdo O Inv (mret a) (fun _ => O) P.
Proof. intros A O Inv a P H. unfold ktdo. apply (tdo_ret T). intros s [H1 H2]. exact (conj (H s H1) H2). Qed.

Lemma ktdo_bind : forall {A B} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (k : A -> M GSt B)
    (O1 : A -> list bptr) (Q : A -> GSt -> Prop) (O2 : B -> list bptr) (P : B -> GSt -> Prop),
  ktdo O Inv m O1 Q -> (forall a, ktdo (O1 a) (Q a) (k a) O2 P) -> ktdo O Inv (mbind m k) O2 P.
Proof. intros A B O Inv m k O1 Q O2 P Hm Hk. exact (tdo_bind T _ _ _ _ _ _ _ _ Hm Hk). Qed.

Lemma ktdo_conseq : forall {A} (O : list bptr) (Inv Inv' : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P P' : A -> GSt -> Prop),
  (forall s, Inv' s -> Inv s) -> ktdo O Inv m O' P -> (forall a s, P a s -> P' a s) -> ktdo O Inv' m O' P'.
Proof.
  intros A O Inv Inv' m O' P P' HI Hm HP. unfold ktdo in *.
  eapply (tdo_conseq T); [| exact Hm |].
  - intros s [H1 H2]. exact (conj (HI s H1) H2).
  - intros a s [H1 H2]. exact (conj (HP a s H1) H2).
Qed.

Lemma ktdo_ex : forall {A Y} (O : list bptr) (Inv : Y -> GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall x, ktdo O (Inv x) m O' P) -> ktdo O (fun s => exists x, Inv x s) m O' P.
Proof.
  intros A Y O Inv m O' P H. unfold ktdo in *.
  pose proof (tdo_ex T O (fun x s => Inv x s /\ Kp s) m O' (fun a s => P a s /\ Kp s) H) as H2.
  eapply (tdo_conseq T); [| exact H2 |].
  - intros s [[x H1] H3]. exists x. exact (conj H1 H3).
  - intros a s Hs. exact Hs.
Qed.

Lemma ktdo_sall : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P P' : A -> GSt -> Prop),
  ktdo O Inv m O' P -> SALL Inv m P' -> ktdo O Inv m O' (fun a s => P a s /\ P' a s).
Proof.
  intros A O Inv m O' P P' Hm HS. unfold ktdo in *.
  assert (HS' : SALL (fun s => Inv s /\ Kp s) m P') by (apply (SALL_pre Inv); [intros s [H _]; exact H| exact HS]).
  pose proof (tdo_sall T _ _ _ _ _ P' Hm HS') as H2.
  eapply (tdo_conseq T); [| exact H2 |].
  - intros s H. exact H.
  - intros a s [[H1 H3] H4]. exact (conj (conj H1 H4) H3).
Qed.

Lemma ktdo_frame : forall {A} (O X : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  ktdo O Inv m O' P -> ktdo (O ++ X) Inv m (fun a => O' a ++ X) P.
Proof. intros A O X Inv m O' P H. exact (tdo_frame T _ X _ _ _ _ H). Qed.

Lemma ktdo_perm : forall {A} (O1 O2 : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  Permutation O1 O2 -> ktdo O1 Inv m O' P -> ktdo O2 Inv m O' P.
Proof. intros A O1 O2 Inv m O' P HP H. exact (tdo_perm T _ _ _ _ _ _ HP H). Qed.

Lemma ktdo_weak : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O1 O2 : A -> list bptr)
    (P : A -> GSt -> Prop),
  (forall a s, P a s -> exists Y, Permutation (O1 a) (O2 a ++ Y)) -> ktdo O Inv m O1 P -> ktdo O Inv m O2 P.
Proof.
  intros A O Inv m O1 O2 P HW H. unfold ktdo in *. apply (tdo_weak T _ _ _ O1 O2 _); [| exact H].
  intros a s [H1 _]. exact (HW a s H1).
Qed.

Definition kinst : TDOI :=
  mkTDOI (fun A => ktdo (A:=A)) (fun A => ktdo_ret (A:=A)) (fun A B => ktdo_bind (A:=A) (B:=B))
         (fun A => ktdo_conseq (A:=A)) (fun A X => ktdo_ex (A:=A) (Y:=X)) (fun A => ktdo_sall (A:=A))
         (fun A => ktdo_frame (A:=A)) (fun A => ktdo_perm (A:=A)) (fun A => ktdo_weak (A:=A)).

Lemma kinst_out : forall {A} (O : list bptr) (Inv : GSt -> Prop) (m : M GSt A) (O' : A -> list bptr)
    (P : A -> GSt -> Prop),
  tdo kinst O Inv m O' P -> tdo T O (fun s => Inv s /\ Kp s) m O' (fun a s => P a s /\ Kp s).
Proof. intros A O Inv m O' P H. exact H. Qed.

(** A callee whose state is fixed at its start, with a SALL fact that keeps [Kp]. *)
Lemma kinst_in : forall {A} (O : list bptr) (s0 : GSt) (m : M GSt A) (O' : A -> list bptr) (P : A -> GSt -> Prop),
  tdo T O (fun s => s = s0) m O' P -> (Kp s0 -> SALL (fun s => s = s0) m (fun _ s => Kp s)) ->
  tdo kinst O (fun s => s = s0) m O' P.
Proof.
  intros A O s0 m O' P H HS. cbn [tdo kinst]. unfold ktdo.
  apply (TDO_point T). intros s1 [-> HK].
  eapply TDO_mono; [exact (tdo_sall T _ _ _ _ _ _ H (HS HK))|]. intros a s [H1 H2]. exact (conj H1 H2).
Qed.

(** The same, with the fact at [T] under [Kp] of the start state (an open's fact needs the invariant's facts). *)
Lemma kinst_inK : forall {A} (O : list bptr) (s0 : GSt) (m : M GSt A) (O' : A -> list bptr) (P : A -> GSt -> Prop),
  (Kp s0 -> tdo T O (fun s => s = s0) m O' P) -> (Kp s0 -> SALL (fun s => s = s0) m (fun _ s => Kp s)) ->
  tdo kinst O (fun s => s = s0) m O' P.
Proof.
  intros A O s0 m O' P H HS. cbn [tdo kinst]. unfold ktdo.
  apply (TDO_point T). intros s1 [-> HK].
  eapply TDO_mono; [exact (tdo_sall T _ _ _ _ _ _ (H HK) (HS HK))|]. intros a s [H1 H2]. exact (conj H1 H2).
Qed.

(** The general way in: the fact at [T] under [Kp] of the start state, a SALL fact whose post may read the fact's
    post (a close that removes its fd, a failed open that keeps the fd table), and a post that may read [Kp]. *)
Lemma kinst_inG : forall {A} (O : list bptr) (s0 : GSt) (m : M GSt A) (O' : A -> list bptr) (P P' : A -> GSt -> Prop),
  (Kp s0 -> tdo T O (fun s => s = s0) m O' P) -> (Kp s0 -> SALL (fun s => s = s0) m (fun a s => P a s -> Kp s)) ->
  (forall a s, P a s -> Kp s -> P' a s) ->
  tdo kinst O (fun s => s = s0) m O' P'.
Proof.
  intros A O s0 m O' P P' H HS HC. cbn [tdo kinst]. unfold ktdo.
  apply (TDO_point T). intros s1 [-> HK].
  eapply TDO_mono; [exact (tdo_sall T _ _ _ _ _ _ (H HK) (HS HK))|]. intros a s [H1 H2].
  pose proof (H2 H1) as H3. exact (conj (HC a s H1 H3) H3).
Qed.

End KInst.

(** ** The callees keep [KI]

    The ghost's steps ([KI_gq], [KI_write_resW], [KI_writev_resW], [KI_read_resW], [open_ghost_KI], the unlink of
    IN_NAME / OUT_NAME), then one SALL fact per callee S3 calls, each read from the callee's premises: the stdio
    writes and closes ([mg_fwrite_KI], [mg_fclose_KI]) and gzwrite / gzclose of a write handle (Mg3.MgWFrame's
    [gzwrite_is], [gzclose_w_is]) on every path; fread (Mg3.MgStdioR's [mg_fread_rf]), gzread (Mg3.MgRRead's
    [gzread_ok]) and gzclose of a read handle (Mg3.MgRClose's [gzclose_rd], with the removed fd) on their read file;
    fopen ([mg_fopen_KI], a walk of GzInst.GzStdioMg's [mg_fopen] with Mg3.MgStdioR's [open_gen_ok]), gzopen "rb"
    (Mg3.MgROpen) and gzopen for writing (Mg3.MgWOpen); stderr and perror leave the state as it was.  At the end of a
    call, [JF] and no live fd holding a file give lps's starting fd table back ([JF_end]). *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose GzWrite.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgFsFacts MgWInit MgWFrame MgRFile MgRInv
  MgStdioF MgStdioR MgROpen MgRClose MgRRead MgWOpen MgWalkT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require TdW.

Local Notation pIN := (bytes_of (sealZ IN_NAME)).
Local Notation pOUT := (bytes_of (sealZ OUT_NAME)).
Local Ltac vmr := vm_compute; reflexivity.

(** One fd changed to an entry that holds a file, the file system kept to one with [KpFs] and sorted. *)
Lemma KI_frame : forall s0 s kf, KI s0 ->
  (forall k, k <> kf -> fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k) ->
  (forall e, fd_lookup (gs_fds s) kf = Some e -> exists i, entry_ino e = Some i) ->
  KpFs (gs_fs s) -> fs_sorted (gs_fs s) = true -> KI s.
Proof.
  intros s0 s kf (HJ & _ & _) Hk Hf HP HS. split; [| exact (conj HP HS)].
  apply (JF_frame s0 s kf HJ Hk). intros e E. right. exact (Hf e E).
Qed.

Lemma KI_gq : forall s s', gq s s' -> KI s -> KI s'.
Proof.
  intros s s' [E1 E2] (HJ & HP & HS). split; [intros k e E; rewrite E1 in E; exact (HJ k e E)|].
  rewrite E2. exact (conj HP HS).
Qed.

Lemma KI_set_fd : forall s k e, KI s -> (exists i, entry_ino e = Some i) ->
  KI (set_ghost (fd_insert (gs_fds s) k e) (gs_fs s) s).
Proof.
  intros s k e HK He. apply (KI_frame s _ k HK); cbn [gs_fds gs_fs set_ghost].
  - intros k' Hk. rewrite fd_lookup_insert. destruct (bv_eqb k k') eqn:Eb; [apply bv_eqb_eq in Eb; congruence| reflexivity].
  - intros e' E'. rewrite fd_lookup_insert, bv_eqb_refl in E'. injection E' as <-. exact He.
  - exact (proj1 (proj2 HK)).
  - exact (proj2 (proj2 HK)).
Qed.

(** A read fd's step: the files kept, every other fd kept, the fd reads its inode. *)
Lemma KI_rq : forall fd s0 s p F off, KI s0 -> rq fd s0 s -> rfile s fd p F off -> KI s.
Proof.
  intros fd s0 s p F off HK [Ef Ek] (Hg & _). apply (KI_frame s0 s (Z_to_bv 64 fd) HK Ek).
  - intros e E. unfold gfd in Hg. rewrite Hg in E. injection E as <-. exists p. reflexivity.
  - rewrite Ef. exact (proj1 (proj2 HK)).
  - rewrite Ef. exact (proj2 (proj2 HK)).
Qed.

Lemma KI_write_resW : forall s fd bs r s', write_resW s fd bs = Some (r, s') -> KI s -> KI s'.
Proof.
  intros s fd bs r s' H HK. unfold write_resW in H.
  destruct (gfd s fd) as [[]|]; try discriminate H;
    destruct (rw_pos_einvalb _ _); try discriminate H; injection H as _ <-;
    first [exact HK| exact (write_ghost_KI s fd _ HK)].
Qed.

Lemma KI_writev_resW : forall s fd bs r s', writev_resW s fd bs = Some (r, s') -> KI s -> KI s'.
Proof.
  intros s fd bs r s' H HK. unfold writev_resW in H.
  destruct (gfd s fd) as [[]|]; try discriminate H.
  destruct (rw_pos_einvalb _ _); injection H as _ <-; [exact HK| exact (write_ghost_KI s fd _ HK)].
Qed.

Lemma KI_read_resW : forall s fd n r bs s', read_resW s fd n = Some (r, bs, s') -> KI s -> KI s'.
Proof.
  intros s fd n r bs s' H HK. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[]|] eqn:E; try discriminate H;
    try (injection H as _ _ <-; exact HK).
  destruct (rw_pos_einvalb _ _); injection H as _ _ <-; [exact HK|].
  apply KI_set_fd; [exact HK| eexists; reflexivity].
Qed.

(** ** Opens *)

(** The file system an open leaves is sorted when the one before is. *)
Lemma ot_sorted : forall fs p fl e fs', open_target fs p fl = Some (e, fs') -> fs_sorted fs = true ->
  fs_sorted fs' = true.
Proof.
  intros fs p fl e fs' H Hs. unfold open_target in H.
  destruct (open_word fl =? 0).
  - destruct (open_res fs p fl) as [k [i| |[|]|b]|par nm|kn|pre| | |dp nm]; cbv iota in H; try discriminate H;
      injection H as _ <-; exact Hs.
  - destruct (open_res fs p fl) as [k e0|par nm|kn|pre| | |dp nm]; cbv iota in H; try discriminate H.
    + destruct (open_exclb fl); [discriminate H|].
      destruct e0 as [i| |[|]|b]; cbv iota in H; try discriminate H.
      * destruct (open_appendb fl); injection H as _ <-; [exact Hs| rewrite fs_sorted_keep_set_ino_data; exact Hs].
      * injection H as _ <-. exact Hs.
      * injection H as _ <-. exact Hs.
    + injection H as _ <-. apply fs_sorted_keep_create_file_fs. exact Hs.
Qed.

(** A read open leaves the file system as it was. *)
Lemma ot_rd_fs : forall fs p e fs', open_target fs p 0 = Some (e, fs') -> fs' = fs.
Proof.
  intros fs p e fs' H. unfold open_target in H. replace (open_word 0 =? 0) with true in H by vmr.
  destruct (open_res fs p 0) as [k [i| |[|]|b]|par nm|kn|pre| | |dp nm]; cbv iota in H; try discriminate H;
    injection H as _ <-; reflexivity.
Qed.

(** fopen's read word is the read open's ([O_LARGEFILE] is no part of the open's word). *)
Lemma ot_rd_lf : forall fs p, open_target fs p (Z.lor FOPEN_R O_LARGEFILE) = open_target fs p 0.
Proof.
  intros fs p. unfold open_target, open_res, open_appendb, open_exclb.
  replace (open_word (Z.lor FOPEN_R O_LARGEFILE)) with (open_word 0) by vmr. reflexivity.
Qed.

Lemma open_ghost_KI : forall s0 p fl v, KI s0 ->
  (forall e fs', open_target (gs_fs s0) p fl = Some (e, fs') -> (exists i, entry_ino e = Some i) /\ KpFs fs') ->
  open_okb s0 p fl = true -> KI (open_ghost p fl v s0).
Proof.
  intros s0 p fl v HK HT Hok. unfold open_okb in Hok.
  destruct (open_target (gs_fs s0) p fl) as [[e fs']|] eqn:Et; [| discriminate Hok].
  destruct (HT e fs' eq_refl) as (Hi & HP').
  unfold open_ghost, open_entry, open_fs. rewrite Et. cbv iota.
  apply (KI_frame s0 _ (Z_to_bv 64 v) HK); cbn [gs_fds gs_fs set_ghost].
  - intros k Hk. rewrite fd_lookup_insert. destruct (bv_eqb (Z_to_bv 64 v) k) eqn:Eb; [apply bv_eqb_eq in Eb; congruence| reflexivity].
  - intros e' E'. rewrite fd_lookup_insert, bv_eqb_refl in E'. injection E' as <-. exact Hi.
  - exact HP'.
  - exact (ot_sorted _ _ _ _ _ Et (proj2 (proj2 HK))).
Qed.

(** fopen's write word of IN_NAME, and fopen's read word of a name whose read open binds a file or nothing. *)
Lemma open_ghost_KI_in_w : forall s0 v, KI s0 ->
  open_okb s0 pIN (Z.lor FOPEN_W O_LARGEFILE) = true -> KI (open_ghost pIN (Z.lor FOPEN_W O_LARGEFILE) v s0).
Proof.
  intros s0 v HK. apply (open_ghost_KI s0 _ _ v HK). intros e fs' Ht.
  destruct (KpFs_open_in _ _ _ (proj1 (proj2 HK)) Ht) as (HP & i & off & ->). split; [exists i; reflexivity| exact HP].
Qed.

Lemma open_ghost_KI_rd : forall s0 p v, KI s0 ->
  (forall e fs', open_target (gs_fs s0) p 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  open_okb s0 p (Z.lor FOPEN_R O_LARGEFILE) = true -> KI (open_ghost p (Z.lor FOPEN_R O_LARGEFILE) v s0).
Proof.
  intros s0 p v HK HB. apply (open_ghost_KI s0 _ _ v HK). intros e fs' Ht. rewrite ot_rd_lf in Ht.
  destruct (HB e fs' Ht) as (i & ->). rewrite (ot_rd_fs _ _ _ _ Ht).
  split; [exists i; reflexivity| exact (proj1 (proj2 HK))].
Qed.

(** ** Unlinks of IN_NAME and OUT_NAME *)

Lemma unlink_sorted_tmp : forall fs p c,
  resolve_start root p = root -> path_split p = [[]; cTMP; c] -> comp_nonempty c = true ->
  comp_kind c = LastNorm -> at_outside tmp_dir c = false ->
  fs_sorted fs = true -> KpFs fs -> fs_sorted (unlink_fs fs p false) = true.
Proof.
  intros fs p c Hs Hp Hc Hk Ho Hso K. pose proof K as (Hr & Htm & _).
  unfold unlink_fs. rewrite (gres_parent_tmp_dir fs p c Hs Hp Hc Hk Ho Hr Htm).
  destruct (fs_lookup fs (child_key tmp_dir c)) as [[i| |dk|b]|]; cbv iota; try exact Hso.
  - apply fs_sorted_keep_unlink_file. exact Hso.
  - apply fs_sorted_keep_remove. exact Hso.
Qed.

Lemma unlink_KI : forall s0 path, KI s0 ->
  (forall fs, fs_sorted fs = true -> KpFs fs ->
     KpFs (unlink_fs fs (bytes_of path) false) /\ fs_sorted (unlink_fs fs (bytes_of path) false) = true) ->
  SALL (fun s => s = s0) (g_unlinkatW path 0) (fun _ => KI).
Proof.
  intros s0 path HK HU. unfold g_unlinkatW. apply SALL_get. intros s1. apply SALL_point. intros s2 [-> E]. subst s1.
  cbv zeta. replace (0 =? GzioHarness.AT_REMOVEDIR) with false by reflexivity.
  destruct (unlink_guardW s0 (bytes_of path) false); [apply SALL_unr|].
  eapply SALL_bind with (Q := fun _ s => s = s0); [apply SALL_sys; intros s rsp a Hs _; exact Hs|].
  intros v. destruct (v =? 0).
  - eapply SALL_bind with (Q := fun _ s => s = set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) (bytes_of path) false) s0);
      [apply SALL_upd; intros s ->; reflexivity|].
    intros u. apply SALL_ret. intros s ->. pose proof HK as (HJ & HP & HS).
    destruct (HU _ HS HP) as [HP' HS']. split; [| cbn [gs_fs set_ghost]; exact (conj HP' HS')].
    intros k e E. cbn [gs_fds set_ghost] in E. exact (HJ k e E).
  - apply SALL_ret. intros s ->. exact HK.
Qed.

Lemma unlink_in_KI : forall s0, KI s0 -> SALL (fun s => s = s0) (g_unlinkatW (sealZ IN_NAME) 0) (fun _ => KI).
Proof.
  intros s0 HK. apply (unlink_KI s0 _ HK). intros fs Hso K. split; [exact (KpFs_unlink_in fs Hso K)|].
  exact (unlink_sorted_tmp fs pIN kp_cIN ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) Hso K).
Qed.

Lemma unlink_out_KI : forall s0, KI s0 -> SALL (fun s => s = s0) (g_unlinkatW (sealZ OUT_NAME) 0) (fun _ => KI).
Proof.
  intros s0 HK. apply (unlink_KI s0 _ HK). intros fs Hso K. split; [exact (KpFs_unlink_out fs Hso K)|].
  exact (unlink_sorted_tmp fs pOUT kp_cOUT ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) ltac:(vmr) Hso K).
Qed.

(** ** The hub's verdict ([GzM.MFile.open_hubb]) at a create word and at a read word *)

Lemma hubb_create : forall s p, cres_modeled (open_res (gs_fs s) p (Z.lor FOPEN_W O_LARGEFILE)) ->
  (forall k dk, open_res (gs_fs s) p (Z.lor FOPEN_W O_LARGEFILE) <> RFound k (EDev dk)) ->
  MFile.open_hubb s p (Z.lor FOPEN_W O_LARGEFILE) = true.
Proof.
  intros s p HC ND. unfold MFile.open_hubb. replace (open_word (Z.lor FOPEN_W O_LARGEFILE) =? 0) with false by vmr.
  cbn [orb]. destruct (open_res (gs_fs s) p (Z.lor FOPEN_W O_LARGEFILE)) as [k [i| |dk|b]|par nm|kn|pre| | |dp nm];
    try reflexivity; exfalso; first [exact (ND _ _ eq_refl)| exact HC].
Qed.

Lemma hubb_read : forall s p fl, (open_word fl =? 0) = true -> MFile.open_hubb s p fl = true.
Proof. intros s p fl H. unfold MFile.open_hubb. rewrite H. reflexivity. Qed.

Lemma hubb_create_in : forall s, KpFs (gs_fs s) -> MFile.open_hubb s pIN (Z.lor FOPEN_W O_LARGEFILE) = true.
Proof. intros s K. exact (hubb_create s _ (cres_create_in _ K) (create_in_nodev _ K)). Qed.

Lemma hubb_create_out : forall s, KpFs (gs_fs s) -> MFile.open_hubb s pOUT (Z.lor FOPEN_W O_LARGEFILE) = true.
Proof. intros s K. exact (hubb_create s _ (cres_create_out _ K) (create_out_nodev _ K)). Qed.

(** ** The end of a call *)

Lemma chan_md0 : forall s, (forall k, fd_lookup (gs_fds s) k = fd_lookup MDriver.md_fds0 k) -> TdW.chan012 s.
Proof.
  intros s H. unfold TdW.chan012. rewrite !H.
  split; [| split]; intros E; vm_compute in E; discriminate E.
Qed.

Lemma JF_end : forall s p, JF s -> nolive s p -> TdW.chan012 s ->
  forall k, fd_lookup (gs_fds s) k = fd_lookup MDriver.md_fds0 k.
Proof.
  intros s p HJ Hn (H0 & H1 & H2) k. destruct (fd_lookup (gs_fds s) k) as [e|] eqn:E.
  - destruct (HJ k e E) as [E0 | (i & Hi)]; [symmetry; exact E0|].
    pose proof (Hn k e E) as F. apply fe_names_false in F. rewrite Hi in F. discriminate F.
  - unfold MDriver.md_fds0. cbn [fd_lookup].
    destruct (bv_eqb (wz 0) k) eqn:E0; [apply bv_eqb_eq in E0; subst k; contradiction|].
    destruct (bv_eqb (wz 1) k) eqn:E1; [apply bv_eqb_eq in E1; subst k; contradiction|].
    destruct (bv_eqb (wz 2) k) eqn:E2; [apply bv_eqb_eq in E2; subst k; contradiction|].
    reflexivity.
Qed.

(** ** One SALL fact per callee *)

Section KSall.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).

Lemma keep_KI : forall {A} (s0 : GSt) (m : M GSt A), SALL (fun s => s = s0) m (fun _ s => s = s0) -> KI s0 ->
  SALL (fun s => s = s0) m (fun _ => KI).
Proof. intros A s0 m H HK. eapply SALL_mono; [exact H|]. intros a s ->. exact HK. Qed.

Lemma at_KI : forall {A} (s0 : GSt) (m : M GSt A), SALL KI m (fun _ => KI) -> KI s0 ->
  SALL (fun s => s = s0) m (fun _ => KI).
Proof. intros A s0 m H HK. apply (SALL_pre KI); [intros s ->; exact HK| exact H]. Qed.

Lemma gzwrite_KI : forall (f : option G) buf len, SALL KI (gzwrite gops gfuel f buf len) (fun _ => KI).
Proof. intros f buf len. apply (gzwrite_is vsnprintf gfuel KI); [exact KI_gq| exact KI_write_resW]. Qed.

Lemma gzclose_w_KI : forall (g : G), g_mode g <> GZ_READ -> SALL KI (gzclose gops gfuel (Some g)) (fun _ => KI).
Proof.
  intros g Hm. unfold gzclose. replace (g_mode g =? GZ_READ) with false by (symmetry; apply Z.eqb_neq; exact Hm).
  apply (gzclose_w_is vsnprintf gfuel KI); [exact KI_gq| exact KI_write_resW| exact close_ghost_KI].
Qed.

Lemma g_sys_writevFW_KI : forall fd bufs, SALL KI (g_sys_writevFW fd bufs) (fun _ => KI).
Proof.
  intros fd bufs. unfold g_sys_writevFW. apply SALL_get. intros s0. apply SALL_point. intros s1 [H1 E1].
  subst s1. cbv beta.
  destruct (fd_rangeb fd && (1 <=? zlen (concat bufs)) && (zlen (concat bufs) <=? 0x7ffff000)
            && Nat.leb 1 (length bufs) && Nat.leb (length bufs) 1024); [| apply SALL_unr].
  destruct (writev_resW s0 fd (bytes_of (concat bufs))) as [[r s']|] eqn:E; [| apply SALL_unr].
  eapply SALL_bind with (Q := fun _ _ => KI s').
  - apply SALL_sys. intros s rsp a -> _. exact (KI_writev_resW _ _ _ _ _ E H1).
  - intros v. eapply SALL_bind with (Q := fun _ s => KI s); [apply SALL_put; intros s H; exact H|].
    intros u. apply SALL_ret. intros s H. exact H.
Qed.

Lemma mg_wvF_KI : forall fd b sb, SALL KI (mg_wvF fd b sb) (fun _ => KI).
Proof.
  intros fd b sb. unfold mg_wvF. eapply SALL_bind; [apply g_sys_writevFW_KI|]. intros r.
  destruct (r =? zlen b + zlen sb); [apply SALL_ret; intros s H; exact H| apply SALL_unr].
Qed.

Lemma mg_fwrite_KI : forall f bs, SALL KI (mg_fwrite f bs) (fun _ => KI).
Proof.
  intros f bs. unfold mg_fwrite. destruct (FBUFSIZ - zlen (mf_buf f) <? zlen bs).
  - eapply SALL_bind; [apply mg_wvF_KI|]. intros u. apply SALL_ret. intros s H. exact H.
  - apply SALL_ret. intros s H. exact H.
Qed.

Lemma g_sys_close_KI : forall fd, SALL KI (g_sys_close fd) (fun _ => KI).
Proof.
  intros fd. unfold g_sys_close. cbv zeta. destruct ((fd =? -1) || fd_rangeb fd); [| apply SALL_unr].
  eapply SALL_bind with (Q := fun _ s => KI s); [apply SALL_sys; intros s rsp a H _; exact H|].
  intros v. destruct (v =? 0).
  - eapply SALL_bind with (Q := fun _ s => KI s); [apply SALL_upd; intros s H; apply close_ghost_KI; exact H|].
    intros u. apply SALL_ret. intros s H. exact H.
  - apply SALL_ret. intros s H. exact H.
Qed.

Lemma mg_fclose_KI : forall f, SALL KI (mg_fclose f) (fun _ => KI).
Proof.
  intros f. unfold mg_fclose.
  eapply SALL_bind with (Q := fun _ s => KI s).
  { destruct (zlen (mf_buf f) =? 0); [apply SALL_ret; intros s H; exact H|].
    destruct (mf_wr f); [apply mg_wvF_KI| apply SALL_unr]. }
  intros u. eapply SALL_bind; [apply g_sys_close_KI|]. intros r.
  eapply SALL_bind with (Q := fun _ s => KI s).
  { apply SALL_point. intros s1 H1. eapply SALL_mono.
    - apply (SALL_pre (gq s1)); [intros s ->; apply gq_refl| apply g_free_gq].
    - intros a s Hq. exact (KI_gq s1 s Hq H1). }
  intros a. apply SALL_ret. intros s H. exact H.
Qed.

(** fopen, at a state where every open the word allows keeps [KI]. *)
Lemma mg_fopen_KI : forall (s0 : GSt) (path : list Z) (wr : bool), KI s0 ->
  (forall v : Z, open_okb s0 (bytes_of path) (Z.lor (if wr then FOPEN_W else FOPEN_R) O_LARGEFILE) = true ->
     KI (open_ghost (bytes_of path) (Z.lor (if wr then FOPEN_W else FOPEN_R) O_LARGEFILE) v s0)) ->
  SALL (fun s => s = s0) (mg_fopen path wr) (fun _ => KI).
Proof.
  intros s0 path wr HK HO. unfold mg_fopen.
  eapply SALL_bind; [exact (open_gen_ok s0 path (if wr then FOPEN_W else FOPEN_R) FOPEN_MODE)|]. intros v. cbv beta.
  apply SALL_point. intros s1 [(Hv & _ & ->) | (Hv & Hok & _ & ->)].
  - replace (v <? 0) with true by (symmetry; apply Z.ltb_lt; exact Hv). apply SALL_ret. intros s ->. exact HK.
  - replace (v <? 0) with false by (symmetry; apply Z.ltb_ge; exact Hv).
    pose proof (HO v Hok) as HK1.
    apply (SALL_pre KI); [intros s ->; exact HK1|].
    eapply SALL_bind with (Q := fun _ s => KI s).
    + unfold mg_fdopen. eapply SALL_bind with (Q := fun _ s => KI s).
      * apply SALL_point. intros s2 H2. eapply SALL_mono.
        -- apply (SALL_pre (gq s2)); [intros s ->; apply gq_refl| apply g_malloc_gq].
        -- intros a s Hq. exact (KI_gq s2 s Hq H2).
      * intros [p|]; [| apply SALL_ret; intros s H; exact H].
        eapply SALL_bind with (Q := fun _ s => KI s); [| intros u; apply SALL_ret; intros s H; exact H].
        destruct wr; [| apply SALL_ret; intros s H; exact H].
        eapply SALL_bind with (Q := fun _ s => KI s).
        -- unfold g_sys_ioctlFW. apply SALL_get. intros s3. apply SALL_point. intros s4 [H4 _].
           destruct (fd_rangeb v); [| apply SALL_unr].
           apply SALL_sys. intros s rsp a -> _. exact H4.
        -- intros r. destruct (r =? 0); [apply SALL_unr| apply SALL_ret; intros s H; exact H].
    + intros [p|].
      * apply SALL_ret. intros s H. exact H.
      * eapply SALL_bind; [apply g_sys_close_KI|]. intros u. unfold pick_z.
        eapply SALL_bind with (Q := fun _ s => KI s).
        -- eapply SALL_bind with (Q := fun _ s => KI s); [apply SALL_pick; intros s bs H; exact H|].
           intros bs. apply SALL_ret. intros s H. exact H.
        -- intros e. apply SALL_ret. intros s H. exact H.
Qed.

Lemma fopen_w_in_KI : forall s0, KI s0 -> SALL (fun s => s = s0) (mg_fopen (sealZ IN_NAME) true) (fun _ => KI).
Proof. intros s0 HK. apply (mg_fopen_KI s0 _ true HK). intros v Hok. exact (open_ghost_KI_in_w s0 v HK Hok). Qed.

Lemma fopen_r_KI : forall s0 path, KI s0 ->
  (forall e fs', open_target (gs_fs s0) (bytes_of path) 0 = Some (e, fs') -> exists i, e = FdFile i (Z_to_bv 64 0)) ->
  SALL (fun s => s = s0) (mg_fopen path false) (fun _ => KI).
Proof.
  intros s0 path HK HB. apply (mg_fopen_KI s0 _ false HK). intros v Hok. exact (open_ghost_KI_rd s0 _ v HK HB Hok).
Qed.

Lemma fread_KI : forall s0 f p F pos, rfF s0 f p F pos -> KI s0 ->
  SALL (fun s => s = s0) (mg_fread f MG_BUFLEN) (fun _ => KI).
Proof.
  intros s0 f p F pos Hf HK.
  eapply SALL_mono; [exact (mg_fread_rf s0 f p F pos MG_BUFLEN Hf ltac:(unfold MG_BUFLEN, FBUFSIZ; lia))|].
  intros r s (_ & (_ & off & Hr & _) & (Efd & _ & _ & Hq)). rewrite Efd in Hr. exact (KI_rq _ s0 s _ _ _ HK Hq Hr).
Qed.

Lemma gzread_KI : forall (F x : list Z) (i : Fs.ino) (g : G) (s0 : GSt) (fd off : Z) (R : list Z),
  fmagic F -> (F <> [] -> r2_fit F x) -> (F <> [] -> istep_fit F) -> rfile s0 fd i F off -> rph fd F x g off R ->
  KI s0 -> SALL (fun s => s = s0) (gzread gops gfuel (Some g) MG_BUFLENW) (fun _ => KI).
Proof.
  intros F x i g s0 fd off R FM R2 IS Hr Hph HK.
  apply (SALL_pre (rst fd i F s0 off)); [intros s ->; split; [exact Hr| apply rq_refl]|].
  eapply SALL_mono;
    [exact (gzread_ok vsnprintf gfuel fd i F x FM R2 IS g s0 off R MG_BUFLENW Hph ltac:(unfold MG_BUFLENW, INT_MAX; lia))|].
  intros r s (off' & g' & (Hr' & Hq) & _). exact (KI_rq fd s0 s i F off' HK Hq Hr').
Qed.

(** gzclose of a read handle: with its fd removed (the TD fact's post), [KI]. *)
Lemma gzclose_r_KI : forall (g : G) (s0 : GSt), g_mode g = GZ_READ -> 0 <= g_fd g -> KI s0 ->
  SALL (fun s => s = s0) (gzclose gops gfuel (Some g))
       (fun _ s => fd_lookup (gs_fds s) (Z_to_bv 64 (g_fd g)) = None -> KI s).
Proof.
  intros g s0 Hm Hfd HK. apply (SALL_pre (gq s0)); [intros s ->; apply gq_refl|].
  eapply SALL_mono; [exact (gzclose_rd vsnprintf gfuel g s0 Hm Hfd)|].
  intros r s (_ & Ef & Ek) Hn. apply (KI_frame s0 s (Z_to_bv 64 (g_fd g)) HK Ek).
  - intros e E. rewrite Hn in E. discriminate E.
  - rewrite Ef. exact (proj1 (proj2 HK)).
  - rewrite Ef. exact (proj2 (proj2 HK)).
Qed.

(** gzopen(OUT_NAME, "rb") of a name whose read open binds nothing, or a file holding bytes. *)
Lemma gzopen_r_KI : forall (s0 : GSt),
  (forall e fs', open_target (gs_fs s0) pOUT 0 = Some (e, fs') ->
     exists i F, e = FdFile i (Z_to_bv 64 0) /\ fs_ino_data (gs_fs s0) i = gz_bytes F /\ zlen F < 2 ^ 62
                 /\ Forall (fun b => 0 <= b < 256) F) ->
  KI s0 -> SALL (fun s => s = s0) (gzopen gops OUT_NAME [114; 98]) (fun _ => KI).
Proof.
  intros s0 HB HK. apply (SALL_pre (gq s0)); [intros s ->; apply gq_refl|].
  destruct (open_target (gs_fs s0) pOUT 0) as [[e fs']|] eqn:Et.
  - destruct (HB e fs' eq_refl) as (i & F & -> & Hd & HL & HFB).
    pose proof (ot_rd_fs _ _ _ _ Et) as ->.
    eapply SALL_mono; [exact (gzopen_rd vsnprintf F [] OUT_NAME i s0 Et Hd HL HFB)|].
    intros r s (Ef & [(_ & Ed) | (g & fd & _ & _ & Hk & Hr & _)]).
    + apply (KI_gq s0 s); [split; [exact Ed| exact Ef]| exact HK].
    + apply (KI_frame s0 s (Z_to_bv 64 fd) HK Hk).
      * intros e' E'. destruct Hr as (Hg & _). unfold gfd in Hg. rewrite Hg in E'. injection E' as <-.
        exists i. reflexivity.
      * rewrite Ef. exact (proj1 (proj2 HK)).
      * rewrite Ef. exact (proj2 (proj2 HK)).
  - eapply SALL_mono; [exact (gzopen_rd_none vsnprintf OUT_NAME s0 Et)|].
    intros r s (_ & Hq). exact (KI_gq s0 s Hq HK).
Qed.

Lemma flw_wopen : Z.lor FOPEN_W O_LARGEFILE = MgWOpen.FLW.
Proof. vmr. Qed.

(** gzopen(OUT_NAME, mode) for writing. *)
Lemma gzopen_w_KI : forall (s0 : GSt) (mode : list Z) (pm : gzmode),
  parse_mode mode mode0 = Some pm -> wmode_ok pm -> KI s0 ->
  SALL (fun s => s = s0) (gzopen gops OUT_NAME mode) (fun _ => KI).
Proof.
  intros s0 mode pm Hpm Hwm HK. apply (SALL_pre (gq s0)); [intros s ->; apply gq_refl|].
  eapply SALL_mono; [exact (gzopen_wr vsnprintf OUT_NAME s0 mode pm Hpm Hwm)|].
  intros r s [(_ & Hq) | (g & en & _ & _ & _ & _ & Hdq & Ht & Hg & _)]; [exact (KI_gq s0 s Hq HK)|].
  rewrite <- flw_wopen in Ht.
  destruct (KpFs_open_out _ _ _ (proj1 (proj2 HK)) Ht) as (HP & i & off & Ee).
  apply (KI_frame s0 s (Z_to_bv 64 (g_fd g)) HK Hdq).
  - intros e E. unfold gfd in Hg. rewrite Hg in E. injection E as <-. rewrite Ee. exists i. reflexivity.
  - exact HP.
  - exact (ot_sorted _ _ _ _ _ Ht (proj2 (proj2 HK))).
Qed.

End KSall.
