(** * Mg3.MgRClose — gzclose on minigzip's read handle (       , minigzip S3, 2026-11-03)

    [gzclose_rd]: gzclose on a read handle (GzClose's dispatch to gzclose_r) returns no handle, keeps every file, and
    keeps every fd but the handle's own (which close removes, or leaves when close fails).  [gi_end_gq]: inflateEnd
    at the instance frees blocks only.  [c_close_keep]: close(fd) keeps every file and every other fd. NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms Inflate HarnessFacts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzLib GzRead GzClose.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzModelsRS GzOpenMg GzOpsMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgWClose MgRFile MgRLoad MgRInv
  MgRDecomp MgROpen.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Section RClose.
Context {CE__ : Ceiling} {RN__ : RunRnd}.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Local Notation gops := (gr_opsMg vsnprintf).
Local Notation G := (gzst gptr GDS GISR).

Lemma gi_end_gq : forall (s0 : GSt) (i : GISR), SALL (gq s0) (gr_i_end i) (fun _ => gq s0).
Proof.
  intros s0 i. unfold gr_i_end, gi_end_of. destruct (inflateStateCheck (ii_x i)); [apply ret_gq|].
  eapply SALL_bind; [destruct (ii_w i); [apply g_free_gq| apply ret_gq]|]. intros [].
  eapply SALL_bind; [apply g_free_gq|]. intros []. apply ret_gq.
Qed.

(** The ghost outside fd [fd] is kept. *)
Definition kq (fd : Z) (s0 s : GSt) : Prop :=
  gs_fs s = gs_fs s0 /\ forall k, k <> Z_to_bv 64 fd -> fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k.

Lemma kq_gq : forall fd s0 s s', kq fd s0 s -> gq s s' -> kq fd s0 s'.
Proof.
  intros fd s0 s s' [E1 E2] [G1 G2]. split; [congruence|]. intros k Hk. rewrite G1. exact (E2 k Hk).
Qed.

Lemma kq_trans : forall fd s0 s1 s2, gq s0 s1 -> kq fd s1 s2 -> kq fd s0 s2.
Proof.
  intros fd s0 s1 s2 [G1 G2] [E1 E2]. split; [congruence|]. intros k Hk. rewrite (E2 k Hk), G1. reflexivity.
Qed.

(** close(fd), fd >= 0: every file kept, every other fd kept. *)
Lemma c_close_keep : forall (s0 : GSt) (fd : Z), 0 <= fd ->
  SALL (fun s => s = s0) (c_close gops fd) (fun _ s => kq fd s0 s).
Proof.
  intros s0 fd Hfd. unfold c_close. cbn [gsys_close gbind gret gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun _ s => kq fd s0 s).
  - unfold g_sys_close. replace (fd =? -1) with false by (symmetry; apply Z.eqb_neq; lia). cbn [orb].
    destruct (fd_rangeb fd); [| apply SALL_unr].
    eapply SALL_bind with (Q := fun _ s => s = s0).
    + apply SALL_sys. intros s rsp a Hs _. exact Hs.
    + intros v. destruct (v =? 0); cbv iota.
      * eapply SALL_bind with (Q := fun _ s => s = close_ghost fd s0).
        -- apply SALL_upd. intros s ->. reflexivity.
        -- intros []. apply SALL_ret. intros s ->. split; [reflexivity|]. intros k Hk.
           unfold close_ghost. cbn [gs_fds set_ghost]. rewrite fd_lookup_remove.
           destruct (bv_eqb (Z_to_bv 64 fd) k) eqn:E; [apply bv_eqb_eq in E; congruence| reflexivity].
      * apply SALL_ret. intros s ->. split; [reflexivity| intros; reflexivity].
  - intros r. apply SALL_ret. intros s Hs. exact Hs.
Qed.

(** gzclose on a read handle. *)
Theorem gzclose_rd : forall (g : G) (s0 : GSt), g_mode g = GZ_READ -> 0 <= g_fd g ->
  SALL (gq s0) (gzclose gops gfuel (Some g)) (fun r s => fst r = None /\ kq (g_fd g) s0 s).
Proof.
  intros g s0 Hm Hfd. unfold gzclose. rewrite Hm. replace (GZ_READ =? GZ_READ) with true by reflexivity. cbv iota.
  unfold gzclose_r. rewrite Hm. replace (negb (GZ_READ =? GZ_READ)) with false by reflexivity. cbv iota zeta.
  cbn [gbind gret gunr gr_opsMg gzopsMg].
  eapply SALL_bind with (Q := fun _ => gq s0).
  { destruct (negb (g_size g =? 0)); cbv iota; [| apply ret_gq].
    eapply SALL_bind with (Q := fun _ => gq s0).
    - destruct (s_z (g_strm g)) as [|d|is]; [apply SALL_unr| apply SALL_unr|].
      eapply SALL_bind; [apply gi_end_gq|]. intros a. apply ret_gq.
    - intros []. eapply SALL_bind; [apply g_free_gq|]. intros []. apply g_free_gq. }
  intros [].
  eapply SALL_bind; [apply gz_error_okE|]. intros g1. cbv beta. apply SALL_hypC. intros (Ek & _).
  destruct (gkE_inv _ _ Ek) as (_ & _ & Efd & _).
  eapply SALL_bind; [apply g_free_gq|]. intros [].
  rewrite Efd.
  eapply SALL_bind with (Q := fun _ s => kq (g_fd g) s0 s).
  { apply SALL_point. intros s1 Hq1. eapply SALL_mono; [exact (c_close_keep s1 (g_fd g) Hfd)|].
    intros a s H. exact (kq_trans _ _ _ _ Hq1 H). }
  intros rc.
  eapply SALL_bind with (Q := fun _ s => kq (g_fd g) s0 s).
  { apply (SALL_gq_stable' (kq (g_fd g) s0)); [intros s s' Hq Hs; exact (kq_gq _ _ _ _ Hs Hq)|].
    intros s1. apply g_free_gq. }
  intros []. apply SALL_ret. intros s Hs. split; [reflexivity| exact Hs].
Qed.

End RClose.
