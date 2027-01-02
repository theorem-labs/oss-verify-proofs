(* SPDX-License-Identifier: MIT *)
(** * GzMW.MWMove — how a write handle's calls move the ghost (gzio model side, D's write half)

    [wmove fd s0 s]: from [s0] to [s] the ghost moved only at fd [fd] and the file it is on ([GzM.MApiS.gmove], at
    any file [fd] is on in [s0]), and [fd] stays on that file.  A write on [fd] is one ([wmove_write]), so is a step
    that leaves the fd table and the file system alone ([wmove_same]), and they compose ([wmove_trans]).  The API
    rows' [gmove (g_fd g) p s0 s] is [wmove]'s first half at the row's [fd_on s0 (g_fd g) p]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt GzGhost.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzM Require Import MOwn MHandle MApiS.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

Section Move.
Context {CE__ : Ceiling}.

Definition wmove (fd : Z) (s0 s : GSt) : Prop := forall p, fd_on s0 fd p -> gmove fd p s0 s /\ fd_on s fd p.

Lemma wmove_refl : forall fd s, wmove fd s s.
Proof. intros fd s p Hp. split; [apply gmove_refl | exact Hp]. Qed.

Lemma wmove_trans : forall fd s1 s2 s3, wmove fd s1 s2 -> wmove fd s2 s3 -> wmove fd s1 s3.
Proof.
  intros fd s1 s2 s3 H12 H23 p Hp. destruct (H12 p Hp) as [G12 Hp2]. destruct (H23 p Hp2) as [G23 Hp3].
  split; [exact (gmove_trans fd p s1 s2 s3 G12 G23) | exact Hp3].
Qed.

Lemma wmove_same : forall fd s0 s, gs_fds s = gs_fds s0 -> gs_fs s = gs_fs s0 -> wmove fd s0 s.
Proof.
  intros fd s0 s Ed Ef p (e & He & Hp). split; [split; [right; exact Ed | left; exact Ef]|].
  exists e. split; [unfold gfd in *; rewrite Ed; exact He | exact Hp].
Qed.

(** A write on [fd]: lps's update of its entry and of its file. *)
Lemma wmove_write : forall fd bs s, wmove fd s (write_ghost fd bs s).
Proof.
  intros fd bs s p (e & He & Hp).
  assert (Hrefl : gmove fd p s s /\ fd_on s fd p)
    by (split; [apply gmove_refl | exists e; split; [exact He | exact Hp]]).
  unfold write_ghost. change (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) with (gfd s fd). rewrite He.
  destruct e as [ch|q off|q off|q off|q off| |sk|pi pw|rd wr|  |si_ ss_ st_|ctx_|fam_|ai_ af_]; try exact Hrefl;
    (destruct (fs_lookup (gs_fs s) q) as [data|]; [|exact Hrefl]);
    cbn in Hp; injection Hp as <-;
    (split; [split; [left; eexists; split; [|reflexivity]; reflexivity | right; eexists; reflexivity]|]);
    (eexists; split; [unfold gfd; cbn [set_ghost gs_fds]; rewrite fd_lookup_insert, bv_eqb_refl64; reflexivity
                     | reflexivity]).
Qed.

End Move.
