(** * Mg3.MgStdioF — what musl stdio does to the files, in        's GzStdioMg model (       , minigzip S3, 2026-11-03)

    Partial-correctness facts over GzStdioMg (274d4e81) for S3's assembly:
    - [wfF s f p C]: a write FILE on [p] whose bytes so far are [C]: the file holds [C1], the buffer the rest.
    - [mg_fwrite_wf]: fwrite of [bs] returns [|bs|] and the FILE's bytes become [C ++ bs] (one writev when the buffer
      overflows, lps answering a write-only fd with every byte).
    - [mg_fclose_wf]: fclose of a write FILE leaves [p] holding [C].
    - [stderr_fprintf_keep] / [stderr_fwrite_keep] / [mg_perror_keep]: stderr's output leaves the state unchanged
      (Spec/Stdio's writev on fd 2 touches no ghost).
    Frames: files other than [p] and fds other than the FILE's are kept ([fq] / [dq]). NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes Ceiling RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgSAll MgWFile MgWLoop MgWInit MgWClose MgRFile MgRLoad MgROpen.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** Every name kept and the bytes of every inode other than [i] kept; fds other than [fd] kept.         m17
    (#2049): an fd holds an inode, so the frame of a write on [i] is by inode; the names (what every later walk
    reads, [Fs.walk_runs_ext]) are all kept. *)
Definition fq (i : Fs.ino) (s0 s : GSt) : Prop :=
  (forall q, fs_lookup (gs_fs s) q = fs_lookup (gs_fs s0) q)
  /\ forall j, j <> i -> fs_ino_data (gs_fs s) j = fs_ino_data (gs_fs s0) j.
Definition dq (fd : Z) (s0 s : GSt) : Prop :=
  forall k, k <> Z_to_bv 64 fd -> fd_lookup (gs_fds s) k = fd_lookup (gs_fds s0) k.

Lemma fq_refl : forall i s, fq i s s. Proof. intros i s. split; [intros q| intros j _]; reflexivity. Qed.
Lemma dq_refl : forall fd s, dq fd s s. Proof. intros fd s k _. reflexivity. Qed.
Lemma fq_trans : forall i s0 s1 s2, fq i s0 s1 -> fq i s1 s2 -> fq i s0 s2.
Proof.
  intros i s0 s1 s2 [L1 H1] [L2 H2]. split.
  - intros q. rewrite (L2 q). exact (L1 q).
  - intros j Hj. rewrite (H2 j Hj). exact (H1 j Hj).
Qed.
Lemma dq_trans : forall fd s0 s1 s2, dq fd s0 s1 -> dq fd s1 s2 -> dq fd s0 s2.
Proof. intros fd s0 s1 s2 H1 H2 k Hk. rewrite (H2 k Hk). exact (H1 k Hk). Qed.

(** A write FILE on the inode [i] whose bytes so far are [C]. *)
Definition wfF (s : GSt) (f : mfile) (i : Fs.ino) (C : list Z) : Prop :=
  mf_wr f = true /\ exists C1, wfile s (mf_fd f) i C1 /\ C = C1 ++ mf_buf f /\ zlen (mf_buf f) <= FBUFSIZ.

Lemma write_ghost_frame : forall s fd i file bs, wfile s fd i file ->
  fq i s (write_ghost fd bs s) /\ dq fd s (write_ghost fd bs s).
Proof.
  intros s fd i file bs (Gf & _ & _). unfold write_ghost. unfold gfd in Gf. rewrite Gf. split.
  - split; [intros q; reflexivity|]. intros j Hj. cbn [gs_fs set_ghost]. apply fs_ino_data_set_neq.
    apply Z.eqb_neq. exact Hj.
  - intros k Hk. cbn [gs_fds set_ghost]. rewrite fd_lookup_insert.
    destruct (bv_eqb (Z_to_bv 64 fd) k) eqn:E; [apply bv_eqb_eq in E; congruence| reflexivity].
Qed.

Section StdioF.
Context {CE__ : Ceiling}.

(** One writev of [b ++ s] on a write FILE's fd: every byte. *)
Lemma mg_wvF_wf : forall (s0 : GSt) (fd : Z) (i : Fs.ino) (C1 b sb : list Z),
  wfile s0 fd i C1 -> b ++ sb <> [] -> zlen C1 + zlen (b ++ sb) < 2 ^ 62 ->
  SALL (fun s => s = s0) (mg_wvF fd b sb)
    (fun _ s => wfile s fd i (C1 ++ b ++ sb) /\ fq i s0 s /\ dq fd s0 s /\ gs_p s = gs_p s0).
Proof.
  intros s0 fd i C1 b sb Hw Hne Hl.
  assert (Ec : concat (iov_start b sb) = b ++ sb) by (destruct b; cbn; [rewrite app_nil_r; reflexivity| rewrite app_nil_r; reflexivity]).
  assert (Hz : 1 <= zlen (b ++ sb)) by (destruct (b ++ sb); [contradiction| unfold zlen; cbn [length]; lia]).
  destruct (write_resW_wfile s0 fd i C1 (b ++ sb) Hw Hne Hl) as [_ Hw1].
  destruct (write_ghost_frame s0 fd i C1 (gz_bytes (b ++ sb)) Hw) as [Fq Dq].
  pose proof Hw as (Gf & Fp & HC1).
  assert (Ewv : writev_resW s0 fd (bytes_of (concat (iov_start b sb)))
                = Some (zlen (b ++ sb), write_ghost fd (gz_bytes (b ++ sb)) s0)).
  { rewrite Ec. unfold writev_resW. rewrite Gf.
    change (bytes_of (b ++ sb)) with (gz_bytes (b ++ sb)).
    replace (rw_pos_einvalb (Z_to_bv 64 (zlen C1)) (Z.of_nat (length (gz_bytes (b ++ sb))))) with false.
    2:{ symmetry. unfold rw_pos_einvalb. rewrite unsigned_lit by (unfold zlen in *; lia). apply Z.ltb_ge.
        rewrite gz_bytes_length. unfold zlen in *. lia. }
    unfold len_word. rewrite gz_bytes_length. rewrite unsigned_lit by (unfold zlen in *; lia). reflexivity. }
  unfold mg_wvF.
  eapply SALL_bind with (Q := fun r s => r = zlen (b ++ sb) /\ s = write_ghost fd (gz_bytes (b ++ sb)) s0).
  - unfold g_sys_writevFW. apply SALL_get. intros s1.
    eapply SALL_pre with (Inv := fun s => s = s0 /\ s1 = s0); [intros s [-> ->]; split; reflexivity|].
    intros s [-> ->].
    destruct (fd_rangeb fd && (1 <=? zlen (concat (iov_start b sb))) && (zlen (concat (iov_start b sb)) <=? 0x7ffff000)
              && Nat.leb 1 (length (iov_start b sb)) && Nat.leb (length (iov_start b sb)) 1024); [| exact I].
    rewrite Ewv.
    eapply (SALL_bind (fun s => s = s0)) with (Q := fun v s => v = zlen (b ++ sb) /\ s = s0); [| | reflexivity].
    + apply SALL_sys. intros s rsp v -> Hd. destruct (dec_isW_Some _ _ _ _ Hd) as [-> _]. split; reflexivity.
    + intros v. apply SALL_pure_l. intros ->.
      eapply SALL_bind with (Q := fun _ s => s = write_ghost fd (gz_bytes (b ++ sb)) s0);
        [apply SALL_put; intros s _; reflexivity|].
      intros []. apply SALL_ret. intros s ->. split; reflexivity.
  - intros r. apply SALL_pure_l. intros ->. rewrite zlen_app'. rewrite Z.eqb_refl. cbv iota.
    apply SALL_ret. intros s ->. split; [exact Hw1|].
    split; [exact Fq|]. split; [exact Dq|].
    unfold write_ghost. unfold gfd in Gf. rewrite Gf. reflexivity.
Qed.

(** fwrite of [bs] on a write FILE: [|bs|], the FILE's bytes become [C ++ bs]. *)
Theorem mg_fwrite_wf : forall (s0 : GSt) (f : mfile) (i : Fs.ino) (C bs : list Z),
  wfF s0 f i C -> zlen (C ++ bs) < 2 ^ 62 ->
  SALL (fun s => s = s0) (mg_fwrite f bs)
    (fun r s => fst r = zlen bs /\ wfF s (snd r) i (C ++ bs) /\ mf_fd (snd r) = mf_fd f /\ mf_ptr (snd r) = mf_ptr f
                /\ fq i s0 s /\ dq (mf_fd f) s0 s /\ gs_p s = gs_p s0).
Proof.
  intros s0 f i C bs (Hwr & C1 & Hw & -> & Hb) Hl. unfold mg_fwrite.
  rewrite !zlen_app' in Hl.
  destruct (FBUFSIZ - zlen (mf_buf f) <? zlen bs) eqn:Eo.
  - apply Z.ltb_lt in Eo.
    assert (Hne : mf_buf f ++ bs <> []).
    { intros E. apply (f_equal zlen) in E. rewrite zlen_app' in E. change (zlen (@nil Z)) with 0 in E.
      pose proof (zlen_app' [] (mf_buf f)) as X. unfold zlen in *. lia. }
    eapply SALL_bind; [apply (mg_wvF_wf s0 (mf_fd f) i C1 (mf_buf f) bs Hw Hne); rewrite zlen_app'; lia|].
    intros []. apply SALL_ret. intros s (Hw' & Fq & Dq & Hp). cbn [fst snd].
    split; [reflexivity|]. split.
    + split; [exact Hwr|]. exists (C1 ++ mf_buf f ++ bs). split; [exact Hw'|].
      split; [cbn [mf_buf mf_with_buf]; rewrite app_nil_r, app_assoc; reflexivity|].
      cbn [mf_buf mf_with_buf]. change (zlen (@nil Z)) with 0. unfold FBUFSIZ. lia.
    + split; [reflexivity|]. split; [reflexivity|]. split; [exact Fq|]. split; [exact Dq| exact Hp].
  - apply Z.ltb_ge in Eo. apply SALL_ret. intros s ->. cbn [fst snd]. split; [reflexivity|]. split.
    + split; [exact Hwr|]. exists C1. split; [exact Hw|].
      split; [cbn [mf_buf mf_with_buf]; rewrite app_assoc; reflexivity|].
      cbn [mf_buf mf_with_buf]. rewrite zlen_app'. lia.
    + split; [reflexivity|]. split; [reflexivity|]. split; [apply fq_refl|]. split; [apply dq_refl| reflexivity].
Qed.

(** close(fd) at the syscall, fd >= 0: the files kept, the other fds kept; 0 removes fd. *)
Lemma g_close_keep : forall (s1 : GSt) (fd : Z), 0 <= fd ->
  SALL (fun s => s = s1) (g_sys_close fd)
    (fun v s => gs_fs s = gs_fs s1 /\ dq fd s1 s /\ (v = 0 -> fd_lookup (gs_fds s) (Z_to_bv 64 fd) = None)
                /\ gs_p s = gs_p s1).
Proof.
  intros s1 fd Hfd. unfold g_sys_close. cbv zeta. replace (fd =? -1) with false by (symmetry; apply Z.eqb_neq; lia).
  cbn [orb]. destruct (fd_rangeb fd); [| apply SALL_unr].
  eapply SALL_bind with (Q := fun _ s => s = s1); [apply SALL_sys; intros s rsp a Hs _; exact Hs|].
  intros v. destruct (v =? 0) eqn:Ev; cbv iota.
  - eapply SALL_bind with (Q := fun _ s => s = close_ghost fd s1); [apply SALL_upd; intros s ->; reflexivity|].
    intros []. apply SALL_ret. intros s ->. split; [reflexivity|]. split.
    + intros k Hk. unfold close_ghost. cbn [gs_fds set_ghost]. rewrite fd_lookup_remove.
      destruct (bv_eqb (Z_to_bv 64 fd) k) eqn:E; [apply bv_eqb_eq in E; congruence| reflexivity].
    + split; [| reflexivity]. intros _. unfold close_ghost. cbn [gs_fds set_ghost]. rewrite fd_lookup_remove, bv_eqb_refl.
      reflexivity.
  - apply SALL_ret. intros s ->. split; [reflexivity|]. split; [apply dq_refl|]. split; [| reflexivity].
    intros E. apply Z.eqb_neq in Ev. contradiction.
Qed.

(** fclose of a write FILE: the inode [i] holds the FILE's bytes.         m17: by inode (was the name's lookup). *)
Theorem mg_fclose_wf : forall (s0 : GSt) (f : mfile) (i : Fs.ino) (C : list Z),
  wfF s0 f i C -> 0 <= mf_fd f -> zlen C < 2 ^ 62 ->
  SALL (fun s => s = s0) (mg_fclose f)
    (fun r s => fs_ino_data (gs_fs s) i = gz_bytes C /\ fq i s0 s /\ dq (mf_fd f) s0 s
                /\ (r = 0 -> fd_lookup (gs_fds s) (Z_to_bv 64 (mf_fd f)) = None)).
Proof.
  intros s0 f i C (Hwr & C1 & Hw & -> & Hb) Hfd Hl. unfold mg_fclose.
  eapply SALL_bind with (Q := fun _ s => wfile s (mf_fd f) i (C1 ++ mf_buf f) /\ fq i s0 s /\ dq (mf_fd f) s0 s).
  { destruct (zlen (mf_buf f) =? 0) eqn:Ez; cbv iota.
    - apply SALL_ret. intros s ->. apply Z.eqb_eq in Ez.
      destruct (mf_buf f); [| unfold zlen in Ez; cbn in Ez; lia].
      rewrite app_nil_r. split; [exact Hw|]. split; [apply fq_refl| apply dq_refl].
    - rewrite Hwr. cbv iota.
      assert (Hne : mf_buf f ++ [] <> []).
      { rewrite app_nil_r. intros E. rewrite E in Ez. discriminate Ez. }
      eapply SALL_mono; [apply (mg_wvF_wf s0 (mf_fd f) i C1 (mf_buf f) [] Hw Hne); rewrite app_nil_r; rewrite zlen_app' in Hl; lia|].
      intros a s (Hw' & Fq & Dq & _). rewrite app_nil_r in Hw'. split; [exact Hw'|]. split; [exact Fq| exact Dq]. }
  intros [].
  apply SALL_point. intros s1 (Hw1 & Fq1 & Dq1).
  eapply SALL_bind; [exact (g_close_keep s1 (mf_fd f) Hfd)|].
  intros r. cbv beta. apply SALL_point. intros s2 (Fs2 & Dq2 & Hr2 & _).
  eapply SALL_bind with (Q := fun _ s => gq s2 s); [apply SALL_pre with (Inv := gq s2); [intros s ->; apply gq_refl| apply g_free_gq]|].
  intros a. apply SALL_ret. intros s [E1 E2].
  pose proof Hw1 as (_ & Fp1 & _).
  split; [rewrite E2, Fs2; exact Fp1|]. split.
  { split; [intros q; rewrite E2, Fs2; exact (proj1 Fq1 q)| intros j Hj; rewrite E2, Fs2; exact (proj2 Fq1 j Hj)]. }
  split.
  { intros k Hk. rewrite E1, (Dq2 k Hk). exact (Dq1 k Hk). }
  intros Er. rewrite E1. apply Hr2. destruct (r =? 0) eqn:E; [apply Z.eqb_eq in E; exact E| discriminate Er].
Qed.

(** stderr's output (Spec/Stdio's writev on fd 2) leaves the state unchanged. *)
Lemma stdio_writev_keep : forall (s0 : GSt) (fd : Z) (b sb : list Z),
  SALL (fun s => s = s0) (stdio_writev fd b sb) (fun _ s => s = s0).
Proof.
  intros s0 fd b sb. unfold stdio_writev. generalize (iov_start b sb) as iovs0. intros iovs0.
  generalize (WV_FUEL iovs0) as n. intros n. revert iovs0.
  induction n as [|n IH]; intros iovs; cbn [mloop]; [apply SALL_unr|].
  eapply SALL_bind with (Q := fun _ s => s = s0).
  - unfold wv_body. eapply SALL_bind with (Q := fun _ s => s = s0); [apply SALL_sys; intros s rsp a Hs _; exact Hs|].
    intros k. destruct (k =? iov_total iovs); apply SALL_ret; intros s Hs; exact Hs.
  - intros [iovs'|[]]; [apply IH| apply SALL_ret; intros s Hs; exact Hs].
Qed.

Lemma stderr_pieces_keep : forall (s0 : GSt) (ps : list (list Z)) (b : list Z),
  SALL (fun s => s = s0) (stderr_pieces b ps) (fun _ s => s = s0).
Proof.
  intros s0 ps. induction ps as [|p0 ps IH]; intros b; cbn [stderr_pieces]; [apply SALL_ret; intros s Hs; exact Hs|].
  destruct (INTERNAL_BUFSIZ - zlength b <? zlength p0); [| apply IH].
  eapply SALL_bind; [apply stdio_writev_keep|]. intros []. apply IH.
Qed.

Lemma stderr_fprintf_keep : forall (s0 : GSt) (ps : list (list Z)),
  SALL (fun s => s = s0) (stderr_fprintf ps) (fun _ s => s = s0).
Proof.
  intros s0 ps. unfold stderr_fprintf. eapply SALL_bind; [apply stderr_pieces_keep|]. intros b. apply stdio_writev_keep.
Qed.

Lemma stderr_fwrite_keep : forall (s0 : GSt) (sb : list Z),
  SALL (fun s => s = s0) (stderr_fwrite sb) (fun _ s => s = s0).
Proof.
  intros s0 sb. unfold stderr_fwrite. destruct (0 <? zlength sb); [apply stdio_writev_keep| apply SALL_ret; intros s Hs; exact Hs].
Qed.

Lemma mg_perror_keep : forall (s0 : GSt) (strerror : Z -> list Z) (msg : list Z) (e : Z),
  SALL (fun s => s = s0) (mg_perror strerror msg e) (fun _ s => s = s0).
Proof.
  intros s0 strerror msg e. unfold mg_perror.
  eapply SALL_bind with (Q := fun _ s => s = s0).
  { destruct (zlen msg =? 0); [apply SALL_ret; intros s Hs; exact Hs|].
    eapply SALL_bind; [apply stderr_fwrite_keep|]. intros [].
    eapply SALL_bind; [apply stderr_fwrite_keep|]. intros []. apply stderr_fwrite_keep. }
  intros []. eapply SALL_bind; [apply stderr_fwrite_keep|]. intros []. apply stderr_fwrite_keep.
Qed.

End StdioF.
