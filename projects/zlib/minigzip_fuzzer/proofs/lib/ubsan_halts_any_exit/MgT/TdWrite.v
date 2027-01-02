(** * MgT.TdWrite —         (minigzip S3's TD facts, 2026-11-03): a write FILE's writev and fwrite.

    - [g_sys_writevFW_spec]: GzStdioMg's writev on a write-only fd at or before its file's end, with the vector's
      total ending by 2^63 - 1: lps writes every byte ([Lib.Nodes.writev_res]), the ghost moves as lps
      ([write_ghost]);
    - [mg_wvF_spec]: __stdio_write's writev of the buffered bytes and the new ones: defined, the ghost written;
    - [tdW_fwrite]: S3's TD_fwrite on        's [wfF] FILE, its fd in range and [bs] within writev's cap.
    A write-only fd holds an inode (State.FdFileW), whose bytes are [Fs.fs_ino_data]; a write sets them
    ([Fs.fs_set_ino_data]) and keeps every name. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep Stdio.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW GzStdioMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgWFile MgStdioF.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW TdNodes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma mspec_put : forall {St} (P : @assn St) (s' : St) (Q : unit -> @assn St),
  (forall s mo, P s mo -> Q tt s' mo) -> mspec P (mput s') Q.
Proof. intros St P s' Q H s mo HP. cbn. exact (H s mo HP). Qed.

(** A write keeps the ghost's shape. *)
Lemma gwf_write_ghost : forall fd bs s, gwf s -> gwf (write_ghost fd bs s).
Proof.
  intros fd bs s [Hn [Hs Hc]]. unfold write_ghost.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [[]|]; try exact (conj Hn (conj Hs Hc));
    (split; [apply nodup_insert; exact Hn| split; [exact Hs| apply chan_insert; exact Hc]]).
Qed.

(** lps's writev of a nonempty vector on a write-only fd, within the position bound. *)
Lemma writev_res_W : forall fd bs mo eff mo' p off,
  bs <> [] -> fd_lookup (m_fds mo) (wz fd) = Some (FdFileW p off) ->
  rw_pos_einvalb off (Z.of_nat (length bs)) = false -> writev_res fd bs mo eff mo' ->
  eff = eff0 (len_word bs)
  /\ mo' = with_fds (fd_insert (m_fds mo) (wz fd) (FdFileW p (off + len_word bs)))
                    (with_fs (fs_set_ino_data (m_fs mo) p (file_write (fs_ino_data (m_fs mo) p) off bs)) mo).
Proof.
  intros fd bs mo eff mo' p off Hne Hl He H. unfold writev_res in H. cbv zeta in H. rewrite Hl in H.
  destruct bs as [|b bs']; [contradiction|]. rewrite He in H. exact H.
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma zlen_concat_iov : forall b s, zlen (concat (iov_start b s)) = zlen b + zlen s.
Proof.
  intros b s. unfold iov_start, zlen. destruct b as [|x b]; cbn [concat]; rewrite ?length_app; cbn [length]; lia.
Qed.

Lemma length_iov : forall b s, (1 <= length (iov_start b s) <= 2)%nat.
Proof. intros b s. unfold iov_start. destruct b; cbn [length]; lia. Qed.

(** writev of [bufs] on a write-only fd at or before its file's end: every byte, at the offset. *)
Lemma g_sys_writevFW_spec : forall X fd bufs s0 p off data,
  fd_rangeb fd = true -> gfd s0 fd = Some (FdFileW p off) -> fs_ino_data (gs_fs s0) p = data ->
  bv_unsigned off <= Z.of_nat (length data) -> bv_unsigned off + zlen (concat bufs) <= 2 ^ 63 - 1 ->
  1 <= zlen (concat bufs) <= 0x7ffff000 -> (1 <= length bufs <= 1024)%nat ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_writevFW fd bufs)
        (fun v s mo => own_g X s mo /\ v = zlen (concat bufs) /\ s = write_ghost fd (bytes_of (concat bufs)) s0).
Proof.
  intros X fd bufs s0 p off data Hr Hlk Hfs Hoff Hend Hn Hl. unfold g_sys_writevFW.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  assert (Hc : fd_rangeb fd && (1 <=? zlen (concat bufs)) && (zlen (concat bufs) <=? 0x7ffff000)
               && Nat.leb 1 (length bufs) && Nat.leb (length bufs) 1024 = true).
  { rewrite Hr. replace (1 <=? zlen (concat bufs)) with true by (symmetry; apply Z.leb_le; lia).
    replace (zlen (concat bufs) <=? 0x7ffff000) with true by (symmetry; apply Z.leb_le; lia).
    replace (Nat.leb 1 (length bufs)) with true by (symmetry; apply Nat.leb_le; lia).
    replace (Nat.leb (length bufs) 1024) with true by (symmetry; apply Nat.leb_le; lia). reflexivity. }
  rewrite Hc.
  set (bb := bytes_of (concat bufs)) in *.
  assert (Hlen : Z.of_nat (length bb) = zlen (concat bufs)) by (apply mf_len_bytes_of).
  assert (Hein : rw_pos_einvalb off (Z.of_nat (length bb)) = false).
  { unfold rw_pos_einvalb. apply Z.ltb_ge. lia. }
  assert (Hres : writev_resW s0 fd bb = Some (bv_unsigned (len_word bb), write_ghost fd bb s0)).
  { unfold writev_resW. rewrite Hlk, Hein. reflexivity. }
  rewrite Hres.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  unfold gfd in Hlk.
  assert (Hbb : bb <> []).
  { intros E. rewrite E in Hlen. cbn [length Z.of_nat] in Hlen. lia. }
  assert (Hsafe : nsafe (NWritevF fd (map bytes_of bufs)) mo2).
  { cbn [nsafe]. rewrite EF, Hlk, EFS, Hfs.
    assert (Ecc : concat (map bytes_of bufs) = bb) by (unfold bb, bytes_of; rewrite concat_map; reflexivity).
    rewrite Ecc. destruct (modeled_file_gap data off bb) eqn:G; [reflexivity|].
    exfalso. pose proof (file_gap_in_range data off bb) as Hg. rewrite G in Hg.
    cbn [negb] in Hg. assert (0 <= rw_bytes_max) by (unfold rw_bytes_max; lia). specialize (Hg ltac:(lia)).
    discriminate Hg. }
  assert (Elw : bv_unsigned (len_word bb) = zlen (concat bufs)).
  { unfold len_word. rewrite unsigned_lit by lia. exact Hlen. }
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v = zlen (concat bufs)
                                 /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) (FdFileW p (off + len_word bb)%bv))
                                              (fs_set_ino_data (gs_fs s0) p (file_write data off bb))) (gs_p s0) mo).
  - apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs Hst.
    pose proof Hst as (_ & Hw).
    assert (Ecc : concat (map bytes_of bufs) = bb) by (unfold bb, bytes_of; rewrite concat_map; reflexivity).
    rewrite Ecc in Hw.
    destruct (writev_res_W fd bb mo2 rsp mo' p off Hbb ltac:(rewrite EF; exact Hlk) Hein Hw) as [-> Emo].
    exists (zlen (concat bufs)). split; [rewrite <- Elw; apply dec_isW_eff0u|].
    split; [reflexivity|]. split; [reflexivity|].
    eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| subst mo'; reflexivity
                       | subst mo'; cbn [m_fds with_fds with_fs]; rewrite EF; reflexivity
                       | subst mo'; cbn [m_fs with_fds with_fs fsst_image m_fsys]; rewrite ?EFS, ?Hfs; reflexivity].
  - intros v. apply mspec_pointwise. intros s mo (-> & -> & H).
    eapply mspec_bind with (Q1 := fun _ s' mo' => s' = write_ghost fd bb s0 /\ mo' = mo).
    + apply mspec_put. intros s' mo' [-> ->]. split; reflexivity.
    + intros u. apply mspec_ret. intros s' mo' [-> ->]. split; [|split; reflexivity].
      unfold own_g, write_ghost. rewrite Hlk, Hfs. exact H.
Qed.

(** __stdio_write's writev of the buffered bytes [b] and [s] on a write FILE's fd at its file's end. *)
Lemma mg_wvF_spec : forall X fd b s s0 p C,
  fd_rangeb fd = true -> wfile s0 fd p C -> 1 <= zlen b + zlen s <= 0x7ffff000 ->
  mspec (fun st mo => st = s0 /\ GR X st mo) (mg_wvF fd b s)
        (fun _ st mo => GR X st mo /\ st = write_ghost fd (bytes_of (b ++ s)) s0).
Proof.
  intros X fd b s s0 p C Hr (Hg & Hf & HC) Hn. unfold mg_wvF.
  pose proof (zlen_concat_iov b s) as Ez. pose proof (length_iov b s) as El.
  assert (Ecat : concat (iov_start b s) = b ++ s) by (unfold iov_start; destruct b; cbn [concat]; rewrite ?app_nil_r; reflexivity).
  eapply mspec_bind with (Q1 := fun v st mo => GR X st mo /\ v = zlen b + zlen s /\ st = write_ghost fd (bytes_of (b ++ s)) s0).
  - intros st mo [-> [Ho Hw]].
    pose proof (g_sys_writevFW_spec X fd (iov_start b s) s0 p (wz (zlen C)) (gz_bytes C) Hr Hg Hf) as Hs.
    assert (HC0 : 0 <= zlen C) by (unfold zlen; lia).
    assert (Eu : bv_unsigned (wz (zlen C)) = zlen C) by (apply unsigned_lit; lia).
    assert (Ed : Z.of_nat (length (gz_bytes C)) = zlen C) by (unfold gz_bytes, zlen; rewrite length_map; reflexivity).
    rewrite Eu, Ed, Ez in Hs.
    specialize (Hs ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)).
    eapply etwf_mono; [exact (Hs s0 mo (conj eq_refl Ho))|].
    intros [v st'] mo' H. cbn [fst snd] in H |- *. destruct H as (Ho' & -> & ->).
    rewrite Ecat in Ho' |- *. split; [split; [exact Ho'| apply gwf_write_ghost; exact Hw]|].
    split; [first [reflexivity | exact Ez | unfold zlen; rewrite length_app; lia]| reflexivity].
  - intros v. apply mspec_pointwise. intros st mo (H & -> & ->). rewrite Z.eqb_refl.
    apply mspec_ret. intros st' mo' [-> ->]. split; [exact H| reflexivity].
Qed.

(** S3's TD_fwrite: fwrite on a write FILE ([wfF]) whose fd is in range, of at most writev's cap less the buffer. *)
Lemma tdW_fwrite : forall (f : mfile) (s0 : GSt) (p : Fs.ino) (C bs : list Z),
  wfF s0 f p C -> fd_rangeb (mf_fd f) = true -> zlen bs <= 0x7ffff000 - FBUFSIZ ->
  tdW (fun s => s = s0) (mg_fwrite f bs) (fun _ _ => True).
Proof.
  intros f s0 p C bs (Hwr & C1 & Hwf & EC & Hb) Hr Hbs X. unfold mg_fwrite.
  apply mspec_if; intros Hc.
  - apply Z.ltb_lt in Hc. unfold FBUFSIZ in *.
    eapply mspec_seq.
    + eapply mspec_conseq; [apply (mg_wvF_spec X (mf_fd f) (mf_buf f) bs s0 p C1 Hr Hwf); unfold zlen in *; lia| |].
      * intros s mo [-> H]. split; [reflexivity| exact H].
      * intros u s mo [H _]. exact H.
    + intros u. apply mspec_ret. intros s mo H. split; [exact I| exact H].
  - apply mspec_ret. intros s mo [_ H]. split; [exact I| exact H].
Qed.

End WithCeiling.
