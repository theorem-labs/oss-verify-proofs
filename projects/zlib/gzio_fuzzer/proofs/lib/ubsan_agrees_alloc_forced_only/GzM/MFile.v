(* SPDX-License-Identifier: MIT *)
(** * GzM.MFile — the instance's file actions are safe while the ghost is lps's

    Each file action of [GzInst.GzSt] admits only lps's answer for the ghost, and is [munr] outside its guard.
    Here, for each, an [mspec] from [MOwn.own_g] (the ghost equal to lps's fd table and file system) and the
    action's guard facts: the node is safe, every answer lps gives decodes, and the ghost update the model makes
    is lps's, so [own_g] holds after it.
    - [g_sys_read_spec]: read at the end of an empty file (the read handle's), 0 and nothing read;
    - [g_sys_close_spec]: close of a fd in range, or of -1; [g_sys_close_spec_s] also says what the ghost
      becomes ([GzSt.close_ghost] when close returns 0);
    - [g_sys_lseek_spec]: lseek under [lseek_okb], the ghost as [lseek_res_g] says;
    - [g_sys_write_spec]: a write on the file's only proper write fd with room, the ghost by [GzSt.write_ghost];
    - [g_sys_fcntl_spec]: fcntl(fd, F_SETFD, _) ([g_sys_fcntl_spec_s]: the state as it was);
    - [g_sys_open_spec]: open of a plain name ([name_okb]) at O_RDONLY or a write-create word ([oflags_okb]),
      outside [GzSt.open_guard], with lps's lowest free fd in open's range: an errno, or that fd (then free) and
      [GzSt.open_ghost];
    - [g_unlinkat_spec]: unlinkat of a plain name outside [GzSt.unlink_guard]: an errno, or 0 and
      [GzSt.unlink_fs]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzH Require GzioHarness.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.GzM Require Import MStdio MOwn MDriver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma mf_file_read_nil : forall off count, file_read [] off count = [].
Proof. intros off count. rewrite file_read_unguarded. rewrite skipn_nil. apply firstn_nil. Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

Lemma own_g_node : forall X s mo n rsp mo' evs F' FS',
  own_g X s mo -> nstep n mo rsp mo' evs -> nsafe n mo -> (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo) ->
  m_fds mo' = F' -> m_fs mo' = FS' ->
  OWN X (Gg F' FS') (gs_p s) mo'.
Proof.
  intros X s mo n rsp mo' evs F' FS' Ho Hst Hs Hvm E1 E2.
  eapply OWN_after_node; [exact Ho| exact Hst| exact Hs| exact Hvm|].
  split; [exact (proj1 (OWN_G _ _ _ _ Ho))| split; assumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* read                                                                      *)
(* ------------------------------------------------------------------------- *)

(** the read fd's position plus [n] ends by 2^63 - 1, off lps's -EINVAL (which
    [dec_eof] refuses: GzSt reads only at the end of an empty file). *)
Definition rd_posb (s : GSt) (fd n : Z) : bool :=
  match gfd s fd with Some (FdFile _ off) => negb (rw_pos_einvalb off n) | _ => true end.

Lemma g_sys_read_spec : forall X fd n,
  mspec (fun s mo => own_g X s mo /\ fd_rangeb fd = true /\ 0 < n <= 0x7ffff000 /\ rd_emptyb s fd = true
                     /\ rd_posb s fd n = true)
        (g_sys_read fd n) (fun r s mo => own_g X s mo /\ r = (0, [])).
Proof.
  intros X fd n. unfold g_sys_read.
  eapply mspec_bind; [apply mspec_get|]. intros s0.
  apply mspec_pointwise. intros s1 mo1 [-> (Ho & Hr & Hn & He & Hpb)].
  assert (Hc : fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) && rd_emptyb s1 fd = true).
  { rewrite Hr, He. replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia).
    replace (n <=? 0x7ffff000) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  rewrite Hc.
  unfold rd_emptyb, gfd in He.
  destruct (fd_lookup (gs_fds s1) (wz fd)) as [e|] eqn:Hg; [|discriminate].
  destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0| |sk|pid pw|rd wr| |si ss st|ctx|fam|ai af]; try discriminate.
  destruct (fs_lookup (gs_fs s1) p0) as [[|b d]|] eqn:Hfs; try discriminate.
  unfold rd_posb, gfd in Hpb. rewrite Hg in Hpb. apply negb_true_iff in Hpb.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  set (e' := FdFile p0 (off0 + len_word (@nil byte))%bv).
  eapply mspec_bind with (Q1 := fun _ s mo => s = s1 /\ mo = mo1).
  { unfold pick_z. eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [H _]. exact H. }
  intros B.
  eapply mspec_bind with (Q1 := fun _ s mo => s = s1 /\ OWN X (Gg (fd_insert (gs_fds s1) (wz fd) e') (gs_fs s1)) (gs_p s1) mo).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
    pose proof (nstep_dec_read fd B n mo1 rsp mo' evs ltac:(lia) Hst) as (_ & a & Hdec & Ha).
    assert (Hlk : fd_lookup (m_fds mo1) (wz fd) = Some (FdFile p0 off0)) by (rewrite EF; exact Hg).
    destruct a as [err|bs].
    - exfalso. destruct Ha as (_ & [(_ & H)|[(_ & H)|[(_ & q & o & [H|H])|(_ & q & o & H & Hq)]]]);
        rewrite Hlk in H; try discriminate H.
      injection H as <- <-. rewrite Hpb in Hq. discriminate Hq.
    - destruct Ha as (q & o & data & Hlk' & Hfs' & Hbs & Emo).
      rewrite Hlk in Hlk'. injection Hlk' as <- <-.
      rewrite EFS, Hfs in Hfs'. injection Hfs' as <-.
      rewrite mf_file_read_nil in Hbs. subst bs.
      exists tt. split; [unfold dec_eof; rewrite Hdec; reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact I| subst mo'; reflexivity| |].
      + subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity.
      + subst mo'. cbn [m_fs with_fds]. exact EFS. }
  intros u. eapply mspec_bind with (Q1 := fun _ s mo => own_g X s mo).
  { apply mspec_upd'. intros s mo [-> H]. unfold own_g, read_ghost. rewrite Hg. cbn [gs_p gs_fds gs_fs set_ghost].
    exact H. }
  intros u'. apply mspec_ret. intros s mo H. split; [exact H| reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* close, fcntl                                                              *)
(* ------------------------------------------------------------------------- *)

Lemma g_sys_close_spec : forall X fd, (fd = -1 \/ fd_rangeb fd = true) ->
  mspec (own_g X) (g_sys_close fd) (fun _ => own_g X).
Proof.
  intros X fd Hfd. unfold g_sys_close. cbv zeta.
  set (k := if fd =? -1 then 2 ^ 32 - 1 else fd).
  assert (Hc : (fd =? -1) || fd_rangeb fd = true).
  { destruct Hfd as [->|H]; [reflexivity| rewrite H; apply orb_true_r]. }
  rewrite Hc.
  assert (Hnode : forall mo rsp mo' evs,
            nstep (if fd =? -1 then NCloseNeg else NClose fd) mo rsp mo' evs ->
            (rsp = eff0 (wz 0) /\ mo' = with_fds (fd_remove (m_fds mo) (wz k)) mo)
            \/ (rsp = efferr EBADF /\ mo' = mo)).
  { intros mo rsp mo' evs Hst. unfold k. destruct (fd =? -1).
    - destruct Hst as [_ H]. destruct (fd_lookup (m_fds mo) (wz (2 ^ 32 - 1))); destruct H as [-> ->]; [left| right]; auto.
    - destruct Hst as (_ & _ & H). destruct (fd_lookup (m_fds mo) (wz fd)); destruct H as [-> ->]; [left| right]; auto. }
  eapply mspec_bind with (Q1 := fun v s mo => (v = 0 /\ OWN X (Gg (fd_remove (gs_fds s) (wz k)) (gs_fs s)) (gs_p s) mo)
                                              \/ (v <> 0 /\ own_g X s mo)).
  - apply mspec_sys. intros s mo Ho. split; [destruct (fd =? -1); exact I|]. intros rsp mo' evs Hst.
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    destruct (Hnode mo rsp mo' evs Hst) as [(-> & Emo)|(-> & ->)].
    + exists 0. split; [apply dec_rz_val; [lia| reflexivity]|]. left. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| destruct (fd =? -1); exact I| subst mo'; reflexivity| |].
      * subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity.
      * subst mo'. cbn [m_fs with_fds]. exact EFS.
    + exists (- EBADF). split; [apply dec_rz_err; unfold EBADF; lia|]. right. split; [unfold EBADF; lia| exact Ho].
  - intros v. apply mspec_pointwise. intros s mo H.
    destruct H as [(-> & H)|(Hv & H)].
    + replace (0 =? 0) with true by reflexivity.
      eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo').
      * apply mspec_upd'. intros s' mo' [-> ->]. unfold own_g, close_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
      * intros u. apply mspec_ret. intros s' mo' H'. exact H'.
    + replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv).
      apply mspec_ret. intros s' mo' [-> ->]. exact H.
Qed.

(** The same, saying what the ghost becomes: the fd gone when close returns 0, unchanged otherwise. *)
Lemma g_sys_close_spec_s : forall X fd s0, (fd = -1 \/ fd_rangeb fd = true) ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_close fd)
        (fun r s mo => own_g X s mo
                       /\ ((r = 0 /\ s = close_ghost (if fd =? -1 then 2 ^ 32 - 1 else fd) s0) \/ (r <> 0 /\ s = s0))).
Proof.
  intros X fd s0 Hfd. unfold g_sys_close. cbv zeta.
  set (k := if fd =? -1 then 2 ^ 32 - 1 else fd).
  assert (Hc : (fd =? -1) || fd_rangeb fd = true).
  { destruct Hfd as [->|H]; [reflexivity| rewrite H; apply orb_true_r]. }
  rewrite Hc.
  assert (Hnode : forall mo rsp mo' evs,
            nstep (if fd =? -1 then NCloseNeg else NClose fd) mo rsp mo' evs ->
            (rsp = eff0 (wz 0) /\ mo' = with_fds (fd_remove (m_fds mo) (wz k)) mo)
            \/ (rsp = efferr EBADF /\ mo' = mo)).
  { intros mo rsp mo' evs Hst. unfold k. destruct (fd =? -1).
    - destruct Hst as [_ H]. destruct (fd_lookup (m_fds mo) (wz (2 ^ 32 - 1))); destruct H as [-> ->]; [left| right]; auto.
    - destruct Hst as (_ & _ & H). destruct (fd_lookup (m_fds mo) (wz fd)); destruct H as [-> ->]; [left| right]; auto. }
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\
                                  ((v = 0 /\ OWN X (Gg (fd_remove (gs_fds s) (wz k)) (gs_fs s)) (gs_p s) mo)
                                   \/ (v <> 0 /\ own_g X s mo))).
  - apply mspec_sys. intros s mo [Es Ho]. split; [destruct (fd =? -1); exact I|]. intros rsp mo' evs Hst.
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    destruct (Hnode mo rsp mo' evs Hst) as [(-> & Emo)|(-> & ->)].
    + exists 0. split; [apply dec_rz_val; [lia| reflexivity]|]. split; [exact Es|]. left. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| destruct (fd =? -1); exact I| subst mo'; reflexivity| |].
      * subst mo'. cbn [m_fds with_fds]. rewrite EF. reflexivity.
      * subst mo'. cbn [m_fs with_fds]. exact EFS.
    + exists (- EBADF). split; [apply dec_rz_err; unfold EBADF; lia|]. split; [exact Es|].
      right. split; [unfold EBADF; lia| exact Ho].
  - intros v. apply mspec_pointwise. intros s mo [Es H].
    destruct H as [(-> & H)|(Hv & H)].
    + replace (0 =? 0) with true by reflexivity.
      eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = close_ghost k s0).
      * apply mspec_upd'. intros s' mo' [-> ->]. split; [| rewrite Es; reflexivity].
        unfold own_g, close_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
      * intros u. apply mspec_ret. intros s' mo' [H' E']. split; [exact H'| left; split; [reflexivity| exact E']].
    + replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv).
      apply mspec_ret. intros s' mo' [-> ->]. split; [exact H| right; split; [exact Hv| exact Es]].
Qed.

(* ------------------------------------------------------------------------- *)
(* lseek                                                                     *)
(* ------------------------------------------------------------------------- *)

(** lseek's guard: a fd in range, an answer lps gives (an error or a new offset), and a write fd left proper. *)
Definition lseek_okb (s : GSt) (fd off whence : Z) : bool :=
  fd_rangeb fd && match seek_ghost s fd off whence with
                  | SkNone => false
                  | SkErr _ => true
                  | SkTo r e' => negb (is_wfd s fd)
                                 || wr_roomb (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s) fd 0
                  end.

(** What lseek returns and leaves, from the ghost before it. *)
Definition lseek_res_g (s0 : GSt) (fd off whence v : Z) (s : GSt) : Prop :=
  match seek_ghost s0 fd off whence with
  | SkErr e => v = - e /\ s = s0
  | SkTo r e' => v = bv_unsigned r /\ s = set_ghost (fd_insert (gs_fds s0) (wz fd) e') (gs_fs s0) s0
  | SkNone => False
  end.

Lemma mf_dec_exact_err : forall e, 1 <= e <= 4095 -> dec_exact (- e) (efferr e) = Some (- e).
Proof. intros e He. unfold dec_exact, efferr. rewrite dec_ret_eff0, ret_z_errno by exact He. rewrite Z.eqb_refl. reflexivity. Qed.

Lemma mf_dec_exact_val : forall d, 0 <= d < 2 ^ 63 ->
  dec_exact (bv_unsigned (wz d)) (eff0 (wz d)) = Some (bv_unsigned (wz d)).
Proof.
  intros d Hd. unfold dec_exact. rewrite dec_ret_eff0, ret_z_lit by lia. rewrite unsigned_lit by lia.
  rewrite Z.eqb_refl. reflexivity.
Qed.

Lemma g_sys_lseek_spec : forall X fd off whence s0,
  mspec (fun s mo => s = s0 /\ own_g X s mo /\ lseek_okb s0 fd off whence = true) (g_sys_lseek fd off whence)
        (fun v s mo => own_g X s mo /\ lseek_res_g s0 fd off whence v s).
Proof.
  intros X fd off whence s0. unfold g_sys_lseek.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho & Hok)].
  unfold lseek_okb in Hok. apply andb_true_iff in Hok as [Hr Hm]. rewrite Hr. cbn [negb].
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  assert (Hsafe : fd_lookup (m_fds mo2) (wz fd) <> Some FdDir).
  { rewrite EF. intros Hd. unfold seek_ghost, gfd in Hm. rewrite Hd in Hm. cbn in Hm. discriminate. }
  unfold lseek_res_g. unfold seek_ghost, gfd in Hm |- *.
  destruct (fd_lookup (gs_fds s0) (wz fd)) as [e|] eqn:Hlk.
  2:{ (* a closed fd: -EBADF *)
    apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs (_ & Hl).
    unfold lseek_res in Hl. rewrite EF, Hlk in Hl. destruct Hl as [-> ->].
    exists (- EBADF). split; [apply mf_dec_exact_err; unfold EBADF; lia|]. split; [exact Ho| split; reflexivity]. }
  destruct (fe_file e) as [[p cur]|] eqn:Hfe; [|discriminate].
  destruct (fs_lookup (gs_fs s0) p) as [data|] eqn:Hfs; [|discriminate].
  destruct (lseek_base (wz whence) cur (len_word data)) as [base|] eqn:Hb; [|discriminate].
  destruct (lseek_dest base (wz off)) as [r|] eqn:Hd.
  - (* the new offset *)
    cbv zeta. rewrite Hm.
    pose proof Hd as Hd'. unfold lseek_dest in Hd'.
    destruct ((0 <=? bv_unsigned base + bv_signed (wz off)) && (bv_unsigned base + bv_signed (wz off) <? 2 ^ 63)) eqn:Hdd;
      [|discriminate]. injection Hd' as <-. apply andb_true_iff in Hdd as [Hd1 Hd2]. apply Z.leb_le in Hd1. apply Z.ltb_lt in Hd2.
    set (d := bv_unsigned base + bv_signed (wz off)) in *.
    set (e' := fe_at e (wz d)).
    eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ v = bv_unsigned (wz d)
                                   /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) e') (gs_fs s0)) (gs_p s0) mo).
    + apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs Hst.
      pose proof Hst as (_ & Hl).
      unfold lseek_res in Hl. rewrite EF, EFS, Hlk, Hfe, Hfs, Hb, Hd in Hl. destruct Hl as [-> Emo].
      exists (bv_unsigned (wz d)). split; [apply mf_dec_exact_val; lia|]. split; [reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| subst mo'; reflexivity| |].
      * subst mo'. cbn [m_fds with_fds]. reflexivity.
      * subst mo'. cbn [m_fs with_fds]. exact EFS.
    + intros v. apply mspec_pointwise. intros s mo (-> & -> & H).
      eapply mspec_bind with (Q1 := fun _ s' mo' => s' = set_ghost (fd_insert (gs_fds s0) (wz fd) e') (gs_fs s0) s0 /\ mo' = mo).
      * intros s1 mo1 [-> ->]. cbn. split; reflexivity.
      * intros u. apply mspec_ret. intros s' mo' [-> ->]. split; [exact H|]. split; reflexivity.
  - (* -EINVAL *)
    apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs (_ & Hl).
    unfold lseek_res in Hl. rewrite EF, EFS, Hlk, Hfe, Hfs, Hb, Hd in Hl. destruct Hl as [-> ->].
    exists (- EINVAL). split; [apply mf_dec_exact_err; unfold EINVAL; lia|]. split; [exact Ho| split; reflexivity].
Qed.

(* ------------------------------------------------------------------------- *)
(* write                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma mf_len_bytes_of : forall bs, Z.of_nat (length (bytes_of bs)) = zlen bs.
Proof. intros bs. unfold bytes_of, zlen. rewrite length_map. reflexivity. Qed.

Lemma mf_dec_exact_len : forall (bb : list byte) n, Z.of_nat (length bb) = n -> 0 <= n < 2 ^ 62 ->
  dec_exact n (eff0 (len_word bb)) = Some n.
Proof.
  intros bb n Hl Hn. unfold dec_exact. rewrite dec_ret_eff0. unfold len_word. rewrite Hl, ret_z_lit by lia.
  rewrite Z.eqb_refl. reflexivity.
Qed.

(** write of [bs] (at least one byte) on the file's only proper write fd, with room: all of it written, and the
    ghost moves as lps does ([write_ghost]). *)
Lemma g_sys_write_spec : forall X fd bs s0,
  mspec (fun s mo => s = s0 /\ own_g X s mo /\ fd_rangeb fd = true /\ 1 <= zlen bs /\ wr_roomb s0 fd (zlen bs) = true)
        (g_sys_write fd bs)
        (fun r s mo => own_g X s mo /\ r = zlen bs /\ s = write_ghost fd (bytes_of bs) s0).
Proof.
  intros X fd bs s0. unfold g_sys_write.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho & Hr & Hn & Hw)].
  assert (Hc : fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s0 fd (zlen bs) = true).
  { rewrite Hr, Hw. replace (1 <=? zlen bs) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  rewrite Hc.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  pose proof (mf_len_bytes_of bs) as Hlen.
  set (bb := bytes_of bs) in *.
  unfold wr_roomb, gfd in Hw.
  destruct (fd_lookup (gs_fds s0) (wz fd)) as [e|] eqn:Hlk; [|discriminate].
  destruct e as [ch|p off|p off|p off|p off| |sk|pid pw|rd wr| |si ss st|ctx|fam|ai af]; try discriminate.
  - (* a write fd at the file's end *)
    destruct (fs_lookup (gs_fs s0) p) as [data|] eqn:Hfs; [|discriminate].
    apply andb_true_iff in Hw as [Hw Honly]. apply andb_true_iff in Hw as [Hoff Hroom].
    apply Z.eqb_eq in Hoff. apply Z.ltb_lt in Hroom. unfold WFILE_MAX in Hroom.
    assert (Eoff : off = len_word data).
    { apply bv_eq. unfold len_word. rewrite unsigned_lit by lia. exact Hoff. }
    assert (Hsafe : nsafe (NWriteF fd bb) mo2).
    { cbn [nsafe]. rewrite EF, Hlk, EFS, Hfs, Eoff. apply append_opens_no_gap. }
    eapply mspec_bind with (Q1 := fun r s mo => s = s0 /\ r = zlen bs
                                   /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) (FdFileW p (off + len_word bb)%bv))
                                                (fs_set (gs_fs s0) p (file_write data off bb))) (gs_p s0) mo).
    + apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs Hst.
      pose proof Hst as (_ & Hl). unfold write_res in Hl. rewrite EF, Hlk, EFS, Hfs in Hl. destruct Hl as [-> Emo].
      exists (zlen bs). split; [apply mf_dec_exact_len; [exact Hlen| unfold zlen in *; lia]|].
      split; [reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| subst mo'; reflexivity| subst mo'; reflexivity| subst mo'; reflexivity].
    + intros r. apply mspec_pointwise. intros s mo (-> & -> & H).
      eapply mspec_bind with (Q1 := fun _ s' mo' => s' = write_ghost fd bb s0 /\ mo' = mo).
      * apply mspec_upd'. intros s' mo' [-> ->]. split; reflexivity.
      * intros u. apply mspec_ret. intros s' mo' [-> ->]. split; [|split; reflexivity].
        unfold own_g, write_ghost. rewrite Hlk, Hfs. exact H.
  - (* an append fd *)
    destruct (fs_lookup (gs_fs s0) p) as [data|] eqn:Hfs; [|discriminate].
    apply andb_true_iff in Hw as [Hw Honly]. apply andb_true_iff in Hw as [Hoff Hroom].
    apply Z.leb_le in Hoff. apply Z.ltb_lt in Hroom. unfold WFILE_MAX in Hroom.
    assert (Hsafe : nsafe (NWriteF fd bb) mo2) by (cbn [nsafe]; rewrite EF, Hlk; exact I).
    assert (Hein : rw_pos_einvalb off (Z.of_nat (length bb)) = false).
    { unfold rw_pos_einvalb. apply Z.ltb_ge. rewrite Hlen. unfold zlen in *. lia. }
    assert (Hcut : append_cut data bb = bb).
    { apply append_cut_fits. rewrite Hlen. unfold append_max_bytes, zlen in *. lia. }
    eapply mspec_bind with (Q1 := fun r s mo => s = s0 /\ r = zlen bs
                                   /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) (FdFileA p (append_new_pos data bb off)))
                                                (fs_set (gs_fs s0) p (file_write data (len_word data) bb))) (gs_p s0) mo).
    + apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs Hst.
      pose proof Hst as (_ & Hl). unfold write_res in Hl. rewrite EF, Hlk, EFS, Hfs, Hein in Hl.
      cbv iota in Hl. rewrite Hcut in Hl. destruct Hl as [-> Emo].
      exists (zlen bs). split; [apply mf_dec_exact_len; [exact Hlen| unfold zlen in *; lia]|].
      split; [reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| subst mo'; reflexivity| subst mo'; reflexivity| subst mo'; reflexivity].
    + intros r. apply mspec_pointwise. intros s mo (-> & -> & H).
      eapply mspec_bind with (Q1 := fun _ s' mo' => s' = write_ghost fd bb s0 /\ mo' = mo).
      * apply mspec_upd'. intros s' mo' [-> ->]. split; reflexivity.
      * intros u. apply mspec_ret. intros s' mo' [-> ->]. split; [|split; reflexivity].
        unfold own_g, write_ghost. rewrite Hlk, Hfs. exact H.
Qed.

Lemma g_sys_fcntl_spec : forall X fd (arg : Z), fd_rangeb fd = true ->
  mspec (own_g X) (g_sys_fcntl fd GzDefs.F_SETFD arg) (fun _ => own_g X).
Proof.
  intros X fd arg Hr. unfold g_sys_fcntl. rewrite Z.eqb_refl, Hr. cbn [andb].
  apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs (_ & -> & Heff).
  destruct (fd_lookup (m_fds mo) (wz fd)); subst rsp.
  - exists 0. split; [apply dec_rz_val; [lia| reflexivity]| exact Ho].
  - exists (- EBADF). split; [apply dec_rz_err; unfold EBADF; lia| exact Ho].
Qed.

(** The same, with the state as it was (fcntl changes only the model). *)
Lemma g_sys_fcntl_spec_s : forall X fd (arg : Z) s0, fd_rangeb fd = true ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_fcntl fd GzDefs.F_SETFD arg) (fun _ s mo => s = s0 /\ own_g X s mo).
Proof.
  intros X fd arg s0 Hr. unfold g_sys_fcntl. rewrite Z.eqb_refl, Hr. cbn [andb].
  apply mspec_sys. intros s mo Ho. split; [exact I|]. intros rsp mo' evs (_ & -> & Heff).
  destruct (fd_lookup (m_fds mo) (wz fd)); subst rsp.
  - exists 0. split; [apply dec_rz_val; [lia| reflexivity]| exact Ho].
  - exists (- EBADF). split; [apply dec_rz_err; unfold EBADF; lia| exact Ho].
Qed.

(* ------------------------------------------------------------------------- *)
(* open, unlinkat                                                            *)
(* ------------------------------------------------------------------------- *)

Lemma mf_openat_errnos_range : forall e, In e openat_errnos -> 1 <= e <= 4095.
Proof.
  intros e He. unfold openat_errnos, ENOMEM, EACCES, EMFILE, ENFILE in He.
  repeat (destruct He as [<- | He]; [lia|]). destruct He.
Qed.

Lemma mf_unlinkat_errnos_range : forall e, In e unlinkat_errnos -> 1 <= e <= 4095.
Proof.
  intros e He. unfold unlinkat_errnos, ENOMEM, EACCES, EPERM, EROFS, EBUSY, EOVERFLOW in He.
  repeat (destruct He as [<- | He]; [lia|]). destruct He.
Qed.

(** The names the model opens and removes: a plain name lps resolves in the working directory. *)
Definition name_okb (p : path) : bool :=
  negb (path_has_slash p) && negb (path_is_dirref p) && (1 <=? length p)%nat && (length p <=? NAME_MAX)%nat.

Lemma name_okb_spec : forall p, name_okb p = true ->
  path_has_slash p = false /\ path_is_dirref p = false /\ (1 <= length p)%nat /\ (length p <= NAME_MAX)%nat.
Proof.
  intros p H. unfold name_okb in H.
  apply andb_true_iff in H as [H H4]. apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply negb_true_iff in H1, H2. apply Nat.leb_le in H3, H4. auto.
Qed.

(** The flags the model opens with: O_RDONLY, or one of the write-create words (the ignored flags aside). *)
Definition oflags_okb (fl : Z) : bool :=
  (0 <=? fl) && (fl <? 2 ^ 64) && ((open_word fl =? 0) || wcreate_word (open_word fl)).

Lemma oflags_okb_spec : forall fl, oflags_okb fl = true ->
  0 <= fl < 2 ^ 64 /\ (open_word fl = 0 \/ wcreate_word (open_word fl) = true).
Proof.
  intros fl H. unfold oflags_okb in H.
  apply andb_true_iff in H as [H H3]. apply andb_true_iff in H as [H1 H2].
  apply Z.leb_le in H1. apply Z.ltb_lt in H2. split; [lia|].
  apply orb_true_iff in H3 as [H3|H3]; [left; apply Z.eqb_eq; exact H3| right; exact H3].
Qed.

(** The four write-create words, told apart. *)
Lemma wcf_ea0 : (excl_append_create_flags =? 0) = false. Proof. reflexivity. Qed.
Lemma wcf_ea_ec : (excl_append_create_flags =? excl_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_ea_a : (excl_append_create_flags =? append_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_a0 : (append_create_flags =? 0) = false. Proof. reflexivity. Qed.
Lemma wcf_a_ec : (append_create_flags =? excl_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_a_ea : (append_create_flags =? excl_append_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_ec0 : (excl_create_flags =? 0) = false. Proof. reflexivity. Qed.
Lemma wcf_ec_ea : (excl_create_flags =? excl_append_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_ec_a : (excl_create_flags =? append_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_wr0 : (wr_create_flags =? 0) = false. Proof. reflexivity. Qed.
Lemma wcf_wr_ec : (wr_create_flags =? excl_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_wr_ea : (wr_create_flags =? excl_append_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_wr_a : (wr_create_flags =? append_create_flags) = false. Proof. reflexivity. Qed.
Lemma wcf_xc_ea : is_excl_create excl_append_create_flags = false. Proof. reflexivity. Qed.
Lemma wcf_xc_a : is_excl_create append_create_flags = false. Proof. reflexivity. Qed.
Lemma wcf_xc_wr : is_excl_create wr_create_flags = false. Proof. reflexivity. Qed.

Ltac wcf :=
  rewrite ?Z.eqb_refl, ?wcf_ea0, ?wcf_ea_ec, ?wcf_ea_a, ?wcf_a0, ?wcf_a_ec, ?wcf_a_ea, ?wcf_ec0, ?wcf_ec_ea,
    ?wcf_ec_a, ?wcf_wr0, ?wcf_wr_ec, ?wcf_wr_ea, ?wcf_wr_a, ?wcf_xc_ea, ?wcf_xc_a, ?wcf_xc_wr in *;
  cbn [orb andb negb] in *.

(** Every answer lps gives to the model's open: an errno, or (when the ghost says the open can succeed) the lowest
    free fd bound to [open_entry], with the file system [open_fs] leaves. *)
Lemma open_node_ans : forall s mo p fl rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> name_okb p = true -> oflags_okb fl = true ->
  nstep (open_node p fl) mo rsp mo' evs ->
  (exists e, 1 <= e <= 4095 /\ rsp = efferr e /\ mo' = mo)
  \/ (open_okb s p fl = true /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None /\ rsp = eff0 (alloc_fd (m_fds mo))
      /\ m_fds mo' = fd_insert (m_fds mo) (alloc_fd (m_fds mo)) (open_entry p fl)
      /\ m_fs mo' = open_fs (m_fs mo) p fl /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo)).
Proof.
  intros s mo p fl rsp mo' evs EF EFS Hn Hf Hst.
  destruct (name_okb_spec p Hn) as (Hsl & Hdr & Hl1 & Hl2). destruct (oflags_okb_spec fl Hf) as [Hfr Hw].
  unfold open_okb, open_entry, open_fs, open_appendb. unfold open_word in *. rewrite <- EFS.
  revert Hst. unfold open_node.
  set (w := Z.ldiff fl open_ignored_flags) in *.
  assert (Ew : Z.ldiff fl open_ignored_flags = w) by reflexivity. clearbody w.
  destruct (Z.eqb_spec w 0) as [E0|E0]; intros Hst.
  - (* the read word: NOpen *)
    cbn [nstep] in Hst. destruct Hst as [_ Hst].
    assert (Hpm : (path_max <=? length p)%nat = false) by (apply Nat.leb_gt; unfold path_max, NAME_MAX in *; lia).
    rewrite Hpm in Hst. cbv iota in Hst.
    destruct p as [|c p']; [cbn [length] in Hl1; lia|]. cbv iota in Hst.
    unfold path_is_dirref in Hdr. apply orb_false_iff in Hdr as [Ed _]. rewrite Ed in Hst. cbv iota in Hst.
    destruct (fs_lookup (m_fs mo) (c :: p')) as [d|] eqn:El; cbv iota in Hst.
    + unfold open_result in Hst. cbv zeta in Hst.
      destruct Hst as [(e & Hin & -> & ->) | (Hlk & -> & ->)].
      * left. exists e. split; [exact (mf_openat_errnos_range e Hin)| split; reflexivity].
      * right. split; [reflexivity|]. split; [exact Hlk|]. split; [reflexivity|]. split; [reflexivity|].
        split; reflexivity.
    + destruct Hst as [-> ->]. left. exists ENOENT. split; [unfold ENOENT; lia| split; reflexivity].
  - (* a write-create word: NOpenF *)
    destruct Hw as [Hw|Hw]; [contradiction|].
    cbn [nstep] in Hst. rewrite Ew in Hst. clear Ew. unfold wcreate_res in Hst. cbv zeta in Hst. revert Hst.
    destruct (Z.eqb_spec w excl_append_create_flags) as [Ea|Ea];
      [| destruct (Z.eqb_spec w append_create_flags) as [Eb|Eb];
         [| destruct (is_excl_create w) eqn:Ec]]; intros Hst.
    4: (unfold wcreate_word in Hw; apply orb_true_iff in Hw as [Hw|Hw]; [| apply Z.eqb_eq in Hw; contradiction];
        apply orb_true_iff in Hw as [Hw|Hw]; [| apply Z.eqb_eq in Hw; contradiction];
        apply orb_true_iff in Hw as [Hw|Hw]; [| rewrite Ec in Hw; discriminate Hw];
        apply Z.eqb_eq in Hw; subst w).
    all: try subst w; wcf.
    all: destruct (fs_under (m_fs mo) p) eqn:Fu; cbn [negb andb] in *;
      [ injection Hst as -> -> _; left; eexists; split; [| split; reflexivity]; unfold EEXIST, EISDIR; lia |].
    (* excl: the name must be new *)
    1, 3: destruct (fs_lookup (m_fs mo) p) as [d|] eqn:Fl; cbv iota in Hst;
      [ injection Hst as -> -> _; left; eexists; split; [| split; reflexivity]; unfold EEXIST; lia |].
    all: destruct Hst as [(e & Hin & Hst) | (Hlk & Hst)]; injection Hst as -> -> _;
      [ left; exists e; split; [exact (mf_openat_errnos_range e Hin)| split; reflexivity]
      | right; split; [reflexivity|]; split; [exact Hlk|]; split; [reflexivity|]; split; [reflexivity|];
        split; reflexivity ].
Qed.

(** open(path, fl, mode) on a plain name, at the flags the model uses, outside the guard, with lps's lowest free
    fd in open's range: an errno and the ghost unchanged, or that fd with the ghost [open_ghost] makes. *)
Lemma g_sys_open_spec : forall X path fl mode s0,
  name_okb (bytes_of path) = true -> oflags_okb (Z.lor fl O_LARGEFILE) = true ->
  open_guard s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = false ->
  3 <= bv_unsigned (alloc_fd (gs_fds s0)) <= 4096 ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_open path fl mode)
        (fun v s mo => own_g X s mo
           /\ ((v = bv_unsigned (alloc_fd (gs_fds s0)) /\ open_okb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                /\ fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None
                /\ s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s0)
               \/ (- 4095 <= v < 0 /\ s = s0))).
Proof.
  intros X path fl mode s0 Hn Hf Hg Ha. unfold g_sys_open.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. rewrite Hg.
  set (p := bytes_of path) in *. set (fl' := Z.lor fl O_LARGEFILE) in *. clearbody p fl'.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\
      ((v = bv_unsigned (alloc_fd (gs_fds s0)) /\ open_okb s0 p fl' = true
        /\ fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None
        /\ OWN X (Gg (fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) (open_entry p fl')) (open_fs (gs_fs s0) p fl'))
               (gs_p s0) mo)
       \/ (- 4095 <= v < 0 /\ own_g X s mo))).
  - apply mspec_sys. intros s mo [-> ->].
    destruct (name_okb_spec p Hn) as (Hsl & Hdr & Hl1 & Hl2). destruct (oflags_okb_spec fl' Hf) as [Hfr Hw].
    assert (Hsafe : nsafe (open_node p fl') mo2).
    { unfold open_node. unfold open_word in Hw. destruct (Z.eqb_spec (Z.ldiff fl' open_ignored_flags) 0) as [E0|E0].
      - cbn [nsafe]. unfold path_is_dirref in Hdr. apply orb_false_iff in Hdr as [_ Hdd]. split; assumption.
      - cbn [nsafe]. destruct Hw as [Hw|Hw]; [contradiction|].
        split; [exact Hfr|]. split; [exact Hw|]. split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|].
        split; [exact Hl2|]. split; assumption. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst.
    destruct (open_node_ans s0 mo2 p fl' rsp mo' evs EF EFS Hn Hf Hst)
      as [(e & He & -> & ->) | (Hok & Hlk & -> & E1 & E2 & E3)].
    + exists (- e). split.
      * unfold dec_open_g. rewrite (dec_rz_err fd_ok e He).
        replace (- e <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
      * split; [reflexivity|]. right. split; [lia| exact Ho].
    + exists (bv_unsigned (alloc_fd (gs_fds s0))). split.
      * unfold dec_open_g. rewrite <- EF.
        assert (Hd : dec_rz fd_ok (eff0 (alloc_fd (m_fds mo2))) = Some (bv_unsigned (alloc_fd (m_fds mo2)))).
        { pose proof (dec_rz_val fd_ok (bv_unsigned (alloc_fd (m_fds mo2)))) as D.
          rewrite Z_to_bv_bv_unsigned in D. apply D; [rewrite EF; lia|].
          unfold fd_ok. rewrite EF. apply andb_true_iff. split; [apply Z.leb_le| apply Z.leb_le]; lia. }
        rewrite Hd. replace (bv_unsigned (alloc_fd (m_fds mo2)) <? 0) with false
          by (symmetry; apply Z.ltb_ge; rewrite EF; lia).
        rewrite EF in Hlk |- *. rewrite Hok, Z.eqb_refl, Hlk. reflexivity.
      * split; [reflexivity|]. left. split; [reflexivity|]. split; [exact Hok|].
        split; [rewrite <- EF; exact Hlk|].
        eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| exact E3| |].
        -- rewrite E1, EF. reflexivity.
        -- rewrite E2, EFS. reflexivity.
  - intros v. apply mspec_pointwise. intros s mo [Es H].
    destruct H as [(Ev & Hok & Hlk & H) | (Hv & H)].
    + replace (0 <=? v) with true by (symmetry; apply Z.leb_le; rewrite Ev; lia).
      eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = open_ghost p fl' v s0).
      * apply mspec_upd'. intros s' mo' [-> ->]. split; [| rewrite Es; reflexivity].
        unfold own_g, open_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. rewrite Es, Ev, Z_to_bv_bv_unsigned. exact H.
      * intros u. apply mspec_ret. intros s' mo' [H' E'].
        split; [exact H'| left; split; [exact Ev| split; [exact Hok| split; [exact Hlk| exact E']]]].
    + replace (0 <=? v) with false by (symmetry; apply Z.leb_gt; lia).
      apply mspec_ret. intros s' mo' [-> ->]. split; [exact H| right; split; [exact Hv| exact Es]].
Qed.

(** Every answer lps gives to the model's unlinkat outside the guard: an errno, or 0 with the file system
    [unlink_fs] leaves. *)
Lemma unlink_node_ans : forall mo p rmdir rsp mo' evs,
  nstep (NUnlinkat p rmdir) mo rsp mo' evs ->
  (exists e, 1 <= e <= 4095 /\ rsp = efferr e /\ mo' = mo)
  \/ (rsp = eff0 (wz 0) /\ m_fds mo' = m_fds mo /\ m_fs mo' = unlink_fs (m_fs mo) p rmdir
      /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo)).
Proof.
  intros mo p rmdir rsp mo' evs Hst. cbn [nstep] in Hst. unfold unlink_res in Hst. cbv zeta in Hst.
  unfold unlink_fs.
  (* model declines unlinkat of an implied directory for every flags value, and admits
     the refusals before the type test on an rmdir of a file *)
  destruct (fs_under (m_fs mo) p); [cbv iota in Hst; discriminate Hst|].
  - destruct (fs_lookup (m_fs mo) p).
    + destruct rmdir.
      * destruct Hst as [(e & Hin & Hst)|Hst]; injection Hst as -> -> _.
        -- left. exists e. split; [| split; reflexivity].
           unfold unlink_before_type_errnos, EROFS, ENOMEM, EOVERFLOW, EACCES, EPERM in Hin.
           repeat (destruct Hin as [<- | Hin]; [lia|]). destruct Hin.
        -- left. exists ENOTDIR. split; [unfold ENOTDIR; lia| split; reflexivity].
      * destruct (fd_names_path (m_fds mo) p); [discriminate Hst|].
        destruct Hst as [(e & Hin & Hst)|Hst]; injection Hst as -> -> _.
        -- left. exists e. split; [exact (mf_unlinkat_errnos_range e Hin)| split; reflexivity].
        -- right. split; [reflexivity|]. split; [reflexivity|]. split; reflexivity.
    + injection Hst as -> -> _. left. exists ENOENT. split; [unfold ENOENT; lia| split; reflexivity].
Qed.

(** unlinkat(AT_FDCWD, path, flags) on a plain name outside the guard: an errno and the ghost unchanged, or 0 with
    the file system [unlink_fs] leaves. *)
Lemma g_unlinkat_spec : forall X path flags s0,
  name_okb (bytes_of path) = true ->
  unlink_guard s0 (bytes_of path) (flags =? GzioHarness.AT_REMOVEDIR) = false ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_unlinkat path flags)
        (fun v s mo => own_g X s mo
           /\ ((v = 0 /\ s = set_ghost (gs_fds s0)
                                (unlink_fs (gs_fs s0) (bytes_of path) (flags =? GzioHarness.AT_REMOVEDIR)) s0)
               \/ (v < 0 /\ s = s0))).
Proof.
  intros X path flags s0 Hn Hg. unfold g_unlinkat.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. rewrite Hg.
  set (p := bytes_of path) in *. set (rmdir := flags =? GzioHarness.AT_REMOVEDIR) in *. clearbody p rmdir.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\
      ((v = 0 /\ OWN X (Gg (gs_fds s0) (unlink_fs (gs_fs s0) p rmdir)) (gs_p s0) mo) \/ (v < 0 /\ own_g X s mo))).
  - apply mspec_sys. intros s mo [-> ->].
    destruct (name_okb_spec p Hn) as (Hsl & Hdr & Hl1 & Hl2).
    assert (Hsafe : nsafe (NUnlinkat p rmdir) mo2).
    { cbn [nsafe]. split; [intros E; rewrite E in Hl1; cbn [length] in Hl1; lia|].
      split; [exact Hl2|]. split; [exact Hsl|]. split; [exact Hdr|].
      unfold unlink_guard in Hg. apply orb_false_iff in Hg as [Hu Hg]. rewrite EF, EFS. split; [exact Hu|].
      destruct rmdir; cbv iota in Hg |- *; [exact I| exact Hg]. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst.
    destruct (unlink_node_ans mo2 p rmdir rsp mo' evs Hst) as [(e & He & -> & ->) | (-> & E1 & E2 & E3)].
    + exists (- e). split; [exact (dec_rz_err zero_ok e He)|]. split; [reflexivity|]. right. split; [lia| exact Ho].
    + exists 0. split; [apply dec_rz_val; [lia| reflexivity]|]. split; [reflexivity|]. left. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| exact E3| |].
      * rewrite E1, EF. reflexivity.
      * rewrite E2, EFS. reflexivity.
  - intros v. apply mspec_pointwise. intros s mo [Es H].
    destruct H as [(-> & H) | (Hv & H)].
    + replace (0 =? 0) with true by reflexivity.
      eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) p rmdir) s0).
      * apply mspec_upd'. intros s' mo' [-> ->]. rewrite Es. split; [| reflexivity].
        unfold own_g. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
      * intros u. apply mspec_ret. intros s' mo' [H' E']. split; [exact H'| left; split; [reflexivity| exact E']].
    + replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      apply mspec_ret. intros s' mo' [-> ->]. split; [exact H| right; split; [exact Hv| exact Es]].
Qed.

End WithCeiling.
