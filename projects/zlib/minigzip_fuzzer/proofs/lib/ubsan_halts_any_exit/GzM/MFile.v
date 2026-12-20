(** * GzM.MFile — the instance's file actions are safe while the ghost is lps's (owner pc-inflate)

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
    - [g_sys_open_spec]: open of a /tmp name ([RelSpecT.tmp_okp]; #2049, was a plain name) at O_RDONLY or a
      write-create word ([oflags_okb]), outside [GzSt.open_guard], on a resolution the hub answers ([open_hubb]),
      with lps's lowest fd in open's range and free: an errno, or that fd and [GzSt.open_ghost];
    - [g_unlinkat_spec]: unlinkat of a /tmp name outside [GzSt.unlink_guard]: an errno, or 0 and
      [GzSt.unlink_fs]. *)

From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
(*          f1 (#2049): the hub's open / unlink relations and the /tmp name test *)
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Open Namei File.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import RelSpec RelSpecF RelSpecT OpenShort.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Prog KInv KStep KStepC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MStdio MOwn MDriver.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

Lemma mf_file_read_nil : forall off count, file_read [] off count = [].
Proof. intros off count. rewrite file_read_unguarded. rewrite skipn_nil. apply firstn_nil. Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** After a node whose new fd table / file system the ghost will take: [own_g] at the new ghost.  gz-st (move297):
    the node keeps the vm maps AND the kernel build (one equation of pairs), as MDriver's [OWN_after_node] now asks. *)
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

(** R1 (       's vendored lps): the read fd's position plus [n] ends by 2^63 - 1, off lps's -EINVAL (which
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
  destruct e as [ch|p0 off0|p0 off0|p0 off0|p0 off0|dp|sk|pid pw|rd wr|rd wr|si ss st|ctx|fam]; try discriminate.
  destruct (fs_ino_data (gs_fs s1) p0) as [|b d] eqn:Hfs; try discriminate.
  unfold rd_posb, gfd in Hpb. rewrite Hg in Hpb. apply negb_true_iff in Hpb.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  set (e' := FdFile p0 (off0 + len_word (@nil byte))%bv).
  eapply mspec_bind with (Q1 := fun _ s mo => s = s1 /\ mo = mo1).
  { unfold pick_z. eapply mspec_bind; [apply mspec_pick|]. intros bs. apply mspec_ret. intros s mo [H _]. exact H. }
  intros B.
  eapply mspec_bind with (Q1 := fun _ s mo => s = s1 /\ OWN X (Gg (fd_insert (gs_fds s1) (wz fd) e') (gs_fs s1)) (gs_p s1) mo).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
    assert (Hlk : fd_lookup (m_fds mo1) (wz fd) = Some (FdFile p0 off0)) by (rewrite EF; exact Hg).
    pose proof (nstep_dec_read fd B n mo1 rsp mo' evs ltac:(lia) ltac:(rewrite Hlk; exact I) Hst) as (_ & a & Hdec & Ha).
    destruct a as [err|bs].
    - exfalso. destruct Ha as (_ & [(_ & H)|[(_ & k & H)|[(_ & q & o & [H|H])|(_ & q & o & H & Hq)]]]);
        rewrite Hlk in H; try discriminate H.
      injection H as <- <-. rewrite Hpb in Hq. discriminate Hq.
    - destruct Ha as (q & o & data & Hlk' & Hfs' & Hbs & Emo).
      rewrite Hlk in Hlk'. injection Hlk' as <- <-.
      rewrite EFS, Hfs in Hfs'. subst data.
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
  assert (Hsafe : forall dp, fd_lookup (m_fds mo2) (wz fd) <> Some (FdDir dp)).
  { intros dp. rewrite EF. intros Hd. unfold seek_ghost, gfd in Hm. rewrite Hd in Hm. cbn in Hm. discriminate. }
  unfold lseek_res_g. unfold seek_ghost, gfd in Hm |- *.
  destruct (fd_lookup (gs_fds s0) (wz fd)) as [e|] eqn:Hlk.
  2:{ (* a closed fd: -EBADF *)
    apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs (_ & Hl).
    unfold lseek_res in Hl. cbv zeta in Hl. rewrite EF, Hlk in Hl. destruct Hl as [-> ->].
    exists (- EBADF). split; [apply mf_dec_exact_err; unfold EBADF; lia|]. split; [exact Ho| split; reflexivity]. }
  destruct (fe_file e) as [[p cur]|] eqn:Hfe; [|discriminate].
  (* #2049: the file fd holds an inode; its size is [fs_ino_data]'s *)
  set (data := fs_ino_data (gs_fs s0) p) in *.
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
      unfold lseek_res in Hl. cbv zeta in Hl. rewrite EF, EFS, Hlk, Hfe in Hl. cbv iota zeta in Hl.
      change (fs_ino_data (gs_fs s0) p) with data in Hl. rewrite Hb, Hd in Hl. destruct Hl as [-> Emo].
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
    unfold lseek_res in Hl. cbv zeta in Hl. rewrite EF, EFS, Hlk, Hfe in Hl. cbv iota zeta in Hl.
    change (fs_ino_data (gs_fs s0) p) with data in Hl. rewrite Hb, Hd in Hl. destruct Hl as [-> ->].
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
    ghost moves as lps does ([write_ghost]).           e3 (decision 2): "only" is now its own premise
    [wr_soleb s0 fd = true] (GzSt's write guard), no longer a conjunct of [wr_roomb]. *)
Lemma g_sys_write_spec : forall X fd bs s0,
  mspec (fun s mo => s = s0 /\ own_g X s mo /\ fd_rangeb fd = true /\ 1 <= zlen bs /\ wr_roomb s0 fd (zlen bs) = true
                     /\ wr_soleb s0 fd = true)
        (g_sys_write fd bs)
        (fun r s mo => own_g X s mo /\ r = zlen bs /\ s = write_ghost fd (bytes_of bs) s0).
Proof.
  intros X fd bs s0. unfold g_sys_write.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho & Hr & Hn & Hw & Hso)].
  assert (Hc : fd_rangeb fd && (1 <=? zlen bs) && wr_roomb s0 fd (zlen bs) && wr_soleb s0 fd = true).
  { rewrite Hr, Hw, Hso. replace (1 <=? zlen bs) with true by (symmetry; apply Z.leb_le; lia). reflexivity. }
  rewrite Hc.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  pose proof (mf_len_bytes_of bs) as Hlen.
  set (bb := bytes_of bs) in *.
  unfold wr_roomb, gfd in Hw.
  destruct (fd_lookup (gs_fds s0) (wz fd)) as [e|] eqn:Hlk; [|discriminate].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|pid pw|rd wr|rd wr|si ss st|ctx|fam]; try discriminate.
  - (* a write fd at the file's end *)
    (* #2049: the fd holds an inode; its bytes are [fs_ino_data] *)
    set (data := fs_ino_data (gs_fs s0) p) in *.
    apply andb_true_iff in Hw as [Hoff Hroom].
    apply Z.eqb_eq in Hoff. apply Z.ltb_lt in Hroom. unfold WFILE_MAX in Hroom.
    assert (Eoff : off = len_word data).
    { apply bv_eq. unfold len_word. rewrite unsigned_lit by lia. exact Hoff. }
    assert (Hsafe : nsafe (NWriteF fd bb) mo2).
    { cbn [nsafe]. rewrite EF, Hlk, EFS. change (fs_ino_data (gs_fs s0) p) with data. rewrite Eoff.
      apply append_opens_no_gap. }
    assert (Hein : rw_pos_einvalb off (Z.of_nat (length bb)) = false).
    { unfold rw_pos_einvalb. apply Z.ltb_ge. rewrite Hlen. unfold zlen in *. lia. }
    eapply mspec_bind with (Q1 := fun r s mo => s = s0 /\ r = zlen bs
                                   /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) (FdFileW p (off + len_word bb)%bv))
                                                (fs_set_ino_data (gs_fs s0) p (file_write data off bb))) (gs_p s0) mo).
    + apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs Hst.
      pose proof Hst as (_ & Hl). unfold write_res in Hl. cbv zeta in Hl. rewrite EF, Hlk, EFS in Hl. cbv iota in Hl.
      change (fs_ino_data (gs_fs s0) p) with data in Hl. rewrite Hein in Hl. cbv iota in Hl. destruct Hl as [-> Emo].
      exists (zlen bs). split; [apply mf_dec_exact_len; [exact Hlen| unfold zlen in *; lia]|].
      split; [reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| subst mo'; reflexivity| subst mo'; reflexivity| subst mo'; reflexivity].
    + intros r. apply mspec_pointwise. intros s mo (-> & -> & H).
      eapply mspec_bind with (Q1 := fun _ s' mo' => s' = write_ghost fd bb s0 /\ mo' = mo).
      * apply mspec_upd'. intros s' mo' [-> ->]. split; reflexivity.
      * intros u. apply mspec_ret. intros s' mo' [-> ->]. split; [|split; reflexivity].
        unfold own_g, write_ghost. cbv zeta. rewrite Hlk. exact H.
  - (* an append fd *)
    set (data := fs_ino_data (gs_fs s0) p) in *.
    apply andb_true_iff in Hw as [Hoff Hroom].
    apply Z.leb_le in Hoff. apply Z.ltb_lt in Hroom. unfold WFILE_MAX in Hroom.
    (* #2049: the hub keeps an append below lps's size cap *)
    assert (Hsafe : nsafe (NWriteF fd bb) mo2).
    { cbn [nsafe]. rewrite EF, Hlk, EFS. change (fs_ino_data (gs_fs s0) p) with data. rewrite Hlen.
      unfold append_max_bytes, zlen in *. lia. }
    assert (Hein : rw_pos_einvalb off (Z.of_nat (length bb)) = false).
    { unfold rw_pos_einvalb. apply Z.ltb_ge. rewrite Hlen. unfold zlen in *. lia. }
    assert (Hcut : append_cut data bb = bb).
    { apply append_cut_fits. rewrite Hlen. unfold append_max_bytes, zlen in *. lia. }
    eapply mspec_bind with (Q1 := fun r s mo => s = s0 /\ r = zlen bs
                                   /\ OWN X (Gg (fd_insert (gs_fds s0) (wz fd) (FdFileA p (append_new_pos data bb off)))
                                                (fs_set_ino_data (gs_fs s0) p (file_write data (len_word data) bb))) (gs_p s0) mo).
    + apply mspec_sys. intros s mo [-> ->]. split; [exact Hsafe|]. intros rsp mo' evs Hst.
      pose proof Hst as (_ & Hl). unfold write_res in Hl. cbv zeta in Hl. rewrite EF, Hlk, EFS in Hl. cbv iota in Hl.
      change (fs_ino_data (gs_fs s0) p) with data in Hl. rewrite Hein in Hl.
      cbv iota in Hl. rewrite Hcut in Hl. destruct Hl as [-> Emo].
      exists (zlen bs). split; [apply mf_dec_exact_len; [exact Hlen| unfold zlen in *; lia]|].
      split; [reflexivity|]. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst| exact Hsafe| subst mo'; reflexivity| subst mo'; reflexivity| subst mo'; reflexivity].
    + intros r. apply mspec_pointwise. intros s mo (-> & -> & H).
      eapply mspec_bind with (Q1 := fun _ s' mo' => s' = write_ghost fd bb s0 /\ mo' = mo).
      * apply mspec_upd'. intros s' mo' [-> ->]. split; reflexivity.
      * intros u. apply mspec_ret. intros s' mo' [-> ->]. split; [|split; reflexivity].
        unfold own_g, write_ghost. cbv zeta. rewrite Hlk. exact H.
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

(**          f1 (#2049): the names the model opens and removes are the harness's absolute /tmp names
    ([Lib.RelSpecT.tmp_okp]: "     " and one component; minigzip_fuzzer.c l.456-457): every gz-layer name is
    absolute (team-lead ruling (a)), and the ghost resolves it from the root ([GzSt.gres]). *)
Lemma tmp_okp_abs : forall p, tmp_okp p = true -> Fs.path_absolute p = true.
Proof. intros p H. destruct (tmp_okp_spec p H) as (n & -> & _). reflexivity. Qed.

(** What the hub's [nsafe] asks of a write-create open beyond [open_guard] ([Lib.Nodes.ores_safe]): the name
    resolves to no [Fs.ROutside] end and no device.  A create walk that ends in [Fs.RParent] (the last name ends
    in a separator) is admitted: lps and the hub answer it -EISDIR ([RelSpecF.create_arm_rel]), and the ghost
    binds nothing there ([GzSt.open_target]).  A read open asks nothing more. *)
Definition open_hubb (s : GSt) (p : path) (fl : Z) : bool :=
  (open_word fl =? 0)
  || match open_res (gs_fs s) p fl with
     | Fs.ROutside | Fs.RFound _ (Fs.EDev _) => false
     | _ => true
     end.

Lemma mf_errno_ok : forall (rsp : resp) (mo mo' : Model) e, 1 <= e <= 4095 -> rsp = efferr_r e -> mo' = mo ->
  exists e', 1 <= e' <= 4095 /\ rsp = efferr e' /\ mo' = mo.
Proof. intros rsp mo mo' e He -> ->. exists e. split; [exact He| split; reflexivity]. Qed.

Lemma mf_uerrs_range : forall m p e, In e (uerrs m p) -> 1 <= e <= 4095.
Proof.
  intros m p e H. apply uerrs_small in H. unfold ENOMEM, EACCES, ELOOP, ENOENT, ENAMETOOLONG in H.
  repeat (destruct H as [<- | H]; [lia|]). destruct H.
Qed.

(** Every answer lps gives to the model's open of an absolute name: an errno, or (when the ghost says the open can
    succeed) the lowest free fd bound to [open_entry], with the file system [open_fs] leaves.  #2049: the walk's
    answer is [GzSt.open_res] ([GzSt.ores_of_abs]); a device fd also unpins its descriptor (no fd-table or
    file-system change). *)
Lemma open_node_ans : forall s mo p fl rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> Fs.path_absolute p = true -> oflags_okb fl = true ->
  nstep (open_node p fl) mo rsp mo' evs ->
  (exists e, 1 <= e <= 4095 /\ rsp = efferr e /\ mo' = mo)
  \/ (open_okb s p fl = true /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None /\ rsp = eff0 (alloc_fd (m_fds mo))
      /\ m_fds mo' = fd_insert (m_fds mo) (alloc_fd (m_fds mo)) (open_entry (m_fs mo) p fl)
      /\ m_fs mo' = open_fs (m_fs mo) p fl /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo)).
Proof.
  intros s mo p fl rsp mo' evs EF EFS Hab Hf Hst.
  destruct (oflags_okb_spec fl Hf) as [Hfr Hw].
  assert (Er : ores_of (open_word fl) mo p = open_res (m_fs mo) p fl).
  { rewrite ores_of_abs by exact Hab. reflexivity. }
  assert (Hok : forall ent fs', open_target (m_fs mo) p fl = Some (ent, fs') ->
            fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None -> rsp = mkEffect (alloc_fd (m_fds mo)) [] [] ->
            m_fds mo' = fd_insert (m_fds mo) (alloc_fd (m_fds mo)) ent -> m_fs mo' = fs' ->
            (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo) ->
            (exists e, 1 <= e <= 4095 /\ rsp = efferr e /\ mo' = mo)
            \/ (open_okb s p fl = true /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None
                /\ rsp = eff0 (alloc_fd (m_fds mo))
                /\ m_fds mo' = fd_insert (m_fds mo) (alloc_fd (m_fds mo)) (open_entry (m_fs mo) p fl)
                /\ m_fs mo' = open_fs (m_fs mo) p fl /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo))).
  { intros ent fs' Ht Hlk Hr E1 E2 E3. right.
    unfold open_okb, open_entry, open_fs. rewrite <- EFS, Ht.
    split; [reflexivity|]. split; [exact Hlk|]. split; [exact Hr|]. split; [exact E1|]. split; [exact E2| exact E3]. }
  unfold open_target in Hok. revert Hst. unfold open_node. fold (open_word fl).
  destruct (Z.eqb_spec (open_word fl) 0) as [E0|E0]; intros Hst.
  - (* the read word: NOpen *)
    rewrite E0 in Er.
    destruct Hst as [_ Hst]. unfold orel0x in Hst.
    destruct (path_max <=? length p)%nat.
    { destruct Hst as [[Hr|Hr] Hm]; left; (eapply mf_errno_ok; [| exact Hr| exact Hm]); unfold ENAMETOOLONG, ENOMEM; lia. }
    destruct p as [|b p']; [discriminate Hab|].
    destruct Hst as [(e & Hin & Hr & Hm) | Hst].
    { left. eapply mf_errno_ok; [exact (oerrs_range _ _ _ _ Hin)| exact Hr| exact Hm]. }
    unfold oarm_rel in Hst. rewrite Z.eqb_refl, Er in Hst.
    destruct (open_res (m_fs mo) (b :: p') fl) as [k [i| |[|]|lb]|par nm|kn|pre| | |dp nm]; cbn [resolved_rel] in Hst.
    all: first
      [ contradiction
      | (destruct Hst as [Hr Hm]; left; (eapply mf_errno_ok; [| exact Hr| exact Hm]); unfold ENOENT, ENOTDIR, ELOOP; lia)
      | (destruct Hst as [(e & Hin & Hr & Hm) | (Hlk & Hr & Hm)];
         [ left; eapply mf_errno_ok; [exact (mf_openat_errnos_range e Hin)| exact Hr| exact Hm]
         | apply (Hok _ _ eq_refl Hlk Hr); subst mo'; reflexivity ]) ].
  - (* a write-create word: NOpenF *)
    destruct Hw as [Hw|Hw]; [contradiction|].
    apply Z.eqb_neq in E0.
    change (open_exclb fl) with (wc_excl (open_word fl)) in Hok.
    change (open_appendb fl) with (wc_app (open_word fl)) in Hok.
    cbn [nstep wcreate_res] in Hst. destruct Hst as [_ Hst]. fold (open_word fl) in Hst.
    destruct Hst as [(e & Hin & Hr & Hm) | Hst].
    { left. eapply mf_errno_ok; [exact (oerrs_range _ _ _ _ Hin)| exact Hr| exact Hm]. }
    unfold oarm_rel in Hst. rewrite E0, Er in Hst.
    destruct (open_res (m_fs mo) p fl) as [k [i| |[|]|lb]|par nm|kn|pre| | |dp nm]; cbn [create_arm_rel] in Hst;
      cbv zeta in Hst; try destruct (wc_excl (open_word fl)); try destruct (wc_app (open_word fl)).
    all: first
      [ contradiction
      | (destruct Hst as [Hr Hm]; left; (eapply mf_errno_ok; [| exact Hr| exact Hm]);
         unfold ENOENT, ENOTDIR, ELOOP, EEXIST, EISDIR; lia)
      | (destruct Hst as [(e & Hin & Hr & Hm) | (Hlk & Hr & Hm)];
         [ left; eapply mf_errno_ok; [exact (mf_openat_errnos_range e Hin)| exact Hr| exact Hm]
         | apply (Hok _ _ eq_refl Hlk Hr); subst mo'; reflexivity ])
      | (destruct Hst as [(_ & Hr & Hm) | [(e & Hin & Hr & Hm) | (Hlk & Hr & Hm)]];
         [ left; (eapply mf_errno_ok; [| exact Hr| exact Hm]); unfold ETXTBSY; lia
         | left; eapply mf_errno_ok; [exact (mf_openat_errnos_range e Hin)| exact Hr| exact Hm]
         | apply (Hok _ _ eq_refl Hlk Hr); subst mo'; reflexivity ]) ].
Qed.

(** open(path, fl, mode) on a /tmp name, at the flags the model uses, outside the guard, on a resolution the hub
    answers ([open_hubb]), with lps's lowest fd in open's range and free: an errno and the ghost unchanged, or that
    fd with the ghost [open_ghost] makes.           f1 (#2049): [tmp_okp] (was [name_okb]: a plain name, which
    GzSt's guard now keeps to [munr]), and the premises [open_hubb] and the free lowest fd ([nsafe]'s
    [lowest_fd_none]) are new. *)
Lemma g_sys_open_spec : forall X path fl mode s0,
  tmp_okp (bytes_of path) = true -> oflags_okb (Z.lor fl O_LARGEFILE) = true ->
  open_guard s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = false ->
  open_hubb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true ->
  3 <= bv_unsigned (alloc_fd (gs_fds s0)) <= 4096 ->
  fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_open path fl mode)
        (fun v s mo => own_g X s mo
           /\ ((v = bv_unsigned (alloc_fd (gs_fds s0)) /\ open_okb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                /\ fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None
                /\ s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s0)
               \/ (- 4095 <= v < 0 /\ s = s0))).
Proof.
  intros X path fl mode s0 Hn Hf Hg Hh Ha Hfree. unfold g_sys_open.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo2 [-> (-> & Ho)].
  cbv zeta. rewrite Hg.
  set (p := bytes_of path) in *. set (fl' := Z.lor fl O_LARGEFILE) in *. clearbody p fl'.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  pose proof (tmp_okp_abs p Hn) as Hab.
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\
      ((v = bv_unsigned (alloc_fd (gs_fds s0)) /\ open_okb s0 p fl' = true
        /\ fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None
        /\ OWN X (Gg (fd_insert (gs_fds s0) (alloc_fd (gs_fds s0)) (open_entry (gs_fs s0) p fl'))
                     (open_fs (gs_fs s0) p fl')) (gs_p s0) mo)
       \/ (- 4095 <= v < 0 /\ own_g X s mo))).
  - apply mspec_sys. intros s mo [-> ->].
    destruct (oflags_okb_spec fl' Hf) as [Hfr Hw].
    assert (Hlf : lowest_fd_none (m_fds mo2) = false) by (unfold lowest_fd_none; rewrite EF, Hfree; reflexivity).
    assert (Er : ores_of (open_word fl') mo2 p = open_res (gs_fs s0) p fl')
      by (rewrite ores_of_abs by exact Hab; rewrite EFS; reflexivity).
    assert (Hu : open_unmodeledb (gs_fs s0) p fl' = false).
    { unfold open_guard in Hg. apply orb_false_iff in Hg as [Hg _]. apply orb_false_iff in Hg as [Hg _].
      (*          g5: [open_held] is the name test and the unmodeled test only *)
      unfold open_held in Hg. apply orb_false_iff in Hg as [_ Hg]. exact Hg. }
    unfold open_unmodeledb in Hu.
    assert (Hsafe : nsafe (open_node p fl') mo2).
    { unfold open_node. fold (open_word fl').
      destruct (Z.eqb_spec (open_word fl') 0) as [E0|E0].
      - cbn [nsafe]. right. split; [exact (tmp_okp_nonempty p Hn)|]. split; [exact (tmp_okp_len p Hn)|].
        split; [exact (tmp_okp_procfd p Hn)|]. split; [| exact Hlf].
        rewrite E0 in Er. rewrite Er.
        destruct (open_res (gs_fs s0) p fl') as [k [i| |d|lb]| | | | | |]; cbn in Hu |- *; try exact I; discriminate Hu.
      - cbn [nsafe]. destruct Hw as [Hw|Hw]; [contradiction|].
        split; [exact Hfr|]. split; [exact Hw|]. split; [exact (tmp_okp_nonempty p Hn)|].
        split; [exact (tmp_okp_len p Hn)|]. split; [exact (tmp_okp_procfd p Hn)|]. split; [| exact Hlf].
        change (Z.ldiff fl' open_ignored_flags) with (open_word fl'). rewrite Er.
        unfold open_hubb in Hh. apply Z.eqb_neq in E0. rewrite E0 in Hh. cbn [orb] in Hh.
        destruct (open_res (gs_fs s0) p fl') as [k [i| |d|lb]| | | | | |]; cbn in Hh |- *; try exact I; discriminate Hh. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst.
    destruct (open_node_ans s0 mo2 p fl' rsp mo' evs EF EFS Hab Hf Hst)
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
        -- rewrite E1, EF, EFS. reflexivity.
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

(** Every answer lps gives to the model's unlinkat of an absolute name outside the guard: an errno, or 0 with the
    file system [unlink_fs] leaves.           f1 (#2049): the ghost's facts and the guard are premises now (the
    walk is [GzSt.gres_parent], [GzSt.ures_of_abs]; a 0 on a file needs no fd to hold it). *)
Lemma unlink_node_ans : forall s mo p rmdir rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> Fs.path_absolute p = true -> unlink_guard s p rmdir = false ->
  nstep (NUnlinkat p rmdir) mo rsp mo' evs ->
  (exists e, 1 <= e <= 4095 /\ rsp = efferr e /\ mo' = mo)
  \/ (rsp = eff0 (wz 0) /\ m_fds mo' = m_fds mo /\ m_fs mo' = unlink_fs (m_fs mo) p rmdir
      /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo)).
Proof.
  intros s mo p rmdir rsp mo' evs EF EFS Hab Hg Hst. cbn [nstep] in Hst. unfold unlink_res in Hst.
  destruct rmdir; [contradiction|].
  destruct Hst as [_ [(e & Hin & Hr & Hm) | Hst]].
  { left. eapply mf_errno_ok; [exact (mf_uerrs_range _ _ _ Hin)| exact Hr| exact Hm]. }
  unfold unlink_guard in Hg. rewrite Hab in Hg. cbn [orb negb] in Hg.
  rewrite (ures_of_abs mo p Hab) in Hst. unfold unlink_fs. rewrite EFS in Hst |- *.
  destruct (gres_parent (gs_fs s) p) as [[r lk] ts].
  destruct r as [k [i| |d|lb]|par nm|kn|pre| | |dp nm]; cbn [unlink_arm_rel] in Hst; cbn iota in Hg;
    destruct lk; cbn [unlink_nonnorm_errno] in Hst; try destruct ts.
  all: first
    [ contradiction
    | discriminate Hg
    | (destruct Hst as [Hr Hm]; left; (eapply mf_errno_ok; [| exact Hr| exact Hm]); unfold EISDIR, ENOENT, ENOTDIR, ELOOP; lia)
    | (destruct Hst as [(er & Hin & Hr & Hm) | (Hr & Hm)];
       [ left; (eapply mf_errno_ok; [| exact Hr| exact Hm]); cbv in Hin; lia
       | first
           [ left; (eapply mf_errno_ok; [| exact Hr| exact Hm]); unfold EISDIR, ENOENT, ENOTDIR, ELOOP; lia
           | right; subst mo'; split; [exact Hr|]; split; [reflexivity|]; split; [| reflexivity];
             cbn [m_fs with_fs fsst_image m_fsys]; rewrite ?EF, ?EFS, ?Hg; reflexivity ] ]) ].
Qed.

(** unlinkat(AT_FDCWD, path, flags) on a /tmp name outside the guard: an errno and the ghost unchanged, or 0 with
    the file system [unlink_fs] leaves.           f1 (#2049): [tmp_okp] (was [name_okb]). *)
Lemma g_unlinkat_spec : forall X path flags s0,
  tmp_okp (bytes_of path) = true ->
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
  pose proof (tmp_okp_abs p Hn) as Hab.
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\
      ((v = 0 /\ OWN X (Gg (gs_fds s0) (unlink_fs (gs_fs s0) p rmdir)) (gs_p s0) mo) \/ (v < 0 /\ own_g X s mo))).
  - apply mspec_sys. intros s mo [-> ->].
    assert (Hsafe : nsafe (NUnlinkat p rmdir) mo2).
    { cbn [nsafe]. pose proof Hg as Hg'. unfold unlink_guard in Hg'.
      apply orb_false_iff in Hg' as [Hg' Hm]. apply orb_false_iff in Hg' as [Hr _].
      split; [exact Hr|]. split; [exact (tmp_okp_nonempty p Hn)|]. split; [exact (tmp_okp_len p Hn)|].
      rewrite (ures_of_abs mo2 p Hab), EFS.
      destruct (gres_parent (gs_fs s0) p) as [[r lk] ts].
      destruct r as [k [i| |d|lb]| | | | | |]; cbn in Hm |- *; try exact I; discriminate Hm. }
    split; [exact Hsafe|]. intros rsp mo' evs Hst.
    destruct (unlink_node_ans s0 mo2 p rmdir rsp mo' evs EF EFS Hab Hg Hst) as [(e & He & -> & ->) | (-> & E1 & E2 & E3)].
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
