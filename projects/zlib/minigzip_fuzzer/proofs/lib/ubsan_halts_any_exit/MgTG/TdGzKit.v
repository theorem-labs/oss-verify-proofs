(** * MgTG.TdGzKit —         (minigzip (b), the gz layer's TD facts, 2026-11-03, TL 12:07Z item 2): the W file
      actions the gz layer makes at minigzip's instance, at        's TD relation [MgT.TdW.GR]

    The gz layer's reads, writes and seeks at [gr_opsMg] are GzInst/GzStW's: lps's answer is computed from the ghost,
    and the decoder takes only that answer ([dec_rdW_lps], [dec_isW_write]).  Each spec here is an [mspec] from
    [GR X] (       's: [own_g X], the ghost's shape [gwf]) back to [GR X], with what the ghost became:
    - [read_resW_mo]: on lps's read step the model's fd table and file system are those of [read_resW]'s ghost;
    - [g_sys_readW_spec]: read(fd, n) on a fd that reads a held file ([rd_fileb]): [read_resW]'s answer.
    NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzGhost GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MOwn MFile MReadG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgT Require Import TdW TdNodes.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(** [gwf] at a ghost whose fd table gained an entry and whose file system is the same. *)
Lemma gwf_insert : forall s k e, gwf s -> gwf (set_ghost (fd_insert (gs_fds s) k e) (gs_fs s) s).
Proof.
  intros s k e (N & S & C). split; [exact (nodup_insert _ _ _ N)|]. split; [exact S|].
  exact (chan_insert s k e (gs_fs s) C).
Qed.

(** On lps's read step, the model's fd table and file system are [read_resW]'s ghost's, its vm maps and kernel
    unchanged (the pair [MOwn.own_g_node] takes). *)
Lemma read_resW_mo : forall s fd B n r bs s' mo rsp mo' evs, 0 < n <= 0x7ffff000 ->
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  read_resW s fd n = Some (r, bs, s') -> nstep (NRead fd B n) mo rsp mo' evs ->
  m_fds mo' = gs_fds s' /\ m_fs mo' = gs_fs s' /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo).
Proof.
  intros s fd B n r bs s' mo rsp mo' evs Hn EF EFS ER Hst.
  cbn [nstep] in Hst. destruct Hst as [_ Hst]. rewrite EF, EFS in Hst.
  unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|];
    [| injection ER as _ _ <-; destruct Hst as [_ ->]; rewrite EF, EFS; split; [reflexivity| split; reflexivity]].
  (* #2049 (       m9): FdEntry has 13 kinds; a read fd reads its inode's bytes (no lookup) *)
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate ER;
    try (injection ER as _ _ <-; destruct Hst as [_ ->]; rewrite EF, EFS; split; [reflexivity| split; reflexivity]).
  destruct (rw_pos_einvalb off n).
  - injection ER as _ _ <-. destruct Hst as [_ ->]. rewrite EF, EFS. split; [reflexivity| split; reflexivity].
  - injection ER as _ _ <-.
    destruct Hst as [_ ->]. cbn [m_fds m_fs m_vmmaps with_fds gs_fds gs_fs set_ghost].
    split; [first [reflexivity | rewrite EF; reflexivity]|]. split; [exact EFS| reflexivity].
Qed.

(** [gwf] at [read_resW]'s ghost. *)
Lemma gwf_read_resW : forall s fd n r bs s', gwf s -> read_resW s fd n = Some (r, bs, s') -> gwf s'.
Proof.
  intros s fd n r bs s' W ER. unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|]; [| injection ER as _ _ <-; exact W].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate ER;
    try (injection ER as _ _ <-; exact W).
  destruct (rw_pos_einvalb off n); [injection ER as _ _ <-; exact W|].
  injection ER as _ _ <-.
  exact (gwf_insert s _ _ W).
Qed.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** read(fd, n) on a fd that reads a held file: [read_resW]'s answer, [GR] kept. *)
Lemma g_sys_readW_spec : forall X fd n s0,
  fd_rangeb fd = true -> 0 < n <= 0x7ffff000 -> rd_fileb s0 fd = true ->
  mspec (fun s mo => s = s0 /\ GR X s mo) (g_sys_readW fd n)
        (fun res s mo => GR X s mo
                         /\ exists bs, read_resW s0 fd n = Some (fst res, bs, s) /\ snd res = map bv_unsigned bs).
Proof.
  intros X fd n s0 Hr Hn Hf. unfold g_sys_readW.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo1 [-> [-> [Ho Hw]]].
  replace (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)) with true
    by (rewrite Hr; replace (0 <? n) with true by (symmetry; apply Z.ltb_lt; lia);
        replace (n <=? 0x7ffff000) with true by (symmetry; apply Z.leb_le; lia); reflexivity).
  destruct (read_resW_some s0 fd n Hf) as (r & bs & s' & ER). rewrite ER.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ mo = mo1).
  { unfold pick_z. eapply mspec_bind; [apply mspec_pick|]. intros bs0. apply mspec_ret. intros s mo [H _]. exact H. }
  intros B.
  eapply mspec_bind with (Q1 := fun _ s mo => s = s0 /\ OWN X (Gg (gs_fds s') (gs_fs s')) (gs_p s0) mo).
  { apply mspec_sys. intros s mo [-> ->]. split; [exact I|]. intros rsp mo' evs Hst.
    exists tt. split; [exact (dec_rdW_lps s0 fd B n r bs s' mo1 rsp mo' evs Hn EF EFS ER Hst)|].
    split; [reflexivity|].
    destruct (read_resW_mo s0 fd B n r bs s' mo1 rsp mo' evs Hn EF EFS ER Hst) as (E1 & E2 & E3).
    exact (own_g_node X s0 mo1 _ rsp mo' evs _ _ Ho Hst I E3 E1 E2). }
  intros u. eapply mspec_bind with (Q1 := fun _ s mo => s = s' /\ own_g X s mo).
  { change (mput s') with (mupd (fun _ : GSt => s')). apply mspec_upd'. intros s mo [-> H]. cbv beta.
    split; [reflexivity|]. unfold own_g.
    assert (Hp : gs_p s' = gs_p s0).
    { unfold read_resW in ER. cbv zeta in ER.
      destruct (fd_lookup (gs_fds s0) (Z_to_bv 64 fd)) as [e|]; [| injection ER as _ _ <-; reflexivity].
      destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate ER;
        try (injection ER as _ _ <-; reflexivity).
      destruct (rw_pos_einvalb off n); [injection ER as _ _ <-; reflexivity|].
      injection ER as _ _ <-. reflexivity. }
    rewrite Hp. exact H. }
  intros u'. apply mspec_ret. intros s mo [-> H]. split; [split; [exact H| exact (gwf_read_resW s0 fd n r bs s' Hw ER)]|].
  exists bs. split; [first [exact ER | reflexivity]| reflexivity].
Qed.

End WithCeiling.

(* ------------------------------------------------------------------------- *)
(* write                                                                     *)
(* ------------------------------------------------------------------------- *)

(** lps's node safety for a write: on an overwrite fd, the bytes start at or before the file's end.
    #2049 (       m9): the fd holds an inode (its bytes, no lookup); an append stays below lps's size cap
    (Lib/Nodes [nsafe] at NWriteF's FdFileA arm). *)
Definition wgapb (s : GSt) (fd : Z) (bs : list byte) : bool :=
  match gfd s fd with
  | Some (FdFileW p off) => modeled_file_gap (fs_ino_data (gs_fs s) p) off bs
  | Some (FdFileA p off) =>
      Z.of_nat (length (fs_ino_data (gs_fs s) p)) + Z.of_nat (length bs) <=? append_max_bytes
  (* lps has no write node on a device fd (Lib/Nodes [nsafe] at NWriteF) *)
  | Some (FdDevNull _ _) | Some (FdUrandom _ _) => false
  | _ => true
  end.

Lemma wgapb_nsafe : forall s fd bs mo, m_fds mo = gs_fds s -> m_fs mo = gs_fs s -> wgapb s fd bs = true ->
  nsafe (NWriteF fd bs) mo.
Proof.
  intros s fd bs mo EF EFS H. cbn [nsafe]. rewrite EF, EFS. unfold wgapb, gfd in H.
  destruct (fd_lookup (gs_fds s) (wz fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|];
    try exact I; first [exact H | (apply Z.leb_le; exact H) | discriminate H].
Qed.

(** #2049 (       m9): an inode's new bytes leave the name tree, so its sortedness, as it was. NEW. *)
Lemma fs_sorted_set_ino : forall fs i d, Fs.fs_sorted (Fs.fs_set_ino_data fs i d) = Fs.fs_sorted fs.
Proof. intros fs i d. reflexivity. Qed.

(** On lps's write step, the model's fd table and file system are [write_resW]'s ghost's, its vm maps and kernel
    unchanged. *)
Lemma write_resW_mo : forall s fd bs r s' mo rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  write_resW s fd bs = Some (r, s') -> nstep (NWriteF fd bs) mo rsp mo' evs ->
  m_fds mo' = gs_fds s' /\ m_fs mo' = gs_fs s' /\ (m_vmmaps mo', m_kernel mo') = (m_vmmaps mo, m_kernel mo).
Proof.
  intros s fd bs r s' mo rsp mo' evs EF EFS EW Hst.
  cbn [nstep] in Hst. destruct Hst as [_ Hw]. unfold write_res in Hw. rewrite EF, EFS in Hw.
  unfold write_resW, gfd in EW. cbv zeta in Hw.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|] eqn:L; [| discriminate EW].
  (* #2049 (       m9): FdEntry has 13 kinds; both write arms test the position first and write the inode *)
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate EW.
  - (* the write-only arm refuses a write past the position bound with no answer ([write_resW]'s None) *)
    destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [discriminate EW|].
    injection EW as _ <-. destruct Hw as [_ ->]. unfold write_ghost. rewrite L.
    cbn [m_fds m_fs m_vmmaps with_fds with_fs gs_fds gs_fs set_ghost]. split; [reflexivity| split; reflexivity].
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))).
    + injection EW as _ <-. destruct Hw as [_ ->]. rewrite EF, EFS. split; [reflexivity| split; reflexivity].
    + injection EW as _ <-. destruct Hw as [_ ->]. unfold write_ghost. rewrite L.
      cbn [m_fds m_fs m_vmmaps with_fds with_fs gs_fds gs_fs set_ghost]. split; [reflexivity| split; reflexivity].
Qed.

(** [write_resW]'s ghost keeps the allocator's state and the ghost's shape. *)
Lemma write_resW_ghost : forall s fd bs r s', gwf s -> write_resW s fd bs = Some (r, s') -> gs_p s' = gs_p s /\ gwf s'.
Proof.
  intros s fd bs r s' W EW. unfold write_resW, gfd in EW.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|] eqn:L; [| discriminate EW].
  destruct W as (N & S & C).
  (* #2049 (       m9): the position test first; a write sets the inode's bytes (the name tree is kept) *)
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate EW.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [discriminate EW|].
    injection EW as _ <-. unfold write_ghost. rewrite L. split; [reflexivity|].
    split; [exact (nodup_insert _ _ _ N)|]. split; [cbn [gs_fs set_ghost]; rewrite fs_sorted_set_ino; exact S|].
    exact (chan_insert s _ _ _ C).
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [injection EW as _ <-; exact (conj eq_refl (conj N (conj S C)))|].
    injection EW as _ <-. unfold write_ghost. rewrite L. split; [reflexivity|].
    split; [exact (nodup_insert _ _ _ N)|]. split; [cbn [gs_fs set_ghost]; rewrite fs_sorted_set_ino; exact S|].
    exact (chan_insert s _ _ _ C).
Qed.

Section WithCeilingW.
Context {CE__ : Ceiling}.

(** write(fd, bs) on a fd that writes a held file, the bytes at or before an overwrite fd's file end:
    [write_resW]'s answer, [GR] kept. *)
Lemma g_sys_writeW_spec : forall X fd bs s0 r s',
  fd_rangeb fd = true -> 1 <= zlen bs -> write_resW s0 fd (bytes_of bs) = Some (r, s') ->
  wgapb s0 fd (bytes_of bs) = true -> wref_ghostW s0 fd (zlen bs) = None ->
  mspec (fun s mo => s = s0 /\ GR X s mo) (g_sys_writeW fd bs)
        (fun v s mo => GR X s mo /\ v = r /\ s = s').
Proof.
  (* zlib 1.4 line (NWriteR, s2 2026-11-12): the write ghost first asks whether lps refuses the write; the new
     premise says it does not *)
  intros X fd bs s0 r s' Hr Hl EW Hg WN. unfold g_sys_writeW.
  eapply mspec_bind; [apply mspec_get|]. intros s1.
  apply mspec_pointwise. intros s2 mo1 [-> [-> [Ho Hw]]].
  replace (fd_rangeb fd && (1 <=? zlen bs)) with true
    by (rewrite Hr; replace (1 <=? zlen bs) with true by (symmetry; apply Z.leb_le; lia); reflexivity).
  rewrite WN, EW.
  destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
  destruct (write_resW_ghost s0 fd (bytes_of bs) r s' Hw EW) as [Ep Hw'].
  eapply mspec_bind with (Q1 := fun v s mo => v = r /\ s = s0 /\ OWN X (Gg (gs_fds s') (gs_fs s')) (gs_p s0) mo).
  { apply mspec_sys. intros s mo [-> ->]. split.
    { exact (wgapb_nsafe s0 fd (bytes_of bs) mo1 EF EFS Hg). }
    intros rsp mo' evs Hst.
    pose proof (dec_isW_write s0 fd (bytes_of bs) r s' mo1 rsp mo' evs EF EFS EW Hst) as Hd.
    exists r. split; [exact Hd|]. split; [reflexivity|]. split; [reflexivity|].
    destruct (write_resW_mo s0 fd (bytes_of bs) r s' mo1 rsp mo' evs EF EFS EW Hst) as (E1 & E2 & E3).
    pose proof (wgapb_nsafe s0 fd (bytes_of bs) mo1 EF EFS Hg) as Hs.
    exact (own_g_node X s0 mo1 _ rsp mo' evs _ _ Ho Hst Hs E3 E1 E2). }
  intros v. eapply mspec_bind with (Q1 := fun _ s mo => v = r /\ s = s' /\ own_g X s mo).
  { change (mput s') with (mupd (fun _ : GSt => s')). apply mspec_upd'. intros s mo (-> & -> & H). cbv beta.
    split; [reflexivity|]. split; [reflexivity|]. unfold own_g. rewrite Ep. exact H. }
  intros u. apply mspec_ret. intros s mo (-> & -> & H). split; [split; [exact H| exact Hw']|]. split; reflexivity.
Qed.

End WithCeilingW.

(* ------------------------------------------------------------------------- *)
(* close                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma fd_rangeb_spec : forall fd, fd_rangeb fd = true -> 3 <= fd < 2 ^ 32.
Proof. intros fd H. unfold fd_rangeb in H. apply andb_true_iff in H as [H1 H2]. lia. Qed.

(** [gwf] at a ghost with a fd in range closed. *)
Lemma gwf_close : forall fd s, 3 <= fd < 2 ^ 32 -> gwf s -> gwf (close_ghost fd s).
Proof.
  intros fd s Hfd (N & S & C). unfold close_ghost. split; [exact (nodup_remove _ _ N)|].
  split; [exact S|]. exact (chan_remove s fd (gs_fs s) Hfd C).
Qed.

Section WithCeilingC.
Context {CE__ : Ceiling}.

(** close(fd) of a fd in range: the fd gone when close answers 0, the ghost unchanged otherwise; [GR] kept. *)
Lemma g_sys_close_GR : forall X fd s0, fd_rangeb fd = true ->
  mspec (fun s mo => s = s0 /\ GR X s mo) (g_sys_close fd)
        (fun r s mo => GR X s mo /\ ((r = 0 /\ s = close_ghost fd s0) \/ (r <> 0 /\ s = s0))).
Proof.
  intros X fd s0 Hr s mo [-> [Ho Hw]].
  pose proof (g_sys_close_spec_s X fd s0 (or_intror Hr) s0 mo (conj eq_refl Ho)) as H.
  pose proof (fd_rangeb_spec fd Hr) as Hfd.
  replace (fd =? -1) with false in H by (symmetry; apply Z.eqb_neq; lia).
  eapply etwf_mono; [exact H|]. intros [r s'] mo' [Ho' Hc]. cbn [fst snd] in *.
  split; [split; [exact Ho'|] | exact Hc].
  destruct Hc as [[_ ->] | [_ ->]]; [exact (gwf_close fd s0 Hfd Hw)| exact Hw].
Qed.

End WithCeilingC.

Section WithCeilingC2.
Context {CE__ : Ceiling}.

(** close(fd) of a fd in range, saying the fd is gone either way: lps answers EBADF only on a fd it does not hold. *)
Lemma g_sys_close_gone : forall X fd s0, fd_rangeb fd = true ->
  mspec (fun s mo => s = s0 /\ GR X s mo) (g_sys_close fd)
        (fun r s mo => GR X s mo /\ fd_lookup (gs_fds s) (wz fd) = None
                       /\ ((r = 0 /\ s = close_ghost fd s0) \/ (r <> 0 /\ s = s0))).
Proof.
  intros X fd s0 Hr. pose proof (fd_rangeb_spec fd Hr) as Hfd. unfold g_sys_close. cbv zeta.
  replace (fd =? -1) with false by (symmetry; apply Z.eqb_neq; lia). rewrite Hr. cbn [orb].
  eapply mspec_bind with (Q1 := fun v s mo => s = s0 /\ gwf s0 /\
                                  ((v = 0 /\ OWN X (Gg (fd_remove (gs_fds s0) (wz fd)) (gs_fs s0)) (gs_p s0) mo)
                                   \/ (v <> 0 /\ own_g X s0 mo /\ fd_lookup (gs_fds s0) (wz fd) = None))).
  - apply mspec_sys. intros s mo [-> [Ho Hw]]. split; [exact I|]. intros rsp mo' evs Hst.
    destruct (own_g_ghost _ _ _ Ho) as [EF EFS].
    pose proof Hst as Hst0. destruct Hst as (_ & _ & H). rewrite EF in H.
    destruct (fd_lookup (gs_fds s0) (wz fd)) as [e|] eqn:L; destruct H as [-> ->].
    + exists 0. split; [apply dec_rz_val; [lia| reflexivity]|]. split; [reflexivity|]. split; [exact Hw|].
      left. split; [reflexivity|].
      eapply own_g_node; [exact Ho| exact Hst0| exact I| reflexivity| |].
      * cbn [m_fds with_fds]. first [reflexivity | rewrite EF; reflexivity].
      * cbn [m_fs with_fds]. exact EFS.
    + exists (- EBADF). split; [apply dec_rz_err; unfold EBADF; lia|]. split; [reflexivity|]. split; [exact Hw|].
      right. split; [unfold EBADF; lia| split; [exact Ho| reflexivity]].
  - intros v. apply mspec_pointwise. intros s mo (-> & Hw & H).
    destruct H as [(-> & H)|(Hv & H & L)].
    + replace (0 =? 0) with true by reflexivity.
      eapply mspec_bind with (Q1 := fun _ s' mo' => own_g X s' mo' /\ s' = close_ghost fd s0).
      * apply mspec_upd'. intros s' mo' [-> ->]. split; [| reflexivity].
        unfold own_g, close_ghost. cbn [gs_p gs_fds gs_fs set_ghost]. exact H.
      * intros u. apply mspec_ret. intros s' mo' [H' ->]. split; [split; [exact H'| exact (gwf_close fd s0 Hfd Hw)]|].
        split; [| left; split; reflexivity].
        unfold close_ghost. cbn [gs_fds set_ghost]. rewrite GzGhost.fd_lookup_remove, bv_eqb_refl. reflexivity.
    + replace (v =? 0) with false by (symmetry; apply Z.eqb_neq; exact Hv).
      apply mspec_ret. intros s' mo' [-> ->]. split; [split; [exact H| exact Hw]|].
      split; [exact L| right; split; [exact Hv| reflexivity]].
Qed.

End WithCeilingC2.

(* ------------------------------------------------------------------------- *)
(* open (GzStW's: GzSt's open with the W guard)                              *)
(* ------------------------------------------------------------------------- *)

(** [gwf] at [open_ghost]'s ghost. *)
Lemma gwf_open : forall p fl v s, gwf s -> gwf (open_ghost p fl v s).
Proof.
  intros p fl v s (N & S & C). unfold open_ghost. split; [exact (nodup_insert _ _ _ N)|]. split.
  - (* #2049 (       m9): [open_fs] keeps the tree, creates one key ([Fs.fs_create_file]), or empties an inode *)
    cbn [gs_fs set_ghost]. unfold open_fs, open_target.
    destruct (open_word fl =? 0).
    + destruct (open_res (gs_fs s) p fl) as [k [i| |d|lb]| | | | | |]; try exact S; destruct d; exact S.
    + destruct (open_res (gs_fs s) p fl) as [k e|par nm| | | | |]; try exact S.
      * destruct (open_exclb fl); [exact S|]. destruct e as [i| |d|lb]; try exact S.
        -- destruct (open_appendb fl); [exact S| rewrite fs_sorted_set_ino; exact S].
        -- destruct d; exact S.
      * unfold create_file_fs, Fs.fs_create_file. apply Fs.fs_set_sorted. exact S.
  - exact (chan_insert s _ _ _ C).
Qed.

Section WithCeilingO.
Context {CE__ : Ceiling}.

(** GzM/MFile's [g_sys_open_spec] at GzStW's open (the W guard), word for word but for the guard. *)
(* #2049 (       m9): MFile's [g_sys_open_spec] changed with         's p7f1 / p7g5 (the name test [tmp_okp],
   the hub test [open_hubb], the free fd; [open_entry] takes the file system); this W copy follows it word for
   word but for the guard ([open_guardW] = [open_held], the name test and the unmodeled test). *)
Lemma g_sys_openW_spec : forall X path fl mode s0,
  tmp_okp (bytes_of path) = true -> oflags_okb (Z.lor fl O_LARGEFILE) = true ->
  open_guardW s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = false ->
  open_hubb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true ->
  3 <= bv_unsigned (alloc_fd (gs_fds s0)) <= 4096 ->
  fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None ->
  mspec (fun s mo => s = s0 /\ own_g X s mo) (g_sys_openW path fl mode)
        (fun v s mo => own_g X s mo
           /\ ((v = bv_unsigned (alloc_fd (gs_fds s0)) /\ open_okb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                /\ fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None
                /\ s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s0)
               \/ (- 4095 <= v < 0 /\ s = s0))).
Proof.
  intros X path fl mode s0 Hn Hf Hg Hh Ha Hfree. unfold g_sys_openW.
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
    { unfold open_guardW, open_held in Hg. apply orb_false_iff in Hg as [_ Hg]. exact Hg. }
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

(** The same at [GR]: the ghost's shape kept. *)
Lemma g_sys_openW_GR : forall X path fl mode s0,
  (* #2049 (       m9): the premises of g_sys_openW_spec (p7's MFile form) *)
  tmp_okp (bytes_of path) = true -> oflags_okb (Z.lor fl O_LARGEFILE) = true ->
  open_guardW s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = false ->
  open_hubb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true ->
  3 <= bv_unsigned (alloc_fd (gs_fds s0)) <= 4096 ->
  fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None ->
  mspec (fun s mo => s = s0 /\ GR X s mo) (g_sys_openW path fl mode)
        (fun v s mo => GR X s mo
           /\ ((v = bv_unsigned (alloc_fd (gs_fds s0)) /\ open_okb s0 (bytes_of path) (Z.lor fl O_LARGEFILE) = true
                /\ fd_lookup (gs_fds s0) (alloc_fd (gs_fds s0)) = None
                /\ s = open_ghost (bytes_of path) (Z.lor fl O_LARGEFILE) v s0)
               \/ (- 4095 <= v < 0 /\ s = s0))).
Proof.
  intros X path fl mode s0 Hn Hf Hg Hh Ha Hfree s mo [-> [Ho Hw]].
  pose proof (g_sys_openW_spec X path fl mode s0 Hn Hf Hg Hh Ha Hfree s0 mo (conj eq_refl Ho)) as H.
  eapply etwf_mono; [exact H|]. intros [v s'] mo' [Ho' Hc]. cbn [fst snd] in *.
  split; [split; [exact Ho'|] | exact Hc].
  destruct Hc as [(_ & _ & _ & ->) | (_ & ->)]; [exact (gwf_open _ _ _ s0 Hw)| exact Hw].
Qed.

End WithCeilingO.
