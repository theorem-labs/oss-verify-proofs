(** * MgEq.MgSoundF — S5's file fields: the plain W file actions against the reference's (       , 2026-11-03; S5 P3,
      gzio's GzEq/PDSoundF in minigzip's form)

    RelHyps' write / read / lseek / close / fcntl fields at [MgSound.RMiE]: GzStW's [g_sys_writeW] / [g_sys_readW] /
    [g_sys_lseekW] and GzSt's [g_sys_close] / [g_sys_fcntl] (minigzip's record [gr_opsMg]) against MgRef's
    [r_sys_write] / [r_sys_read] / [r_sys_lseek] / [r_sys_close] / [r_sys_fcntl].  A W action computes lps's answer
    from its ghost and its decoder takes only that answer; the reference computes the same answer from its own copy
    of the fd table and the file system, which [SR] makes the model's.  None of these nodes is refusable, and none
    emits an event.
    - Path rules for [mret] / [munr] / [mget] / [mput] / [mupd] / [msys] / [pick_z] at any node fact.
    - [*_tr]: an answer computed from a ghost depends on its fd table and file system only.
    - [*_mo]: on lps's step, the model's fd table and file system are those of the ghost after (       's TdGzKit
      [read_resW_mo] / [write_resW_mo], whose proofs are copied here).
    The opens and unlinkat are MgEq/MgSoundO's.
    On the model of Lib/Nodes a file descriptor holds an inode ([GzInst.GzStW.read_resW] and [write_resW] read and
    write [Fs.fs_ino_data] with no lookup), so a write sets an inode's bytes ([write_resW_fs]) and the name premise
    is asked to survive that ([NAMEOK_SET]). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode RelSpec RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW MgPDPaths MgRef MgSound.
Import ListNotations.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Path rules                                                                *)
(* ------------------------------------------------------------------------- *)

Section Paths.
Variable P : node -> Model -> Prop.

Lemma wpathP_mret_inv : forall {A} (a : A) (s : GSt) mo w tr b s' mo' w',
  wpathP P (mret a s) mo w tr (Ok (b, s')) mo' w' -> b = a /\ s' = s /\ mo' = mo /\ tr = [] /\ w' = w.
Proof.
  intros A a s mo w tr b s' mo' w' H. cbn in H. destruct H as (E & -> & -> & ->). injection E as -> ->. auto.
Qed.

Lemma wpathP_munr_inv : forall {A} (s : GSt) mo w tr (b : A) (s' : GSt) mo' w',
  wpathP P (munr (A := A) s) mo w tr (Ok (b, s')) mo' w' -> False.
Proof. intros A s mo w tr b s' mo' w' H. cbn in H. destruct H as [E _]. discriminate E. Qed.

Lemma wpathP_mget_bind_inv : forall {B} (f : GSt -> M GSt B) s mo w tr b s' mo' w',
  wpathP P (mbind mget f s) mo w tr (Ok (b, s')) mo' w' -> wpathP P (f s s) mo w tr (Ok (b, s')) mo' w'.
Proof. intros B f s mo w tr b s' mo' w' H. exact H. Qed.

Lemma wpathP_mput_bind_inv : forall {B} (s1 : GSt) (f : unit -> M GSt B) s mo w tr b s' mo' w',
  wpathP P (mbind (mput s1) f s) mo w tr (Ok (b, s')) mo' w' -> wpathP P (f tt s1) mo w tr (Ok (b, s')) mo' w'.
Proof. intros B s1 f s mo w tr b s' mo' w' H. exact H. Qed.

Lemma wpathP_mupd_bind_inv : forall {B} (u : GSt -> GSt) (f : unit -> M GSt B) s mo w tr b s' mo' w',
  wpathP P (mbind (mupd u) f s) mo w tr (Ok (b, s')) mo' w' -> wpathP P (f tt (u s)) mo w tr (Ok (b, s')) mo' w'.
Proof. intros B u f s mo w tr b s' mo' w' H. exact H. Qed.

Lemma wpathP_pick_z_bind_inv : forall {B} (f : Z -> M GSt B) s mo w tr b s' mo' w',
  wpathP P (mbind pick_z f s) mo w tr (Ok (b, s')) mo' w' -> exists z, wpathP P (f z s) mo w tr (Ok (b, s')) mo' w'.
Proof.
  intros B f s mo w tr b s' mo' w' H. unfold mbind, pick_z, mpick in H. cbn in H. destruct H as [bs H].
  exists (hd 0 (fit 1 bs)). exact H.
Qed.

(** A node, then the rest. *)
Lemma wpathP_msys_bind_inv : forall {A B} n (dec : resp -> option A) (f : A -> M GSt B) s mo w tr b s' mo' w',
  wpathP P (mbind (msys n dec) f s) mo w tr (Ok (b, s')) mo' w' ->
  exists rsp a mo1 evs tr', P n mo /\ nstep n mo rsp mo1 evs /\ dec rsp = Some a /\ tr = evs ++ tr'
    /\ (if fs_refusable n mo then rmatch n mo rsp (hd None w) /\ wpathP P (f a s) mo1 (tl w) tr' (Ok (b, s')) mo' w'
        else wpathP P (f a s) mo1 w tr' (Ok (b, s')) mo' w').
Proof.
  intros A B n dec f s mo w tr b s' mo' w' H. unfold mbind, msys, enode, ebind in H. cbn in H.
  destruct H as (HP & rsp & mo1 & evs & tr' & Hst & -> & Hk).
  revert Hk. destruct (dec rsp) as [a|] eqn:Ed; intros Hk.
  - exists rsp, a, mo1, evs, tr'. split; [exact HP|]. split; [exact Hst|]. split; [exact Ed|]. split; [reflexivity|].
    revert Hk. destruct (fs_refusable n mo); intros Hk; exact Hk.
  - exfalso. revert Hk. destruct (fs_refusable n mo); intros Hk; [destruct Hk as [_ Hk]|]; cbn in Hk;
      destruct Hk as [E _]; discriminate E.
Qed.

(** A node at the end. *)
Lemma wpathP_msys_inv : forall {A} n (dec : resp -> option A) (s : GSt) mo w tr a s' mo' w',
  wpathP P (msys n dec s) mo w tr (Ok (a, s')) mo' w' ->
  exists rsp evs, P n mo /\ nstep n mo rsp mo' evs /\ dec rsp = Some a /\ s' = s /\ tr = evs
    /\ (if fs_refusable n mo then rmatch n mo rsp (hd None w) /\ w' = tl w else w' = w).
Proof.
  intros A n dec s mo w tr a s' mo' w' H. unfold msys, enode in H. cbn in H.
  destruct H as (HP & rsp & mo1 & evs & tr' & Hst & -> & Hk).
  revert Hk. destruct (dec rsp) as [a1|] eqn:Ed; intros Hk.
  - revert Hk. destruct (fs_refusable n mo) eqn:Er; intros Hk.
    + destruct Hk as [Hb Hk]. cbn in Hk. destruct Hk as (E & -> & -> & ->). injection E as -> ->.
      exists rsp, evs. rewrite app_nil_r. split; [exact HP|]. split; [exact Hst|]. split; [exact Ed|].
      split; [reflexivity|]. split; [reflexivity|]. split; [exact Hb| reflexivity].
    + cbn in Hk. destruct Hk as (E & -> & -> & ->). injection E as -> ->.
      exists rsp, evs. rewrite app_nil_r. split; [exact HP|]. split; [exact Hst|]. split; [exact Ed|].
      split; [reflexivity|]. split; reflexivity.
  - exfalso. revert Hk. destruct (fs_refusable n mo); intros Hk; [destruct Hk as [_ Hk]|]; cbn in Hk;
      destruct Hk as [E _]; discriminate E.
Qed.

End Paths.

(* ------------------------------------------------------------------------- *)
(* Answers computed from a ghost read its fd table and file system only      *)
(* ------------------------------------------------------------------------- *)

Lemma read_resW_tr : forall s g fd n r bs s1, gs_fds g = gs_fds s -> gs_fs g = gs_fs s ->
  read_resW s fd n = Some (r, bs, s1) ->
  exists g1, read_resW g fd n = Some (r, bs, g1) /\ gs_fds g1 = gs_fds s1 /\ gs_fs g1 = gs_fs s1.
Proof.
  intros s g fd n r bs s1 E1 E2 H. unfold read_resW in *. cbv zeta in *. rewrite E1, E2.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|];
    try discriminate H; try (injection H as <- <- <-; eexists; split; [reflexivity| split; assumption]).
  destruct (rw_pos_einvalb off n); injection H as <- <- <-; (eexists; split; [reflexivity|]);
    cbn [gs_fds gs_fs set_ghost]; split; first [assumption | reflexivity].
Qed.

Lemma write_resW_tr : forall s g fd bs r s1, gs_fds g = gs_fds s -> gs_fs g = gs_fs s ->
  write_resW s fd bs = Some (r, s1) ->
  exists g1, write_resW g fd bs = Some (r, g1) /\ gs_fds g1 = gs_fds s1 /\ gs_fs g1 = gs_fs s1.
Proof.
  intros s g fd bs r s1 E1 E2 H. unfold write_resW, gfd, write_ghost in *. cbv zeta in *. rewrite E1, E2.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|];
    try discriminate H.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [discriminate H|]. injection H as <- <-.
    eexists. split; [reflexivity|]. cbn [gs_fds gs_fs set_ghost]. split; reflexivity.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [injection H as <- <-; eexists; split; [reflexivity| split; assumption]|].
    injection H as <- <-. eexists. split; [reflexivity|]. cbn [gs_fds gs_fs set_ghost]. split; reflexivity.
Qed.

Lemma seek_ghost_tr : forall s g fd off whence, gs_fds g = gs_fds s -> gs_fs g = gs_fs s ->
  seek_ghost g fd off whence = seek_ghost s fd off whence.
Proof. intros s g fd off whence E1 E2. unfold seek_ghost, gfd. rewrite E1, E2. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The answers' ranges                                                       *)
(* ------------------------------------------------------------------------- *)

Lemma len_word_le : forall {A} (l : list A), 0 <= bv_unsigned (len_word l) <= Z.of_nat (length l).
Proof.
  intros A l. unfold len_word. rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  split; [apply Z.mod_pos_bound; lia| apply Z.mod_le; lia].
Qed.

Lemma write_resW_range : forall s fd bs r s1, write_resW s fd bs = Some (r, s1) -> -4095 <= r <= Z.of_nat (length bs).
Proof.
  intros s fd bs r s1 H. unfold write_resW, gfd in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|]; try discriminate H.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [discriminate H|].
    injection H as <- _. pose proof (len_word_le bs). lia.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [injection H as <- _; unfold EINVAL; lia|].
    injection H as <- _. pose proof (len_word_le (append_cut (fs_ino_data (gs_fs s) p) bs)) as L.
    assert (Hc : (length (append_cut (fs_ino_data (gs_fs s) p) bs) <= length bs)%nat).
    { unfold append_cut. lia. }
    lia.
Qed.

Lemma read_resW_range : forall s fd n r bs s1, 0 <= n < 2 ^ 64 -> read_resW s fd n = Some (r, bs, s1) ->
  -4095 <= r /\ (0 <= r -> r <= n /\ r = zlen bs).
Proof.
  intros s fd n r bs s1 Hn H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|];
    try discriminate H; try (injection H as <- <- _; unfold EBADF, EISDIR; lia).
  destruct (rw_pos_einvalb off n); [injection H as <- <- _; unfold EINVAL; lia|]. injection H as <- <- _.
  set (data := fs_ino_data (gs_fs s) p).
  assert (L : zlen (file_read data off (Z_to_bv 64 n)) <= n).
  { unfold zlen. rewrite file_read_unguarded, length_firstn. unfold word_to_nat. rewrite unsigned_lit by lia. lia. }
  unfold zlen in *. lia.
Qed.

(** zlib 1.4 (      , 2026-11-12): a read never answers EAGAIN (GzM/MRel's 1.4 [Rsysr] asks it of the answer: a
    failed read with EAGAIN would set [again]); read_resW answers only -EBADF, -EISDIR, -EINVAL or a count. *)
Lemma read_resW_nag : forall s fd n r bs s1, 0 <= n < 2 ^ 64 -> read_resW s fd n = Some (r, bs, s1) ->
  r <> - EAGAIN.
Proof.
  intros s fd n r bs s1 Hn H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|];
    try discriminate H; try (injection H as <- <- _; unfold EBADF, EISDIR, EAGAIN; lia).
  destruct (rw_pos_einvalb off n); [injection H as <- <- _; unfold EINVAL, EAGAIN; lia|]. injection H as <- <- _.
  unfold zlen, EAGAIN. lia.
Qed.

Lemma seek_ghost_range : forall s fd off whence,
  match seek_ghost s fd off whence with SkNone => True | SkErr e => 1 <= e <= 4095 | SkTo r _ => True end.
Proof.
  intros s fd off whence. unfold seek_ghost.
  destruct (gfd s fd) as [e|]; [|unfold EBADF; lia].
  destruct (fe_file e) as [[p cur]|]; [|exact I].
  destruct (lseek_base _ _ _); [|exact I]. destruct (lseek_dest _ _); [exact I| unfold EINVAL; lia].
Qed.

(* ------------------------------------------------------------------------- *)
(* lps's step and the ghost after                                            *)
(* ------------------------------------------------------------------------- *)

(**        's TdGzKit [read_resW_mo], its proof copied. *)
Lemma read_resW_mo : forall s fd B n r bs s' mo rsp mo' evs, 0 < n <= 0x7ffff000 ->
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  read_resW s fd n = Some (r, bs, s') -> nstep (NRead fd B n) mo rsp mo' evs ->
  m_fds mo' = gs_fds s' /\ m_fs mo' = gs_fs s'.
Proof.
  intros s fd B n r bs s' mo rsp mo' evs Hn EF EFS ER Hst.
  cbn [nstep] in Hst. destruct Hst as [_ Hst]. rewrite EF, EFS in Hst.
  unfold read_resW in ER. cbv zeta in ER.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|];
    [| injection ER as _ _ <-; destruct Hst as [_ ->]; rewrite EF, EFS; split; reflexivity].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate ER;
    try (injection ER as _ _ <-; destruct Hst as [_ ->]; rewrite EF, EFS; split; reflexivity).
  destruct (rw_pos_einvalb off n).
  - injection ER as _ _ <-. destruct Hst as [_ ->]. rewrite EF, EFS. split; reflexivity.
  - injection ER as _ _ <-.
    destruct Hst as [_ ->]. cbn [m_fds m_fs with_fds gs_fds gs_fs set_ghost].
    split; [first [reflexivity | rewrite EF; reflexivity]| exact EFS].
Qed.

(**        's TdGzKit [write_resW_mo], its proof copied. *)
Lemma write_resW_mo : forall s fd bs r s' mo rsp mo' evs,
  m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  write_resW s fd bs = Some (r, s') -> nstep (NWriteF fd bs) mo rsp mo' evs ->
  m_fds mo' = gs_fds s' /\ m_fs mo' = gs_fs s'.
Proof.
  intros s fd bs r s' mo rsp mo' evs EF EFS EW Hst.
  cbn [nstep] in Hst. destruct Hst as [_ Hw]. unfold write_res in Hw. rewrite EF, EFS in Hw.
  unfold write_resW, gfd in EW. cbv zeta in Hw.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|] eqn:L; [| discriminate EW].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate EW.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [discriminate EW|].
    injection EW as _ <-. destruct Hw as [_ ->]. unfold write_ghost. rewrite L.
    cbn [m_fds m_fs with_fds with_fs gs_fds gs_fs set_ghost]. split; reflexivity.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))).
    + injection EW as _ <-. destruct Hw as [_ ->]. rewrite EF, EFS. split; reflexivity.
    + injection EW as _ <-. destruct Hw as [_ ->]. unfold write_ghost. rewrite L.
      cbn [m_fds m_fs with_fds with_fs gs_fds gs_fs set_ghost]. split; reflexivity.
Qed.

(** The file system after [write_resW]: the same, or one inode's bytes set. *)
Lemma write_resW_fs : forall s fd bs r s1, write_resW s fd bs = Some (r, s1) ->
  gs_fs s1 = gs_fs s \/ exists i d, gs_fs s1 = Fs.fs_set_ino_data (gs_fs s) i d.
Proof.
  intros s fd bs r s1 H. unfold write_resW, gfd in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|] eqn:L;
    try discriminate H.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [discriminate H|]. injection H as _ <-.
    right. unfold write_ghost. cbv zeta. rewrite L. cbn [gs_fs set_ghost]. eexists _, _. reflexivity.
  - destruct (rw_pos_einvalb off (Z.of_nat (length bs))); [injection H as _ <-; left; reflexivity|].
    injection H as _ <-. right. unfold write_ghost. cbv zeta. rewrite L. cbn [gs_fs set_ghost].
    eexists _, _. reflexivity.
Qed.

Lemma read_resW_fs : forall s fd n r bs s1, read_resW s fd n = Some (r, bs, s1) -> gs_fs s1 = gs_fs s.
Proof.
  intros s fd n r bs s1 H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|];
    try discriminate H; try (injection H as _ _ <-; reflexivity).
  destruct (rw_pos_einvalb off n); injection H as _ _ <-; reflexivity.
Qed.

(** lseek's step: [seek_ghost]'s answer, the model's fd table the ghost's after.  Where the ghost has no answer
    ([SkNone]: a descriptor that holds no file, a device included, which lps seeks to 0) the lemma says nothing;
    [g_sys_lseekW] does not reach that node. *)
Lemma lseek_mo : forall s fd off whence mo rsp mo1 evs, m_fds mo = gs_fds s -> m_fs mo = gs_fs s ->
  nstep (NLseek fd off whence) mo rsp mo1 evs ->
  evs = [] /\ match seek_ghost s fd off whence with
              | SkNone => True
              | SkErr e => rsp = efferr e /\ mo1 = mo
              | SkTo r e' => rsp = eff0 r /\ m_fds mo1 = fd_insert (gs_fds s) (Z_to_bv 64 fd) e' /\ m_fs mo1 = gs_fs s
              end.
Proof.
  intros s fd off whence mo rsp mo1 evs E1 E2 H. cbn [nstep] in H. destruct H as [-> H]. split; [reflexivity|].
  unfold lseek_res in H. unfold seek_ghost, gfd. rewrite <- E1, <- E2. cbv zeta in H.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)) as [e|]; [|exact H].
  destruct (fe_file e) as [[p cur]|]; [|exact I].
  destruct (lseek_base (Z_to_bv 64 whence) cur (len_word (fs_ino_data (m_fs mo) p))) as [base|]; [|exact I].
  destruct (lseek_dest base (Z_to_bv 64 off)) as [r|]; [|exact H].
  destruct H as [-> ->]. split; [reflexivity|]. cbn [m_fds m_fs with_fds]. split; reflexivity.
Qed.

(** A node that is not a file node is not refusable at any state (MgNodesMF's [refusable_file]). *)
Lemma refusable_plain_F : forall n mo, file_nodeb n = false -> fs_refusable n mo = false.
Proof.
  intros n mo H. destruct (fs_refusable n mo) eqn:E; [|reflexivity].
  rewrite (refusable_file n mo E) in H. discriminate H.
Qed.

(* ------------------------------------------------------------------------- *)
(* The fields                                                                *)
(* ------------------------------------------------------------------------- *)

Section Fields.
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
(** [nameok] is kept when an inode's bytes are written. *)
Hypothesis NAMEOK_SET : forall fs i d, nameok fs -> nameok (Fs.fs_set_ino_data fs i d).

Local Notation RMiE := (RMiE nameok ne).
Local Notation SR := (SR nameok).

(** The reference's state after it takes the ghost [g1], when [g1] has the plain ghost's fd table and file system. *)
Lemma SR_set_g : forall s1 mo1 w rs g1, gs_fds s1 = m_fds mo1 -> gs_fs s1 = m_fs mo1 -> nameok (m_fs mo1) ->
  gs_fds g1 = gs_fds s1 -> gs_fs g1 = gs_fs s1 -> ms_w rs = w -> SR s1 mo1 w (ms_set_g g1 rs).
Proof.
  intros s1 mo1 w rs g1 E1 E2 N F1 F2 W. unfold SR, ms_fds, ms_fs, ms_set_g. cbn [ms_g ms_w].
  repeat split; congruence.
Qed.

Lemma SR_ghost : forall s mo w rs, SR s mo w rs -> gs_fds (ms_g rs) = gs_fds s /\ gs_fs (ms_g rs) = gs_fs s.
Proof. intros s mo w rs ((G1 & G2 & _) & R1 & R2 & _). unfold ms_fds, ms_fs in *. split; congruence. Qed.

(** The ghost answers of read and write keep the process state (so stdout's). *)
Lemma write_ghost_p : forall fd bs s, gs_p (write_ghost fd bs s) = gs_p s.
Proof.
  intros fd bs s. unfold write_ghost. cbv zeta.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|]; [|reflexivity].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; reflexivity.
Qed.

Lemma write_resW_p : forall s fd bs r s1, write_resW s fd bs = Some (r, s1) -> gs_p s1 = gs_p s.
Proof.
  intros s fd bs r s1 H. unfold write_resW in H.
  destruct (gfd s fd) as [e|]; [|discriminate H].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate H.
  all: repeat match type of H with context [if ?b then _ else _] => destruct b end; try discriminate H.
  all: injection H as _ <-; first [reflexivity | apply write_ghost_p].
Qed.

Lemma read_resW_p : forall s fd n r bs s1, read_resW s fd n = Some (r, bs, s1) -> gs_p s1 = gs_p s.
Proof.
  intros s fd n r bs s1 H. unfold read_resW in H. cbv zeta in H.
  destruct (fd_lookup (gs_fds s) (Z_to_bv 64 fd)) as [e|]; [|injection H as _ _ <-; reflexivity].
  destruct e as [ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si ss st|ctx|fam]; try discriminate H; try (injection H as _ _ <-; reflexivity).
  destruct (rw_pos_einvalb off n); injection H as _ _ <-; reflexivity.
Qed.

(** 1.4 ([NWriteR]): where the ghost refuses a write from the fd entry, [write_resW] answers that errno and keeps
    the ghost. *)
Lemma wref_ghostW_resW : forall s fd bs e, wref_ghostW s fd (zlen bs) = Some e ->
  write_resW s fd (bytes_of bs) = Some (- e, s).
Proof.
  intros s fd bs e H. unfold wref_ghostW in H. unfold write_resW.
  replace (Z.of_nat (length (bytes_of bs))) with (zlen bs) by (unfold zlen, bytes_of; rewrite length_map; reflexivity).
  destruct (gfd s fd) as [[ch|p off|p off|p off|p off|dp|sk|i w|r0 w|ur uw|si sside sst|ectx|fam]|]; try discriminate H.
  destruct (rw_pos_einvalb off (zlen bs)); [injection H as <-; reflexivity| discriminate H].
Qed.

Lemma RMiE_write : forall fd bs, RMiE (Rsysw bs) (g_sys_writeW fd bs) (r_sys_write fd bs).
Proof.
  intros fd bs s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_writeW in Hp. apply wpathP_mget_bind_inv in Hp. cbv beta in Hp.
  destruct (fd_rangeb fd && (1 <=? zlen bs)) eqn:Eg; [|exfalso; eapply wpathP_munr_inv; exact Hp].
  destruct (wref_ghostW s fd (zlen bs)) as [e|] eqn:EWR.
  { (* 1.4: lps refuses the write from the fd entry ([NWriteR]); the reference's [write_resW] answers that errno *)
    pose proof (wref_ghostW_resW s fd bs e EWR) as EW.
    pose proof (wref_ghostW_range s fd (zlen bs) e EWR) as Rg.
    apply wpathP_msys_inv in Hp as (rsp & evs & _ & Hst & Hd & -> & -> & Hw). rewrite refusable_plain_F in Hw by reflexivity. cbv iota in Hw. subst w'.
    apply dec_isW_Some in Hd as [-> _].
    cbn [nstep] in Hst. destruct Hst as (-> & -> & _).
    destruct (write_resW_tr s (ms_g rs) fd (bytes_of bs) (- e) s Q1 Q2 EW) as (g1 & EW' & F1 & F2).
    exists (- e), (ms_set_g g1 rs). split.
    - unfold mrpure, r_sys_write, mbind, mget. cbn -[write_resW fd_rangeb zlen]. rewrite Eg, EW'. reflexivity.
    - split; [split; [split; [reflexivity| lia]| unfold zlen; lia]|].
      split; [apply TrR_log; reflexivity|].
      split; [| reflexivity].
      apply (SR_set_g s mo w rs g1); [congruence| congruence| exact Hn| exact F1| exact F2| exact R3]. }
  destruct (write_resW s fd (bytes_of bs)) as [[r s1]|] eqn:EW; [|exfalso; eapply wpathP_munr_inv; exact Hp].
  apply wpathP_msys_bind_inv in Hp as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  rewrite refusable_plain_F in Hk by reflexivity. cbv beta iota in Hk.
  apply wpathP_mput_bind_inv in Hk. cbv beta in Hk. apply wpathP_mret_inv in Hk as (-> & -> & -> & -> & ->).
  apply dec_isW_Some in Hd as [-> _].
  destruct (write_resW_mo s fd (bytes_of bs) r s1 mo rsp mo1 evs (eq_sym G1) (eq_sym G2) EW Hst) as (M1 & M2).
  assert (Hev : evs = []) by (cbn [nstep] in Hst; exact (proj1 Hst)). subst evs.
  destruct (write_resW_tr s (ms_g rs) fd (bytes_of bs) r s1 Q1 Q2 EW) as (g1 & EW' & F1 & F2).
  pose proof (write_resW_range s fd (bytes_of bs) r s1 EW) as Rg.
  exists r, (ms_set_g g1 rs). split.
  - unfold mrpure, r_sys_write, mbind, mget. cbn -[write_resW fd_rangeb zlen]. rewrite Eg, EW'. reflexivity.
  - split; [split; [split; [reflexivity| lia]| unfold zlen, bytes_of in *; rewrite length_map in Rg; lia]|].
    split; [apply TrR_log; reflexivity|].
    split; [| rewrite (write_resW_p s fd (bytes_of bs) r s1 EW); reflexivity].
    apply (SR_set_g s1 mo1 w rs g1); [congruence| congruence| | exact F1| exact F2| exact R3].
    destruct (write_resW_fs s fd (bytes_of bs) r s1 EW) as [E | (i & d & E)].
    + rewrite M2, E, G2. exact Hn.
    + rewrite M2, E, G2. apply NAMEOK_SET. exact Hn.
Qed.

Lemma RMiE_read : forall fd n, RMiE (Rsysr n) (g_sys_readW fd n) (r_sys_read fd n).
Proof.
  intros fd n s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_readW in Hp. apply wpathP_mget_bind_inv in Hp. cbv beta in Hp.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)) eqn:Eg; [|exfalso; eapply wpathP_munr_inv; exact Hp].
  destruct (read_resW s fd n) as [[[r bs] s1]|] eqn:ER; [|exfalso; eapply wpathP_munr_inv; exact Hp].
  apply wpathP_pick_z_bind_inv in Hp as [B Hp]. cbv beta in Hp.
  apply wpathP_msys_bind_inv in Hp as (rsp & u & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  rewrite refusable_plain_F in Hk by reflexivity. cbv beta iota in Hk.
  apply wpathP_mput_bind_inv in Hk. cbv beta in Hk. apply wpathP_mret_inv in Hk as (-> & -> & -> & -> & ->).
  assert (Hn' : 0 < n <= 0x7ffff000).
  { apply andb_prop in Eg as [Eg E3]. apply andb_prop in Eg as [_ E2]. apply Z.ltb_lt in E2. apply Z.leb_le in E3. lia. }
  destruct (read_resW_mo s fd B n r bs s1 mo rsp mo1 evs Hn' (eq_sym G1) (eq_sym G2) ER Hst) as (M1 & M2).
  assert (Hev : evs = []) by (cbn [nstep] in Hst; exact (proj1 Hst)). subst evs.
  destruct (read_resW_tr s (ms_g rs) fd n r bs s1 Q1 Q2 ER) as (g1 & ER' & F1 & F2).
  pose proof (read_resW_range s fd n r bs s1 ltac:(lia) ER) as Rg.
  exists (r, map bv_unsigned bs), (ms_set_g g1 rs). split.
  - unfold mrpure, r_sys_read, mbind, mget. cbn -[read_resW fd_rangeb]. rewrite Eg, ER'. reflexivity.
  - split; [split; [reflexivity|]; cbn [fst snd]; split; [lia|];
            split; [exact (read_resW_nag s fd n r bs s1 ltac:(lia) ER)|];
            intros H0; destruct (proj2 Rg H0) as [Rg1 Rg2];
            split; [exact Rg1| unfold zlen in *; rewrite length_map; exact Rg2]|].
    split; [apply TrR_log; reflexivity|].
    split; [| rewrite (read_resW_p s fd n r bs s1 ER); reflexivity].
    apply (SR_set_g s1 mo1 w rs g1); [congruence| congruence| | exact F1| exact F2| exact R3].
    rewrite M2, (read_resW_fs s fd n r bs s1 ER), G2. exact Hn.
Qed.

Lemma RMiE_lseek : forall fd off whence, RMiE Rsys (g_sys_lseekW fd off whence) (r_sys_lseek fd off whence).
Proof.
  intros fd off whence s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_lseekW in Hp. apply wpathP_mget_bind_inv in Hp. cbv beta in Hp.
  destruct (negb (fd_rangeb fd)) eqn:Eg; [exfalso; eapply wpathP_munr_inv; exact Hp|].
  pose proof (seek_ghost_range s fd off whence) as Rg.
  destruct (seek_ghost s fd off whence) as [r e'|e|] eqn:Esk; [| |exfalso; eapply wpathP_munr_inv; exact Hp].
  2: apply wpathP_msys_inv in Hp as (rsp & evs & _ & Hst & Hd & -> & -> & Hw); rewrite refusable_plain_F in Hw by reflexivity; cbv iota in Hw; subst w'.
  2: apply dec_isW_Some in Hd as [-> _].
  2: destruct (lseek_mo s fd off whence mo rsp mo' evs (eq_sym G1) (eq_sym G2) Hst) as [-> Hm].
  2: rewrite Esk in Hm; destruct Hm as [_ ->].
  2: exists (- e), rs; split;
       [ unfold mrpure, r_sys_lseek, mbind, mget; cbn -[seek_ghost fd_rangeb];
         rewrite Eg, (seek_ghost_tr s (ms_g rs) fd off whence Q1 Q2), Esk; reflexivity
       | split; [split; [reflexivity| lia]|]; split; [apply TrR_nil|]; unfold SR; repeat split; assumption ].
  - clear Rg.
    apply wpathP_msys_bind_inv in Hp as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
    rewrite refusable_plain_F in Hk by reflexivity. cbv beta iota in Hk.
    apply wpathP_mput_bind_inv in Hk. cbv beta in Hk. apply wpathP_mret_inv in Hk as (-> & -> & -> & -> & ->).
    apply dec_isW_Some in Hd as [-> _].
    destruct (lseek_mo s fd off whence mo rsp mo1 evs (eq_sym G1) (eq_sym G2) Hst) as [-> Hm].
    rewrite Esk in Hm. destruct Hm as (_ & M1 & M2).
    exists (bv_unsigned r), (ms_set_g (set_ghost (fd_insert (gs_fds (ms_g rs)) (Z_to_bv 64 fd) e') (gs_fs (ms_g rs)) (ms_g rs)) rs).
    split.
    + unfold mrpure, r_sys_lseek, r_ghost, mbind, mget, mupd. cbn -[seek_ghost fd_rangeb].
      rewrite Eg, (seek_ghost_tr s (ms_g rs) fd off whence Q1 Q2), Esk. reflexivity.
    + split; [split; [reflexivity| pose proof (bv_unsigned_in_range 64 r); lia]|]. split; [apply TrR_log; reflexivity|].
      split; [|reflexivity].
      apply (SR_set_g _ mo1 w rs); cbn [gs_fds gs_fs set_ghost]; [congruence| congruence| | congruence| congruence| exact R3].
      rewrite M2, G2. exact Hn.
Qed.

Lemma RMiE_close : forall fd, RMiE Rsys (g_sys_close fd) (r_sys_close fd).
Proof.
  intros fd s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_close in Hp. cbv zeta in Hp.
  destruct ((fd =? -1) || fd_rangeb fd) eqn:Eg; [|exfalso; eapply wpathP_munr_inv; exact Hp].
  set (k := if fd =? -1 then 2 ^ 32 - 1 else fd) in *.
  assert (Hnode : forall rsp mo1 evs, nstep (if fd =? -1 then NCloseNeg else NClose fd) mo rsp mo1 evs ->
            evs = [] /\ match fd_lookup (m_fds mo) (Z_to_bv 64 k) with
                        | None => rsp = efferr EBADF /\ mo1 = mo
                        | Some _ => rsp = eff0 (Z_to_bv 64 0) /\ mo1 = with_fds (fd_remove (m_fds mo) (Z_to_bv 64 k)) mo
                        end).
  { intros rsp mo1 evs H. subst k. destruct (fd =? -1); cbn [nstep] in H.
    - exact H.
    - destruct H as (-> & _ & H). split; [reflexivity| exact H]. }
  apply wpathP_msys_bind_inv in Hp as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  replace (fs_refusable (if fd =? -1 then NCloseNeg else NClose fd) mo) with false in Hk
    by (destruct (fd =? -1); symmetry; apply refusable_plain_F; reflexivity).
  cbv beta in Hk. destruct (Hnode rsp mo1 evs Hst) as [-> Hm].
  assert (Er : mrpure (r_sys_close fd) rs
               = Some (match fd_lookup (ms_fds rs) (Z_to_bv 64 k) with
                       | None => (- EBADF, rs)
                       | Some _ => (0, ms_set_g (close_ghost k (ms_g rs)) rs)
                       end)).
  { unfold mrpure, r_sys_close, r_ghost, mbind, mget, mupd. cbv zeta. rewrite Eg. cbn -[fd_lookup].
    fold k. destruct (fd_lookup (ms_fds rs) (Z_to_bv 64 k)); reflexivity. }
  rewrite R1 in Er. destruct (fd_lookup (m_fds mo) (Z_to_bv 64 k)) as [e|] eqn:L; destruct Hm as [-> ->].
  - rewrite (dec_rz_val zero_ok 0 ltac:(lia) eq_refl) in Hd. injection Hd as <-. cbn in Hk.
    destruct Hk as (E & -> & -> & ->). injection E as <- <-.
    exists 0, (ms_set_g (close_ghost k (ms_g rs)) rs). split; [exact Er|].
    split; [split; [reflexivity| lia]|]. split; [apply TrR_log; reflexivity|].
    split; [|reflexivity].
    apply (SR_set_g _ _ w rs); unfold close_ghost; cbn [gs_fds gs_fs set_ghost m_fds m_fs with_fds];
      [rewrite G1; reflexivity| rewrite G2; reflexivity| | rewrite Q1; reflexivity| rewrite Q2; reflexivity| exact R3].
    cbn [m_fs with_fds]. exact Hn.
  - rewrite (dec_rz_err zero_ok EBADF ltac:(unfold EBADF; lia)) in Hd. injection Hd as <-.
    replace (- EBADF =? 0) with false in Hk by reflexivity. cbv iota in Hk.
    apply wpathP_mret_inv in Hk as (-> & -> & -> & -> & ->).
    exists (- EBADF), rs. split; [exact Er|]. split; [split; [reflexivity| unfold EBADF; lia]|].
    split; [apply TrR_nil|]. unfold SR. repeat split; assumption.
Qed.

Lemma RMiE_fcntl : forall fd c a, RMiE Rsys (g_sys_fcntl fd c a) (r_sys_fcntl fd c a).
Proof.
  intros fd c a0 s mo w rs tr a s' mo' w' HS Hp.
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_fcntl in Hp.
  destruct ((c =? F_SETFD) && fd_rangeb fd) eqn:Eg; [|exfalso; eapply wpathP_munr_inv; exact Hp].
  apply wpathP_msys_inv in Hp as (rsp & evs & _ & Hst & Hd & -> & -> & Hw). rewrite refusable_plain_F in Hw by reflexivity. cbv iota in Hw. subst w'.
  cbn [nstep] in Hst. destruct Hst as (-> & -> & Hr).
  assert (Er : mrpure (r_sys_fcntl fd c a0) rs
               = Some (match gfd (ms_g rs) fd with None => - EBADF | Some _ => 0 end, rs)).
  { unfold mrpure, r_sys_fcntl, mbind, mget, mret. rewrite Eg. reflexivity. }
  unfold gfd in Er. change (gs_fds (ms_g rs)) with (ms_fds rs) in Er. rewrite R1 in Er.
  destruct (fd_lookup (m_fds mo) (Z_to_bv 64 fd)); subst rsp.
  - rewrite (dec_rz_val zero_ok 0 ltac:(lia) eq_refl) in Hd. injection Hd as <-.
    exists 0, rs. split; [exact Er|]. split; [split; [reflexivity| lia]|]. split; [apply TrR_nil|].
    unfold SR. repeat split; assumption.
  - rewrite (dec_rz_err zero_ok EBADF ltac:(unfold EBADF; lia)) in Hd. injection Hd as <-.
    exists (- EBADF), rs. split; [exact Er|]. split; [split; [reflexivity| unfold EBADF; lia]|].
    split; [apply TrR_nil|]. unfold SR. repeat split; assumption.
Qed.

End Fields.
