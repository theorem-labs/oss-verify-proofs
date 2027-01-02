(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import MState ITree Nodes Decode RelSpec RelSpecF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzH Require Import GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzH Require Import GzioNodesMF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzInst Require Import GzSt.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzM Require Import MRel MSoundW.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.PlainE0.GzEq Require Import GzRef PDW PDNodes PDPaths PDSound.
Import ListNotations.
Import OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib.ITree.Exc.
Local Open Scope Z_scope.

Local Notation wz := (Z_to_bv 64).

(* ------------------------------------------------------------------------- *)
(* Path rules                                                                *)
(* ------------------------------------------------------------------------- *)

Lemma wpathP_mget_bind : forall {B} (f : GSt -> M GSt B) s mo w tr b s' mo' w',
  wpathP PnG (mbind mget f s) mo w tr (Ok (b, s')) mo' w' -> wpathP PnG (f s s) mo w tr (Ok (b, s')) mo' w'.
Proof. intros B f s mo w tr b s' mo' w' H. exact H. Qed.

Lemma wpathP_mupd_bind : forall {B} (u : GSt -> GSt) (f : unit -> M GSt B) s mo w tr b s' mo' w',
  wpathP PnG (mbind (mupd u) f s) mo w tr (Ok (b, s')) mo' w' -> wpathP PnG (f tt (u s)) mo w tr (Ok (b, s')) mo' w'.
Proof. intros B u f s mo w tr b s' mo' w' H. exact H. Qed.

Lemma wpathP_mret : forall {A} (a : A) (s : GSt) mo w tr b s' mo' w',
  wpathP PnG (mret a s) mo w tr (Ok (b, s')) mo' w' -> b = a /\ s' = s /\ mo' = mo /\ tr = [] /\ w' = w.
Proof.
  intros A a s mo w tr b s' mo' w' H. cbn in H. destruct H as (E & -> & -> & ->). injection E as -> ->. auto.
Qed.

Lemma wpathP_munr : forall {A} (s : GSt) mo w tr (b : A) (s' : GSt) mo' w',
  wpathP PnG (munr (A := A) s) mo w tr (Ok (b, s')) mo' w' -> False.
Proof. intros A s mo w tr b s' mo' w' H. cbn in H. destruct H as [E _]. discriminate E. Qed.

(** A node, then the rest. *)
Lemma wpathP_msys_bind : forall {A B} n (dec : resp -> option A) (f : A -> M GSt B) s mo w tr b s' mo' w',
  wpathP PnG (mbind (msys n dec) f s) mo w tr (Ok (b, s')) mo' w' ->
  exists rsp a mo1 evs tr', PnG n mo /\ nstep n mo rsp mo1 evs /\ dec rsp = Some a /\ tr = evs ++ tr'
    /\ (if fs_refusable n mo then refused n mo rsp = hd false w /\ wpathP PnG (f a s) mo1 (tl w) tr' (Ok (b, s')) mo' w'
        else wpathP PnG (f a s) mo1 w tr' (Ok (b, s')) mo' w').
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
Lemma wpathP_msys : forall {A} n (dec : resp -> option A) (s : GSt) mo w tr a s' mo' w',
  wpathP PnG (msys n dec s) mo w tr (Ok (a, s')) mo' w' ->
  exists rsp evs, PnG n mo /\ nstep n mo rsp mo' evs /\ dec rsp = Some a /\ s' = s /\ tr = evs
    /\ (if fs_refusable n mo then refused n mo rsp = hd false w /\ w' = tl w else w' = w).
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

(* ------------------------------------------------------------------------- *)
(* fcntl                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma RMi_fcntl : forall fd c a0, RMi Rsys (g_sys_fcntl fd c a0) (r_sys_fcntl fd c a0).
Proof.
  intros fd c a0 s mo w rs tr a s' mo' w' HS Hp. unfold g_sys_fcntl, r_sys_fcntl in *.
  destruct ((c =? F_SETFD) && fd_rangeb fd) eqn:Eg; [| destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)].
  destruct (wpathP_msys _ _ _ _ _ _ _ _ _ _ Hp) as (rsp & evs & _ & Hst & Hd & -> & -> & Hw).
  cbn [fs_refusable] in Hw. subst w'.
  destruct Hst as (-> & -> & Heff).
  pose proof HS as ((Hfd & _) & Hrfd & _).
  exists (match fd_lookup (m_fds mo) (wz fd) with None => - EBADF | Some _ => 0 end), rs.
  split; [unfold rpure, mbind, mget, mret, r_gfd; cbn; rewrite Hrfd; reflexivity|].
  revert Heff. destruct (fd_lookup (m_fds mo) (wz fd)); intros Heff; subst rsp.
  - rewrite dec_rz_val in Hd by (try lia; reflexivity). injection Hd as <-.
    split; [split; [reflexivity| lia]|]. split; [reflexivity|]. split; [reflexivity| exact HS].
  - rewrite dec_rz_err in Hd by (unfold EBADF; lia). injection Hd as <-.
    split; [split; [reflexivity| unfold EBADF; lia]|]. split; [reflexivity|]. split; [reflexivity| exact HS].
Qed.

(* ------------------------------------------------------------------------- *)
(* close                                                                     *)
(* ------------------------------------------------------------------------- *)

(** SR after the fd table loses the descriptor [k] on all three sides. *)
Lemma SR_close : forall s mo w rs k,
  SR s mo w rs ->
  SR (close_ghost k s) (with_fds (fd_remove (m_fds mo) (wz k)) mo) w (rs_fds (fd_remove (r_fds rs) (wz k)) rs).
Proof.
  intros s mo w rs k ((H1 & H2 & H3 & H4) & H5 & H6 & H7). unfold SR, call_pre_g, close_ghost, rs_fds.
  cbn [gs_fds gs_fs set_ghost r_fds r_fs r_w]. rewrite m_fds_with_fds, m_fs_with_fds.
  rewrite H1, H5. repeat split; first [reflexivity | assumption].
Qed.

Lemma RMi_close : forall fd, RMi Rsys (g_sys_close fd) (r_sys_close fd).
Proof.
  intros fd s mo w rs tr a s' mo' w' HS Hp. unfold g_sys_close, r_sys_close in *. cbv zeta in *.
  destruct ((fd =? -1) || fd_rangeb fd) eqn:Eg; [| destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)].
  destruct (wpathP_msys_bind _ _ _ _ _ _ _ _ _ _ _ Hp) as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  assert (Hr : fs_refusable (if fd =? -1 then NCloseNeg else NClose fd) mo = false) by (destruct (fd =? -1); reflexivity).
  rewrite Hr in Hk.
  pose proof HS as ((Hfd & _) & Hrfd & _).
  set (k := if fd =? -1 then 2 ^ 32 - 1 else fd) in *.
  assert (Hnode : evs = [] /\
            ((fd_lookup (m_fds mo) (wz k) <> None /\ rsp = eff0 (wz 0) /\ mo1 = with_fds (fd_remove (m_fds mo) (wz k)) mo)
             \/ (fd_lookup (m_fds mo) (wz k) = None /\ rsp = efferr EBADF /\ mo1 = mo))).
  { unfold k. destruct (fd =? -1).
    - destruct Hst as [Hev H]. split; [exact Hev|]. revert H.
      destruct (fd_lookup (m_fds mo) (wz (2 ^ 32 - 1))); intros [-> ->]; [left| right]; auto; split; auto; discriminate.
    - destruct Hst as (Hev & _ & H). split; [exact Hev|]. revert H.
      destruct (fd_lookup (m_fds mo) (wz fd)); intros [-> ->]; [left| right]; auto; split; auto; discriminate. }
  clearbody k.
  destruct Hnode as (-> & [(Hlk & -> & ->) | (Hlk & -> & ->)]).
  - rewrite dec_rz_val in Hd by (try lia; reflexivity). injection Hd as <-. cbn [Z.eqb] in Hk.
    apply wpathP_mupd_bind in Hk. destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
    exists 0, (rs_fds (fd_remove (r_fds rs) (wz k)) rs).
    split; [unfold rpure, mbind, mget, mput, mret; cbn; rewrite Hrfd; destruct (fd_lookup (m_fds mo) (wz k)) eqn:E;
            [reflexivity| contradiction]|].
    split; [split; [reflexivity| lia]|]. split; [reflexivity|]. split; [reflexivity| apply SR_close; exact HS].
  - rewrite dec_rz_err in Hd by (unfold EBADF; lia). injection Hd as <-.
    replace (- EBADF =? 0) with false in Hk by reflexivity.
    destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
    exists (- EBADF), rs.
    split; [unfold rpure, mbind, mget, mret; cbn; rewrite Hrfd, Hlk; reflexivity|].
    split; [split; [reflexivity| unfold EBADF; lia]|]. split; [reflexivity|]. split; [reflexivity| exact HS].
Qed.

(* ------------------------------------------------------------------------- *)
(* lseek                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma wpathP_mput_bind : forall {B} (x : GSt) (f : unit -> M GSt B) s mo w tr b s' mo' w',
  wpathP PnG (mbind (mput x) f s) mo w tr (Ok (b, s')) mo' w' -> wpathP PnG (f tt x) mo w tr (Ok (b, s')) mo' w'.
Proof. intros B x f s mo w tr b s' mo' w' H. exact H. Qed.

Lemma dec_exact_some : forall x rsp v, dec_exact x rsp = Some v -> v = x.
Proof.
  intros x rsp v. unfold dec_exact. destruct (dec_ret rsp) as [v'|]; [|discriminate].
  destruct (v' =? x) eqn:E; [|discriminate]. intros H. injection H as <-. apply Z.eqb_eq. exact E.
Qed.

(** SR after the fd table changes the same way on all three sides. *)
Lemma SR_set_fds : forall s mo w rs F,
  SR s mo w rs -> SR (set_ghost F (gs_fs s) s) (with_fds F mo) w (rs_fds F rs).
Proof.
  intros s mo w rs F ((H1 & H2 & H3 & H4) & H5 & H6 & H7). unfold SR, call_pre_g, rs_fds.
  cbn [gs_fds gs_fs set_ghost r_fds r_fs r_w]. rewrite m_fds_with_fds, m_fs_with_fds.
  repeat split; first [reflexivity | assumption].
Qed.

(** The plain ghost's lseek answer is the reference's, from the same fd table and file system. *)
Lemma seek_ghost_r : forall s rs fd off wh, gs_fds s = r_fds rs -> gs_fs s = r_fs rs ->
  seek_ghost s fd off wh = r_seek rs fd off wh.
Proof.
  intros [p fds fs] [fds' fs' nx w] fd off wh E1 E2. cbn in E1, E2. subst fds' fs'. apply r_seek_eq.
Qed.

Lemma seek_ghost_err : forall s fd off wh e, seek_ghost s fd off wh = SkErr e -> e = EBADF \/ e = EINVAL.
Proof.
  intros s fd off wh e. unfold seek_ghost.
  destruct (gfd s fd) as [en|]; [|intros H; injection H as <-; auto].
  destruct (fe_file en) as [[p cur]|]; [|discriminate].
  destruct (fs_lookup (gs_fs s) p) as [data|]; [|discriminate].
  destruct (lseek_base (wz wh) cur (len_word data)) as [base|]; [|discriminate].
  destruct (lseek_dest base (wz off)) as [r|]; [discriminate| intros H; injection H as <-; auto].
Qed.

(** lps's lseek answer ([Lib.Nodes.lseek_res]) from a model whose fd table and file system are the ghost's. *)
Lemma lseek_res_seek : forall s mo fd off wh eff mo', gs_fds s = m_fds mo -> gs_fs s = m_fs mo ->
  lseek_res fd off wh mo eff mo' ->
  match seek_ghost s fd off wh with
  | SkErr e => eff = efferr e /\ mo' = mo
  | SkTo r e' => eff = eff0 r /\ mo' = with_fds (fd_insert (m_fds mo) (wz fd) e') mo
  | SkNone => False
  end.
Proof.
  intros s mo fd off wh eff mo' E1 E2. unfold seek_ghost, gfd, lseek_res. rewrite E1, E2. cbv zeta.
  destruct (fd_lookup (m_fds mo) (wz fd)) as [en|]; [|auto].
  destruct (fe_file en) as [[p cur]|]; [|auto].
  destruct (fs_lookup (m_fs mo) p) as [data|]; [|auto].
  destruct (lseek_base (wz wh) cur (len_word data)) as [base|]; [|auto].
  destruct (lseek_dest base (wz off)) as [r|]; auto.
Qed.

Lemma RMi_lseek : forall fd off wh, RMi Rsys (g_sys_lseek fd off wh) (r_sys_lseek fd off wh).
Proof.
  intros fd off wh s mo w rs tr a s' mo' w' HS Hp. unfold g_sys_lseek, r_sys_lseek in *.
  apply wpathP_mget_bind in Hp.
  pose proof HS as ((Hfd & Hfs & _) & Hrfd & Hrfs & _).
  assert (Esk : r_seek rs fd off wh = seek_ghost s fd off wh) by (symmetry; apply seek_ghost_r; congruence).
  destruct (negb (fd_rangeb fd)) eqn:Er; [destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)|].
  destruct (seek_ghost s fd off wh) as [r e'|e|] eqn:Esg.
  - (* a new offset *)
    cbv zeta in Hp.
    destruct (negb (is_wfd s fd) || wr_roomb (set_ghost (fd_insert (gs_fds s) (wz fd) e') (gs_fs s) s) fd 0) eqn:Ew;
      [| destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)].
    destruct (wpathP_msys_bind _ _ _ _ _ _ _ _ _ _ _ Hp) as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
    cbn [fs_refusable] in Hk. destruct Hst as [-> Hl].
    pose proof (lseek_res_seek s mo fd off wh rsp mo1 Hfd Hfs Hl) as Hm. rewrite Esg in Hm. destruct Hm as [-> ->].
    apply dec_exact_some in Hd. subst v.
    apply wpathP_mput_bind in Hk. destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
    exists (bv_unsigned r), (rs_fds (fd_insert (m_fds mo) (wz fd) e') rs).
    split; [unfold rpure, mbind, mget, mput, mret; cbn; rewrite Esk; rewrite ?Esg, ?Hrfd; reflexivity|].
    split; [split; [reflexivity| pose proof (bv_unsigned_in_range _ r) as Hb; unfold bv_modulus in Hb; lia]|].
    split; [reflexivity|]. split; [reflexivity|].
    rewrite Hfd. replace (gs_fs s) with (gs_fs s) by reflexivity. apply SR_set_fds. exact HS.
  - (* an errno *)
    destruct (wpathP_msys _ _ _ _ _ _ _ _ _ _ Hp) as (rsp & evs & _ & Hst & Hd & -> & -> & Hw).
    cbn [fs_refusable] in Hw. subst w'. destruct Hst as [-> Hl].
    pose proof (lseek_res_seek s mo fd off wh rsp mo' Hfd Hfs Hl) as Hm. rewrite Esg in Hm. destruct Hm as [-> ->].
    apply dec_exact_some in Hd. subst a.
    exists (- e), rs.
    split; [unfold rpure, mbind, mget, mret; cbn; rewrite Esk; rewrite ?Esg; reflexivity|].
    split; [split; [reflexivity| destruct (seek_ghost_err _ _ _ _ _ Esg) as [->| ->]; unfold EBADF, EINVAL; lia]|].
    split; [reflexivity|]. split; [reflexivity| exact HS].
  - destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp).
Qed.

(* ------------------------------------------------------------------------- *)
(* The name premises across a file system change                             *)
(* ------------------------------------------------------------------------- *)

(** [fs_set] adds its key to the keys [fs_under] / [fs_entry_under] read and keeps every other key (on any image,
    sorted or not); [fs_lookup] then finds the new data at the key and the old data elsewhere. *)
Lemma fsu_set : forall fs p d q, fs_under (fs_set fs p d) q = dir_prefixb q p || fs_under fs q.
Proof.
  induction fs as [|[k d0] r IH]; intros p d q; cbn [fs_set]; [reflexivity|].
  destruct (path_ltb p k); [reflexivity|].
  destruct (path_eqb p k) eqn:E; cbn [fs_under].
  - apply path_eqb_eq in E. subst k. destruct (dir_prefixb q p); reflexivity.
  - rewrite IH. destruct (dir_prefixb q k), (dir_prefixb q p); reflexivity.
Qed.

Lemma fse_cons : forall q d r c,
  fs_entry_under ((q, d) :: r) c = fs_entry_under [(q, d)] c || fs_entry_under r c.
Proof.
  intros q d r c. cbn [fs_entry_under].
  destruct (path_strip_prefix (c ++ [slash_byte]) q); [rewrite orb_false_r|]; reflexivity.
Qed.

Lemma fse_set : forall fs p d c,
  fs_entry_under (fs_set fs p d) c = fs_entry_under [(p, d)] c || fs_entry_under fs c.
Proof.
  induction fs as [|[k d0] r IH]; intros p d c; cbn [fs_set].
  - replace (fs_entry_under [] c) with false by reflexivity. rewrite orb_false_r. reflexivity.
  - destruct (path_ltb p k); [apply fse_cons|].
    destruct (path_eqb p k) eqn:E.
    + apply path_eqb_eq in E. subst k. rewrite (fse_cons p d r), (fse_cons p d0 r).
      change (fs_entry_under [(p, d0)] c) with (fs_entry_under [(p, d)] c).
      destruct (fs_entry_under [(p, d)] c); reflexivity.
    + rewrite (fse_cons k d0 (fs_set r p d)), IH, (fse_cons k d0 r).
      destruct (fs_entry_under [(k, d0)] c), (fs_entry_under [(p, d)] c); reflexivity.
Qed.

Lemma fsl_set : forall fs p d q, fs_lookup (fs_set fs p d) q = if path_eqb q p then Some d else fs_lookup fs q.
Proof.
  induction fs as [|[k d0] r IH]; intros p d q; cbn [fs_set]; [reflexivity|].
  destruct (path_ltb p k); [reflexivity|].
  destruct (path_eqb p k) eqn:E; cbn [fs_lookup].
  - apply path_eqb_eq in E. subst k. destruct (path_eqb q p); reflexivity.
  - rewrite IH. destruct (path_eqb q k) eqn:E1, (path_eqb q p) eqn:E2; try reflexivity.
    apply path_eqb_eq in E1. apply path_eqb_eq in E2. subst. rewrite path_eqb_refl in E. discriminate E.
Qed.

(** A key already in the image is already counted. *)
Lemma fsu_key : forall fs p d0 q, fs_lookup fs p = Some d0 -> fs_under fs q = dir_prefixb q p || fs_under fs q.
Proof.
  induction fs as [|[k d1] r IH]; intros p d0 q H; cbn [fs_lookup] in H; [discriminate H|].
  cbn [fs_under]. destruct (path_eqb p k) eqn:E.
  - apply path_eqb_eq in E. subst k. destruct (dir_prefixb q p); reflexivity.
  - rewrite (IH p d0 q H). destruct (dir_prefixb q k), (dir_prefixb q p); reflexivity.
Qed.

Lemma fse_key : forall fs p d0 c, fs_lookup fs p = Some d0 ->
  fs_entry_under fs c = fs_entry_under [(p, d0)] c || fs_entry_under fs c.
Proof.
  induction fs as [|[k d1] r IH]; intros p d0 c H; cbn [fs_lookup] in H; [discriminate H|].
  rewrite (fse_cons k d1 r). destruct (path_eqb p k) eqn:E.
  - apply path_eqb_eq in E. subst k. injection H as Hd. subst d1.
    destruct (fs_entry_under [(p, d0)] c); reflexivity.
  - rewrite (IH p d0 c H). destruct (fs_entry_under [(k, d1)] c), (fs_entry_under [(p, d0)] c); reflexivity.
Qed.

Lemma fsu_set_key : forall fs p d0 d q, fs_lookup fs p = Some d0 -> fs_under (fs_set fs p d) q = fs_under fs q.
Proof.
  intros fs p d0 d q H. rewrite fsu_set, (fsu_key fs p d0 q H). destruct (dir_prefixb q p); reflexivity.
Qed.

Lemma fse_set_key : forall fs p d0 d c, fs_lookup fs p = Some d0 ->
  fs_entry_under (fs_set fs p d) c = fs_entry_under fs c.
Proof.
  intros fs p d0 d c H. rewrite fse_set, (fse_key fs p d0 c H).
  change (fs_entry_under [(p, d)] c) with (fs_entry_under [(p, d0)] c).
  destruct (fs_entry_under [(p, d0)] c); reflexivity.
Qed.

(** A write rewrites a file the image holds: the name premises stay. *)
Lemma names_set_key : forall FS p d0 d, fs_lookup FS p = Some d0 -> gzio_name_ok FS -> gzio_name_canon FS ->
  gzio_name_ok (fs_set FS p d) /\ gzio_name_canon (fs_set FS p d).
Proof.
  intros FS p d0 d Hl Hok Hcn. unfold gzio_name_ok, gzio_name_canon in *.
  rewrite (fsu_set_key FS p d0 d _ Hl), (fse_set_key FS p d0 d _ Hl). split; [|exact Hcn].
  intros Hu. rewrite fsl_set.
  match goal with |- context [path_eqb ?q p] => destruct (path_eqb q p) eqn:E; [|exact (Hok Hu)] end.
  apply path_eqb_eq in E. rewrite <- E in Hl. rewrite (Hok Hu) in Hl. discriminate Hl.
Qed.

(** SR after the fd table and the file system change the same way on all three sides. *)
Lemma SR_set : forall s mo w rs F FS, SR s mo w rs -> gzio_name_ok FS -> gzio_name_canon FS ->
  SR (set_ghost F FS s) (with_fds F (with_fs FS mo)) w (rs_fs FS (rs_fds F rs)).
Proof.
  intros s mo w rs F FS (_ & _ & _ & H7) Hok Hcn. unfold SR, call_pre_g, rs_fds, rs_fs.
  cbn [gs_fds gs_fs set_ghost r_fds r_fs r_w]. rewrite m_fds_with_fds, m_fs_with_fds, m_fs_with_fs.
  repeat split; first [reflexivity | assumption].
Qed.

(* ------------------------------------------------------------------------- *)
(* write                                                                     *)
(* ------------------------------------------------------------------------- *)

Lemma rpure_sys_write : forall fd bs rs, fd_rangeb fd && (1 <=? zlen bs) = true ->
  rpure (r_sys_write fd bs) rs = r_write rs fd (bytes_of bs).
Proof.
  intros fd bs rs E. unfold r_sys_write, rpure, mbind, mget, mput, mret. rewrite E. cbn.
  destruct (r_write rs fd (bytes_of bs)) as [[r s1]|]; reflexivity.
Qed.

Lemma len_bytes_of : forall bs, zlen bs < 2 ^ 62 -> bv_unsigned (len_word (bytes_of bs)) = zlen bs.
Proof.
  intros bs H. unfold len_word, bytes_of. rewrite length_map. unfold zlen in H |- *. apply unsigned_lit.
  split; [apply Nat2Z.is_nonneg|]. eapply Z.lt_trans; [exact H| reflexivity].
Qed.

Lemma RMi_write : forall fd bs, RMi (Rsysw bs) (g_sys_write fd bs) (r_sys_write fd bs).
Proof.
  intros fd bs s mo w rs tr a s' mo' w' HS Hp. unfold g_sys_write in Hp. apply wpathP_mget_bind in Hp.
  destruct (fd_rangeb fd && (1 <=? zlen bs)) eqn:Eg; [| destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)].
  destruct (wr_roomb s fd (zlen bs)) eqn:Hroom; [| destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)].
  destruct (wpathP_msys_bind _ _ _ _ _ _ _ _ _ _ _ Hp) as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  cbn [fs_refusable] in Hk. destruct Hst as [-> Hw].
  pose proof (dec_exact_some _ _ _ Hd) as Hv. subst v.
  apply wpathP_mupd_bind in Hk. destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
  rewrite (rpure_sys_write fd bs rs Eg).
  pose proof HS as ((Hfd & Hfs & Hok & Hcn) & Hrfd & Hrfs & _).
  assert (Hz0 : 1 <= zlen bs). { apply andb_true_iff in Eg as [_ E1]. apply Z.leb_le. exact E1. }
  unfold write_res in Hw. unfold wr_roomb, gfd in Hroom. unfold write_ghost, r_write, r_gfd, r_write_ghost.
  cbv zeta in Hw |- *. rewrite Hfd, Hfs in Hroom. rewrite Hfd, Hfs. rewrite Hrfd, Hrfs.
  destruct (fd_lookup (m_fds mo) (wz fd)) as [[ch|p off|p off|p off|p off| |sk|i w0|r0 w0| |x14a x14b x14c|x15|x16|x17a x17b]|];
    try discriminate Hroom.
  - (* a write fd *)
    destruct (fs_lookup (m_fs mo) p) as [data|] eqn:Ed; [|discriminate Hroom].
    destruct Hw as [_ ->].
    apply andb_true_iff in Hroom as [Hroom _]. apply andb_true_iff in Hroom as [_ Hsz]. apply Z.ltb_lt in Hsz.
    assert (Hlen : bv_unsigned (len_word (bytes_of bs)) = zlen bs) by (apply len_bytes_of; unfold WFILE_MAX in Hsz; lia).
    eexists _, _. split; [reflexivity|].
    unfold Rsysw, Rsys. rewrite Hlen. split; [split; [split; [reflexivity| lia]| lia]|].
    split; [reflexivity|]. split; [reflexivity|].
    apply SR_set; [exact HS| exact (proj1 (names_set_key _ _ _ _ Ed Hok Hcn))
                  | exact (proj2 (names_set_key _ _ _ _ Ed Hok Hcn))].
  - (* an append fd *)
    destruct (fs_lookup (m_fs mo) p) as [data|] eqn:Ed; [|discriminate Hroom].
    destruct (rw_pos_einvalb off (Z.of_nat (length (bytes_of bs)))) eqn:Ei.
    + exfalso. destruct Hw as [-> _]. unfold dec_exact, efferr in Hd.
      rewrite dec_ret_eff0, ret_z_errno in Hd by (unfold EINVAL; lia).
      destruct (- EINVAL =? zlen bs) eqn:E; [apply Z.eqb_eq in E; unfold EINVAL in E; lia| discriminate Hd].
    +
      apply andb_true_iff in Hroom as [Hroom _]. apply andb_true_iff in Hroom as [_ Hsz]. apply Z.ltb_lt in Hsz.
      assert (Hlen : bv_unsigned (len_word (bytes_of bs)) = zlen bs)
        by (apply len_bytes_of; unfold WFILE_MAX in Hsz; lia).
      assert (Hlb : Z.of_nat (length (bytes_of bs)) = zlen bs)
        by (unfold bytes_of, zlen; rewrite length_map; reflexivity).
      assert (Hbig : (append_max_bytes <=? Z.of_nat (length data))%Z = false)
        by (apply Z.leb_gt; unfold append_max_bytes; unfold WFILE_MAX in Hsz; lia).
      assert (Hcut : append_cut data (bytes_of bs) = bytes_of bs)
        by (apply append_cut_fits; rewrite Hlb; unfold append_max_bytes; unfold WFILE_MAX in Hsz; lia).
      rewrite ?Hbig, Hcut in Hw. rewrite ?Hbig, ?Hcut.
      destruct Hw as [_ ->].
      eexists _, _. split; [reflexivity|].
      unfold Rsysw, Rsys. rewrite Hlen. split; [split; [split; [reflexivity| lia]| lia]|].
      split; [reflexivity|]. split; [reflexivity|].
      apply SR_set; [exact HS| exact (proj1 (names_set_key _ _ _ _ Ed Hok Hcn))
                    | exact (proj2 (names_set_key _ _ _ _ Ed Hok Hcn))].
Qed.

(* ------------------------------------------------------------------------- *)
(* read                                                                      *)
(* ------------------------------------------------------------------------- *)

(** The buffer address is a pick; the path takes some value. *)
Lemma wpathP_pick_z_bind : forall {B} (f : Z -> M GSt B) s mo w tr b s' mo' w',
  wpathP PnG (mbind pick_z f s) mo w tr (Ok (b, s')) mo' w' -> exists z, wpathP PnG (f z s) mo w tr (Ok (b, s')) mo' w'.
Proof.
  intros B f s mo w tr b s' mo' w' H.
  destruct (wpathP_mbind_inv pick_z f s mo w tr b s' mo' w' H) as (a & s1 & mo1 & w1 & tr1 & tr2 & H1 & H2 & ->).
  unfold pick_z in H1. cbn in H1. destruct H1 as [bs (E & -> & -> & ->)]. injection E as <- <-.
  eexists. exact H2.
Qed.

Lemma rpure_sys_read : forall fd n rs, fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000) = true ->
  rpure (r_sys_read fd n) rs = match r_read rs fd n with Some (r, bs, s1) => Some ((r, bs), s1) | None => None end.
Proof.
  intros fd n rs E. unfold r_sys_read, rpure, mbind, mget, mput, mret. rewrite E. cbn.
  destruct (r_read rs fd n) as [[[r bs] s1]|]; reflexivity.
Qed.

Lemma RMi_read : forall fd n, RMi (Rsysr n) (g_sys_read fd n) (r_sys_read fd n).
Proof.
  intros fd n s mo w rs tr a s' mo' w' HS Hp. unfold g_sys_read in Hp. apply wpathP_mget_bind in Hp.
  destruct (fd_rangeb fd && (0 <? n) && (n <=? 0x7ffff000)) eqn:Eg; [| destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)].
  destruct (rd_emptyb s fd) eqn:He; [| destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)].
  destruct (wpathP_pick_z_bind _ _ _ _ _ _ _ _ _ Hp) as [B Hp1].
  destruct (wpathP_msys_bind _ _ _ _ _ _ _ _ _ _ _ Hp1) as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  cbn [fs_refusable] in Hk. apply wpathP_mupd_bind in Hk.
  destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
  rewrite (rpure_sys_read fd n rs Eg).
  pose proof HS as ((Hfd & Hfs & _) & Hrfd & Hrfs & _).
  assert (Hn : 0 < n).
  { apply andb_true_iff in Eg as [Eg _]. apply andb_true_iff in Eg as [_ Eg]. apply Z.ltb_lt. exact Eg. }
  cbn [nstep] in Hst. destruct Hst as [-> Hst].
  unfold rd_emptyb, gfd in He. unfold read_ghost, r_read. cbv zeta.
  rewrite Hfd, Hfs in He. rewrite Hfd. rewrite Hrfd, Hrfs.
  destruct (fd_lookup (m_fds mo) (wz fd)) as [[ch|p off|p off|p off|p off| |sk|i w0|r0 w0| |x14a x14b x14c|x15|x16|x17a x17b]|]; try discriminate He.
  destruct (fs_lookup (m_fs mo) p) as [[|c data]|] eqn:Ed; try discriminate He.
  (* In the linux-process-semantics model, an empty file's read has no position test, so no case split here *)
  destruct Hst as [_ ->].
  rewrite file_read_unguarded, skipn_nil, firstn_nil.
  eexists _, _. split; [reflexivity|].
  split; [unfold Rsysr, zlen; cbn [fst snd map length]; split; [reflexivity|]; split; [lia|];
          split; [lia| reflexivity]|].
  split; [reflexivity|]. split; [reflexivity|].
  apply SR_set_fds. exact HS.
Qed.

(* ------------------------------------------------------------------------- *)
(* open                                                                      *)
(* ------------------------------------------------------------------------- *)

(** GzM/MRel's [open_pathb] (lps's read open of "." binds a directory, GzSt's ghost a file; of [] or a long name it
    reads no refusal bit): the three facts the open needs of the bytes. *)
Lemma open_pathb_facts : forall path, open_pathb path = true ->
  (path_max <=? length (bytes_of path))%nat = false /\ bytes_of path <> []
  /\ path_eqb (bytes_of path) dot_path = false.
Proof.
  intros path H. destruct path as [|c [|c2 path']]; [discriminate H| |].
  - cbn [open_pathb] in H. split; [reflexivity|]. split; [unfold bytes_of; cbn [map]; discriminate|].
    unfold bytes_of, dot_path. cbn [map path_eqb]. rewrite andb_true_r. unfold bv_eqb. rewrite !Z_to_bv_unsigned.
    change (bv_wrap 8 46) with 46. change (bv_wrap 8 c) with (c mod 256). apply negb_true_iff in H. exact H.
  - cbn [open_pathb] in H. apply Nat.ltb_lt in H.
    split; [unfold bytes_of, path_max; rewrite length_map; apply Nat.leb_gt; exact H|].
    split; [unfold bytes_of; cbn [map]; discriminate|].
    unfold bytes_of, dot_path. cbn [map path_eqb]. apply andb_false_r.
Qed.

Lemma openable_pathb : forall path fs, open_pathb path = true ->
  openable_b (bytes_of path) fs = match fs_lookup fs (bytes_of path) with Some _ => true | None => false end.
Proof.
  intros path fs H. destruct (open_pathb_facts path H) as (Hl & Hne & Hdot). unfold openable_b. rewrite Hl.
  destruct (bytes_of path) as [|b bs']; [contradiction|]. rewrite Hdot. reflexivity.
Qed.

Lemma fs_errs_open : forall p fl, fs_errs (open_node p fl) = openat_errnos.
Proof. intros p fl. unfold open_node. destruct (Z.ldiff fl open_ignored_flags =? 0); reflexivity. Qed.

Lemma nsafe_open_slash : forall p fl mo, nsafe (open_node p fl) mo -> path_has_slash p = false.
Proof.
  intros p fl mo. unfold open_node. destruct (Z.ldiff fl open_ignored_flags =? 0); cbn [nsafe];
    [intros [H _]; exact H | intros (_ & _ & _ & _ & H & _); exact H].
Qed.

(** The open reads a refusal bit exactly where the reference does. *)
Lemma refusable_ropen : forall path fl mo rs, open_pathb path = true -> r_fds rs = m_fds mo -> r_fs rs = m_fs mo ->
  fs_refusable (open_node (bytes_of path) fl) mo = r_open_okb rs (bytes_of path) fl && r_fd_free rs.
Proof.
  intros path fl mo rs Hp E1 E2. unfold open_node, r_open_okb, r_fd_free, open_word. rewrite E1, E2.
  destruct (Z.ldiff fl open_ignored_flags =? 0) eqn:E0.
  - rewrite refusable_open, (openable_pathb path (m_fs mo) Hp). unfold fd_freeb. apply andb_comm.
  - cbn [fs_refusable]. unfold fd_freeb, wcreate_creates. cbv zeta.
    destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))); destruct (fs_under (m_fs mo) (bytes_of path));
      destruct (fs_lookup (m_fs mo) (bytes_of path));
      destruct (Z.ldiff fl open_ignored_flags =? excl_append_create_flags) eqn:E1';
      destruct (Z.ldiff fl open_ignored_flags =? append_create_flags) eqn:E2';
      destruct (is_excl_create (Z.ldiff fl open_ignored_flags)) eqn:E3; cbn [negb andb orb]; try reflexivity.
    all: apply Z.eqb_eq in E2'; rewrite E2' in E3; vm_compute in E3; discriminate E3.
Qed.

(** A refusable open the step does not refuse succeeds: lps binds GzSt's entry at the lowest fd and leaves GzSt's
    file system. *)
Lemma open_unrefused : forall path fl mo rsp mo1 evs,
  open_pathb path = true ->
  fs_refusable (open_node (bytes_of path) fl) mo = true ->
  nstep (open_node (bytes_of path) fl) mo rsp mo1 evs -> refused (open_node (bytes_of path) fl) mo rsp = false ->
  evs = [] /\ rsp = eff0 (alloc_fd (m_fds mo)) /\ fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None
  /\ m_fds mo1 = fd_insert (m_fds mo) (alloc_fd (m_fds mo)) (open_entry (bytes_of path) fl)
  /\ m_fs mo1 = open_fs (m_fs mo) (bytes_of path) fl
  /\ ((open_word fl =? 0) = true \/ fs_under (m_fs mo) (bytes_of path) = false).
Proof.
  intros path fl mo rsp mo1 evs Hp Hr Hst Hu.
  pose proof (unrefused_fo _ _ _ _ _ Hst Hu) as Hfo. clear Hu Hst.
  unfold open_entry, open_fs, open_appendb, open_word.
  revert Hr Hfo. unfold open_node. destruct (Z.ldiff fl open_ignored_flags =? 0) eqn:E0; intros Hr Hu.
  - (* the read open *)
    rewrite refusable_open, (openable_pathb path (m_fs mo) Hp) in Hr. apply andb_prop in Hr as [Hf Ho].
    unfold fd_freeb in Hf. destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))) eqn:Ef; cbn in Hf; [discriminate Hf|].
    destruct (open_pathb_facts path Hp) as (Hl & Hne & Hdot).
    apply nstep_fo_open in Hu as [-> Hu]. rewrite Hl in Hu.
    destruct (bytes_of path) as [|b bs'] eqn:Eb; [contradiction|]. rewrite Hdot in Hu. cbv beta iota in Hu.
    destruct (fs_lookup (m_fs mo) (b :: bs')) eqn:El; cbn in Ho; [|discriminate Ho].
    unfold open_result_fo in Hu. cbv zeta in Hu. rewrite Ef in Hu. destruct Hu as [-> ->].
    rewrite m_fds_with_fds, m_fs_with_fds. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
    split; [reflexivity|]. split; [reflexivity|]. left. reflexivity.
  - (* a write-create open *)
    cbn [fs_refusable] in Hr. apply andb_prop in Hr as [Hf Hc]. unfold fd_freeb in Hf.
    destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))) eqn:Ef; cbn in Hf; [discriminate Hf|].
    unfold wcreate_creates in Hc. cbv zeta in Hc.
    apply nstep_fo_openf in Hu. unfold wcreate_res_fo, create_res_fo in Hu. cbv beta zeta in Hu. rewrite Ef in Hu.
    destruct (Z.ldiff fl open_ignored_flags =? excl_append_create_flags) eqn:E1;
      [| destruct (Z.ldiff fl open_ignored_flags =? append_create_flags) eqn:E2;
         [| destruct (is_excl_create (Z.ldiff fl open_ignored_flags))]];
      destruct (fs_under (m_fs mo) (bytes_of path)); try destruct (fs_lookup (m_fs mo) (bytes_of path));
      cbn [negb andb] in Hc; try discriminate Hc; cbv beta iota in Hu;
      apply Ok_inj in Hu as (-> & -> & ->);
      rewrite ?orb_true_r, ?orb_false_r;
      rewrite m_fds_with_fds, m_fs_with_fds, m_fs_with_fs;
      repeat split; first [reflexivity | right; reflexivity].
Qed.

(** An open that reads no refusal bit fails, and leaves the model. *)
Lemma open_unrefusable : forall path fl mo rsp mo1 evs,
  open_pathb path = true ->
  fs_refusable (open_node (bytes_of path) fl) mo = false ->
  nstep (open_node (bytes_of path) fl) mo rsp mo1 evs ->
  evs = [] /\ mo1 = mo /\ exists e, rsp = efferr e /\ 1 <= e <= 4095.
Proof.
  intros path fl mo rsp mo1 evs Hp Hr Hst.
  apply nstep_mf_iff in Hst as [Hu | [Hr' _]]; [| rewrite Hr' in Hr; discriminate Hr].
  revert Hr Hu. unfold open_node. destruct (Z.ldiff fl open_ignored_flags =? 0) eqn:E0; intros Hr Hu.
  - (* the read open *)
    rewrite refusable_open, (openable_pathb path _ Hp) in Hr.
    destruct (open_pathb_facts path Hp) as (Hl & Hne & Hdot).
    apply nstep_fo_open in Hu as [-> Hu]. rewrite Hl in Hu.
    destruct (bytes_of path) as [|b bs'] eqn:Eb; [contradiction|]. rewrite Hdot in Hu. cbv beta iota in Hu.
    destruct (fs_lookup (m_fs mo) (b :: bs')) eqn:El.
    + unfold open_result_fo in Hu. cbv zeta in Hu. unfold fd_freeb in Hr.
      destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo))); cbn [andb] in Hr; [|discriminate Hr].
      destruct Hu as (e & Hin & -> & ->). split; [reflexivity|]. split; [reflexivity|].
      exists e. split; [reflexivity| exact (openat_errnos_range e Hin)].
    + destruct Hu as [-> ->]. split; [reflexivity|]. split; [reflexivity|].
      exists ENOENT. split; [reflexivity| unfold ENOENT; lia].
  - (* a write-create open *)
    cbn [fs_refusable] in Hr. unfold fd_freeb, wcreate_creates in Hr. cbv zeta in Hr.
    apply nstep_fo_openf in Hu. unfold wcreate_res_fo, create_res_fo in Hu. cbv beta zeta in Hu.
    destruct (Z.ldiff fl open_ignored_flags =? excl_append_create_flags);
      [| destruct (Z.ldiff fl open_ignored_flags =? append_create_flags);
         [| destruct (is_excl_create (Z.ldiff fl open_ignored_flags))]];
      destruct (fs_under (m_fs mo) (bytes_of path)); try destruct (fs_lookup (m_fs mo) (bytes_of path));
      destruct (fd_lookup (m_fds mo) (alloc_fd (m_fds mo)));
      cbn [negb andb] in Hr; cbv beta iota in Hu;
      first [ discriminate Hr
            | apply Ok_inj in Hu as (-> & -> & ->); split; [reflexivity|]; split; [reflexivity|];
              eexists; split; [reflexivity| unfold EEXIST, EISDIR; lia]
            | destruct Hu as (e & Hin & Hu); apply Ok_inj in Hu as (-> & -> & ->);
              split; [reflexivity|]; split; [reflexivity|];
              exists e; split; [reflexivity| exact (openat_errnos_range e Hin)] ].
Qed.

(** The plain decoder, on an answer left abstract.  (On the answer [eff0 (alloc_fd fds)] itself, unfolding the
    decoder makes the kernel walk alloc_fd's 4096-step scan at Qed: about 100 s a lemma.) *)
Lemma dec_open_g_sign : forall fds ok rsp v, dec_open_g fds ok rsp = Some v ->
  (v < 0 /\ dec_rz fd_ok rsp = Some v) \/ (0 <= v /\ ok = true /\ v = bv_unsigned (alloc_fd fds)).
Proof.
  intros fds ok rsp v H. unfold dec_open_g in H.
  destruct (dec_rz fd_ok rsp) as [v'|] eqn:Ed; [|discriminate H]. cbv beta iota in H.
  destruct (v' <? 0) eqn:E1.
  - injection H as <-. left. split; [apply Z.ltb_lt; exact E1| first [reflexivity | exact Ed]].
  - destruct ok; [|discriminate H].
    destruct (v' =? bv_unsigned (alloc_fd fds)) eqn:E2; [|discriminate H].
    destruct (fd_lookup fds (alloc_fd fds)); [discriminate H|].
    injection H as <-. right. apply Z.ltb_ge in E1. apply Z.eqb_eq in E2.
    split; [exact E1| split; [reflexivity| exact E2]].
Qed.

Lemma dec_open_g_err : forall fds ok e v, 1 <= e <= 4095 -> dec_open_g fds ok (efferr e) = Some v -> v = - e.
Proof.
  intros fds ok e v He H. unfold dec_open_g in H. rewrite dec_rz_err in H by exact He. cbv beta iota in H.
  destruct (- e <? 0) eqn:E; [cbn in H; injection H as <-; reflexivity| apply Z.ltb_ge in E; lia].
Qed.

(** The reference's open, past its guard. *)
Lemma rpure_sys_open_ok : forall path fl md rs,
  fd_names_path (r_fds rs) (bytes_of path) = false ->
  r_open_okb rs (bytes_of path) (Z.lor fl O_LARGEFILE) && r_fd_free rs = true ->
  let p := bytes_of path in let fl' := Z.lor fl O_LARGEFILE in let v := bv_unsigned (alloc_fd (r_fds rs)) in
  let upd s0 := rs_fs (open_fs (r_fs s0) p fl') (rs_fds (fd_insert (r_fds s0) (Z_to_bv 64 v) (open_entry p fl')) s0) in
  rpure (r_sys_open path fl md) rs =
  match r_w rs with
  | [] => Some (v, upd rs)
  | true :: w0 => Some (- ENOMEM, rs_w w0 rs)
  | false :: w0 => Some (v, upd (rs_w w0 rs))
  end.
Proof.
  intros path fl md rs E1 E2. cbv zeta. unfold r_sys_open, rpure.
  cbv beta iota zeta delta [mbind mget ebind bind r_bit fst snd].
  rewrite E1, E2. destruct (r_w rs) as [|[|] w0]; reflexivity.
Qed.

Lemma rpure_sys_open_err : forall path fl md rs,
  fd_names_path (r_fds rs) (bytes_of path) = false ->
  r_open_okb rs (bytes_of path) (Z.lor fl O_LARGEFILE) && r_fd_free rs = false ->
  rpure (r_sys_open path fl md) rs = Some (- r_open_errno rs (bytes_of path) (Z.lor fl O_LARGEFILE), rs).
Proof.
  intros path fl md rs E1 E2. unfold r_sys_open, rpure.
  cbv beta iota zeta delta [mbind mget ebind bind fst snd].
  rewrite E1, E2. reflexivity.
Qed.

Lemma r_open_errno_range : forall rs p fl, 1 <= r_open_errno rs p fl <= 4095.
Proof.
  intros rs p fl. unfold r_open_errno.
  destruct (negb (r_fd_free rs)); [unfold EMFILE; lia|]. destruct (open_word fl =? 0); [unfold ENOENT; lia|].
  destruct (fs_under (r_fs rs) p); [unfold EISDIR; lia| unfold EEXIST; lia].
Qed.

(** A slash-free name continues no key's directory and shows no entry. *)
Lemma has_slash_mid : forall a b, path_has_slash (a ++ slash_byte :: b) = true.
Proof.
  intros a b. unfold path_has_slash. apply existsb_exists. exists slash_byte.
  split; [apply in_or_app; right; left; reflexivity| apply bv_eqb_refl].
Qed.

Lemma strip_prefix_app : forall pre p rest, path_strip_prefix pre p = Some rest -> p = pre ++ rest.
Proof.
  induction pre as [|a pre IH]; intros p rest H; cbn in H.
  - injection H as <-. reflexivity.
  - destruct p as [|b p]; [discriminate H|]. destruct (bv_eqb a b) eqn:E; [|discriminate H].
    apply bv_eqb_eq in E. subst b. cbn. f_equal. apply IH. exact H.
Qed.

Lemma dirpre_slash : forall q p, path_has_slash p = false -> dir_prefixb q p = false.
Proof.
  intros q p Hsl. destruct (dir_prefixb q p) eqn:E; [|reflexivity]. exfalso.
  apply dir_prefixb_app in E as [r ->]. rewrite has_slash_mid in Hsl. discriminate Hsl.
Qed.

Lemma entry1_slash : forall q p d, path_has_slash p = false -> fs_entry_under [(p, d)] q = false.
Proof.
  intros q p d Hsl. cbn [fs_entry_under]. destruct (path_strip_prefix (q ++ [slash_byte]) p) as [rest|] eqn:E;
    [|reflexivity].
  exfalso. apply strip_prefix_app in E. subst p. rewrite <- app_assoc in Hsl. cbn [app] in Hsl.
  rewrite has_slash_mid in Hsl. discriminate Hsl.
Qed.

(** A create of a slash-free name that is no directory keeps the name premises. *)
Lemma names_set_new : forall FS p d, path_has_slash p = false -> fs_under FS p = false ->
  gzio_name_ok FS -> gzio_name_canon FS -> gzio_name_ok (fs_set FS p d) /\ gzio_name_canon (fs_set FS p d).
Proof.
  intros FS p d Hsl Hu Hok Hcn. unfold gzio_name_ok, gzio_name_canon in *.
  rewrite fsu_set, fse_set, (dirpre_slash _ _ Hsl), (entry1_slash _ _ d Hsl). cbn [orb]. split; [|exact Hcn].
  intros Hu'. rewrite fsl_set.
  match goal with |- context [path_eqb ?q p] => destruct (path_eqb q p) eqn:E; [|exact (Hok Hu')] end.
  apply path_eqb_eq in E. rewrite <- E in Hu. rewrite Hu in Hu'. discriminate Hu'.
Qed.

Lemma names_open_fs : forall FS p fl, path_has_slash p = false ->
  (open_word fl =? 0) = true \/ fs_under FS p = false ->
  gzio_name_ok FS -> gzio_name_canon FS -> gzio_name_ok (open_fs FS p fl) /\ gzio_name_canon (open_fs FS p fl).
Proof.
  intros FS p fl Hsl Hc Hok Hcn. unfold open_fs.
  destruct (open_word fl =? 0) eqn:E0; [split; assumption|].
  destruct Hc as [Hc|Hu]; [discriminate Hc|].
  destruct (open_appendb fl); [unfold append_open_fs; destruct (fs_lookup FS p); [split; assumption|]|];
    apply names_set_new; assumption.
Qed.

Lemma SR_w : forall s mo w w' rs, SR s mo w rs -> SR s mo w' (rs_w w' rs).
Proof.
  intros s mo w w' rs (H1 & H2 & H3 & _). split; [exact H1|]. split; [exact H2|]. split; [exact H3| reflexivity].
Qed.

Lemma RMi_open : forall path fl md, open_pathb path = true ->
  RMi Ropen (g_sys_open path fl md) (r_sys_open path fl md).
Proof.
  intros path fl md Hpath s mo w rs tr a s' mo' w' HS Hp. unfold g_sys_open in Hp. apply wpathP_mget_bind in Hp.
  cbv zeta in Hp.
  destruct (open_guard s (bytes_of path) (Z.lor fl O_LARGEFILE)) eqn:Eg; [destruct (wpathP_munr _ _ _ _ _ _ _ _ Hp)|].
  destruct (wpathP_msys_bind _ _ _ _ _ _ _ _ _ _ _ Hp) as (rsp & v & mo1 & evs & tr' & HPn & Hst & Hd & -> & Hk).
  pose proof HS as ((Hfd & Hfs & Hok & Hcn) & Hrfd & Hrfs & Hrw).
  destruct HPn as (Hsafe & _ & Hmi & _).
  assert (Hng : fd_names_path (r_fds rs) (bytes_of path) = false).
  { rewrite Hrfd, <- Hfd. apply orb_false_iff in Eg as [Eg _]. apply orb_false_iff in Eg as [Eg _]. exact Eg. }
  pose proof (refusable_ropen path (Z.lor fl O_LARGEFILE) mo rs Hpath Hrfd Hrfs) as HK.
  rewrite Hfd in Hd.
  destruct (fs_refusable (open_node (bytes_of path) (Z.lor fl O_LARGEFILE)) mo) eqn:Er.
  - symmetry in HK. destruct Hk as [Hb Hk].
    destruct (refused (open_node (bytes_of path) (Z.lor fl O_LARGEFILE)) mo rsp) eqn:Ef.
    + (* refused: an injected errno, and the reference's -ENOMEM *)
      destruct (refused_refusal _ _ _ _ _ Hst Ef) as (e & Hin & -> & -> & ->).
      rewrite fs_errs_open in Hin. pose proof (openat_errnos_range e Hin) as He.
      apply (dec_open_g_err _ _ _ _ He) in Hd. subst v.
      replace (0 <=? - e) with false in Hk by (symmetry; apply Z.leb_gt; lia).
      destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
      destruct w as [|b0 w0]; [discriminate Hb|]. cbn [hd tl] in Hb |- *. subst b0.
      rewrite (rpure_sys_open_ok path fl md rs Hng HK), Hrw.
      eexists _, _. split; [reflexivity|].
      split; [unfold Ropen, ENOMEM; split; [intros; lia|]; split; [split; intros; lia|]; split; lia|].
      split; [reflexivity|]. split; [reflexivity|]. apply SR_w with (w := true :: w0). exact HS.
    + (* not refused: the open succeeds on both sides *)
      pose proof (dec_open_g_sign _ _ _ _ Hd) as Hsg.
      destruct (open_unrefused path _ mo rsp mo1 evs Hpath Er Hst Ef) as (-> & -> & Hfree & Hmf & Hms & Hcr).
      pose proof (alloc_fd_range mo Hmi Hfree) as Hrg.
      destruct Hsg as [(Hneg & Hdz) | (Hv0 & _ & Ev)].
      { exfalso. apply dec_rz_Some in Hdz as [(e & Ee & -> & He) | (_ & _ & Hv)]; [|lia].
        apply (eff0_not_efferr (bv_unsigned (alloc_fd (m_fds mo))) e); [lia| exact He|].
        rewrite Z_to_bv_bv_unsigned. exact Ee. }
      replace (0 <=? v) with true in Hk by (symmetry; apply Z.leb_le; exact Hv0).
      apply wpathP_mupd_bind in Hk. destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
      rewrite (rpure_sys_open_ok path fl md rs Hng HK), Hrw.
      pose proof (names_open_fs (m_fs mo) (bytes_of path) (Z.lor fl O_LARGEFILE) (nsafe_open_slash _ _ _ Hsafe) Hcr
                    Hok Hcn) as [N1 N2].
      rewrite Hrfd, <- Ev.
      assert (Ewz : Z_to_bv 64 v = alloc_fd (m_fds mo)) by (rewrite Ev; apply Z_to_bv_bv_unsigned).
      destruct w as [|b0 w0]; [| cbn [hd] in Hb; subst b0];
        (eexists _, _; split; [reflexivity|];
         split; [unfold Ropen; split; [intros _; reflexivity|]; split; [split; intros; lia|]; split; lia|];
         split; [reflexivity|]; split; [reflexivity|];
         unfold SR, call_pre_g, open_ghost, rs_fs, rs_fds, rs_w; cbn [gs_fds gs_fs set_ghost r_fds r_fs r_w tl];
         rewrite ?Hmf, ?Hms, ?Hfd, ?Hfs, ?Hrfd, ?Hrfs, ?Ewz;
         repeat split; first [reflexivity | assumption]).
  - (* no refusal bit: both fail, nothing changes *)
    symmetry in HK.
    destruct (open_unrefusable path _ mo rsp mo1 evs Hpath Er Hst) as (-> & -> & e & -> & He).
    apply (dec_open_g_err _ _ _ _ He) in Hd. subst v.
    replace (0 <=? - e) with false in Hk by (symmetry; apply Z.leb_gt; lia).
    destruct (wpathP_mret _ _ _ _ _ _ _ _ _ Hk) as (-> & -> & -> & -> & ->).
    rewrite (rpure_sys_open_err path fl md rs Hng HK).
    pose proof (r_open_errno_range rs (bytes_of path) (Z.lor fl O_LARGEFILE)) as Hre.
    eexists _, _. split; [reflexivity|].
    split; [unfold Ropen; split; [intros; lia|]; split; [split; intros; lia|]; split; lia|].
    split; [reflexivity|]. split; [reflexivity| exact HS].
Qed.
