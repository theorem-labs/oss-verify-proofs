(** * MgEq.MgSoundO — the opens and the unlink: GzStW's [g_sys_openW] / [g_unlinkatW] against MgRef's
      [r_sys_open] / [r_unlinkat], answer for answer.

    [RMiE_openW]: on a [Pn ne] path the plain open of a nonempty name shorter than PATH_MAX answers what the
    reference answers, with the same fd table and file system after.  The ghost lets only absolute names through
    ([GzStW.open_guardW]), so MgRef's refusable test, refusals and principal answer (read at the root) are the
    model's ([MgRef.ms_refusable_eq], [MgRef.ms_errno_eq], [MgRef.ms_prin_eq]).  At a refusable node the word's
    letter decides: [Some k] is a refusal with the k-th refusal errno on both sides; [None], an exhausted word, or a
    node that is not refusable takes the principal answer ([MgNodesMF.unrefused_cases]): the lowest free fd, bound
    as GzSt's [open_ghost] binds it ([GzM.MFile.open_node_ans]), or the principal errno.  An errno answer at a node
    whose principal answer is no errno is a refusal ([open_node_errno_in] with [MgNodesMF.refused_of_in]).  The
    one name fact read is [NAMEOK_OPEN]: the open's file system ([GzSt.open_fs]) keeps [nameok].
    [RMiE_open] is RelHyps' open field (the sealed name, [Ropen]).  [RMiE_unlinkW] is the same for unlinkat(path, 0)
    with [NAMEOK_REM]: the removal's file system ([GzSt.unlink_fs]) keeps [nameok]. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import MState ITree Nodes Decode RelSpec RelSpecF Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO MuslSealMg GzioHarness.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzStW GzOpenMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.GzM Require Import MRel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MFile.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW MgPDPaths MgPDNodes MgRef MgSoundStmt MgSound MgSoundF.
Import ListNotations.
Import OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib.ITree.Exc.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------------- *)
(* Errnos and the decoder                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma dec_open_g_err : forall fds ok e, 1 <= e <= 4095 -> dec_open_g fds ok (efferr e) = Some (- e).
Proof.
  intros fds ok e He. unfold dec_open_g. rewrite (dec_rz_err fd_ok e He).
  replace (- e <? 0) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity.
Qed.

Lemma dec_open_g_neg : forall fds ok rsp v, dec_open_g fds ok rsp = Some v -> v < 0 ->
  exists e, rsp = efferr e /\ v = - e /\ 1 <= e <= 4095.
Proof.
  intros fds ok rsp v H Hv. unfold dec_open_g in H.
  destruct (dec_rz fd_ok rsp) as [v0|] eqn:E; [|discriminate H].
  destruct (dec_rz_Some fd_ok rsp v0 E) as [(e & -> & -> & He) | (-> & _ & Hv0)].
  - replace (- e <? 0) with true in H by (symmetry; apply Z.ltb_lt; lia). injection H as <-. exists e. auto.
  - destruct (v0 <? 0) eqn:L; [apply Z.ltb_lt in L; lia|].
    destruct (ok && (v0 =? bv_unsigned (alloc_fd fds)) && match fd_lookup fds (alloc_fd fds) with
                                                           | None => true | Some _ => false end);
      [injection H as <-; lia| discriminate H].
Qed.

Lemma dec_open_g_val : forall fds ok rsp v, dec_open_g fds ok rsp = Some v -> 0 <= v ->
  ok = true /\ v = bv_unsigned (alloc_fd fds) /\ fd_lookup fds (alloc_fd fds) = None.
Proof.
  intros fds ok rsp v H Hv. unfold dec_open_g in H.
  destruct (dec_rz fd_ok rsp) as [v0|]; [|discriminate H].
  destruct (v0 <? 0) eqn:L; [injection H as <-; apply Z.ltb_lt in L; lia|].
  destruct (ok && (v0 =? bv_unsigned (alloc_fd fds)) && match fd_lookup fds (alloc_fd fds) with
                                                         | None => true | Some _ => false end) eqn:E;
    [|discriminate H].
  injection H as <-. apply andb_prop in E as [E E3]. apply andb_prop in E as [E1 E2].
  apply Z.eqb_eq in E2. split; [exact E1|]. split; [exact E2|].
  destruct (fd_lookup fds (alloc_fd fds)); [discriminate E3| reflexivity].
Qed.

(** The lowest fd's answer decodes only when the ghost lets the open succeed. *)
Lemma dec_open_g_succ : forall mo ok v, minv mo -> fd_lookup (m_fds mo) (alloc_fd (m_fds mo)) = None ->
  dec_open_g (m_fds mo) ok (eff0 (alloc_fd (m_fds mo))) = Some v -> ok = true /\ v = bv_unsigned (alloc_fd (m_fds mo)).
Proof.
  intros mo ok v Hmi Hfree H. destruct (Z_lt_le_dec v 0) as [Hv|Hv].
  - exfalso. destruct (dec_open_g_neg _ _ _ _ H Hv) as (e & E & _ & He).
    pose proof (alloc_fd_range mo Hmi Hfree) as Hr.
    apply (eff0_not_efferr (bv_unsigned (alloc_fd (m_fds mo))) e); [lia| exact He|].
    rewrite Z_to_bv_bv_unsigned. exact E.
  - destruct (dec_open_g_val _ _ _ _ H Hv) as (Ho & Ev & _). split; assumption.
Qed.

(* ------------------------------------------------------------------------- *)
(* The model's opens and unlink: flags, events, errno answers                *)
(* ------------------------------------------------------------------------- *)

(** A word with no bit outside [open_ignored_flags] is a 64-bit word. *)
Lemma read_word_bound : forall fl, Z.ldiff fl open_ignored_flags = 0 -> 0 <= fl < 2 ^ 64.
Proof.
  intros fl H.
  assert (Ha : Z.land fl open_ignored_flags = fl).
  { apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec.
    pose proof (f_equal (fun x => Z.testbit x k) H) as Hb. cbv beta in Hb.
    rewrite Z.ldiff_spec, Z.bits_0 in Hb.
    destruct (Z.testbit fl k), (Z.testbit open_ignored_flags k); cbn in *; congruence. }
  assert (Hi : Z.land open_ignored_flags (Z.ones 64) = open_ignored_flags) by (vm_compute; reflexivity).
  assert (H0 : 0 <= fl).
  { rewrite <- Ha. apply Z.land_nonneg. right. apply Z.leb_le. vm_compute. reflexivity. }
  assert (E : Z.land fl (Z.ones 64) = fl).
  { rewrite <- Ha. rewrite <- Z.land_assoc, Hi. reflexivity. }
  rewrite Z.land_ones in E by lia.
  pose proof (Z.mod_pos_bound fl (2 ^ 64) (Z.pow_pos_nonneg 2 64 ltac:(lia) ltac:(lia))) as Hm.
  rewrite E in Hm. exact Hm.
Qed.

(** [nsafe] at an open node gives the flags [GzM.MFile.open_node_ans] reads. *)
Lemma oflags_of_nsafe : forall p fl mo, nsafe (open_node p fl) mo -> oflags_okb fl = true.
Proof.
  intros p fl mo H. unfold oflags_okb. unfold open_node in H.
  destruct (Z.ldiff fl open_ignored_flags =? 0) eqn:E0.
  - apply Z.eqb_eq in E0. destruct (read_word_bound fl E0) as [B1 B2].
    apply andb_true_iff. split; [apply andb_true_iff; split; [apply Z.leb_le; exact B1| apply Z.ltb_lt; exact B2]|].
    unfold open_word. rewrite E0. reflexivity.
  - cbn [nsafe] in H. destruct H as ([B1 B2] & Hw & _).
    apply andb_true_iff. split; [apply andb_true_iff; split; [apply Z.leb_le; exact B1| apply Z.ltb_lt; exact B2]|].
    unfold open_word. rewrite Hw. apply orb_true_r.
Qed.

Lemma open_node_file : forall p fl, file_nodeb (open_node p fl) = true.
Proof. intros p fl. unfold open_node. destruct (Z.ldiff fl open_ignored_flags =? 0); reflexivity. Qed.

Lemma open_node_abs : forall p fl, Fs.path_absolute p = true -> node_abs (open_node p fl) = true.
Proof. intros p fl H. unfold open_node. destruct (Z.ldiff fl open_ignored_flags =? 0); exact H. Qed.

Lemma open_node_evs : forall p fl mo rsp mo' evs, nstep (open_node p fl) mo rsp mo' evs -> evs = [].
Proof.
  intros p fl mo rsp mo' evs H. unfold open_node in H.
  destruct (Z.ldiff fl open_ignored_flags =? 0); cbn [nstep wcreate_res] in H; destruct H as [E _]; exact E.
Qed.

Lemma unlink_evs : forall p mo rsp mo' evs, nstep (NUnlinkat p false) mo rsp mo' evs -> evs = [].
Proof. intros p mo rsp mo' evs H. cbn [nstep unlink_res] in H. destruct H as [E _]. exact E. Qed.

(** Every errno answer of a write-create open is in [MgRefuse.node_errs_c] (MgPDNodes' [open_errno_in] for the
    read open). *)
Lemma openf_errno_in : forall p fl mo e mo' evs, 1 <= e <= 4095 -> nstep (NOpenF p fl) mo (efferr e) mo' evs ->
  In e (node_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) (NOpenF p fl)).
Proof.
  intros p fl mo e mo' evs He H. cbn [nstep wcreate_res] in H. destruct H as [_ H].
  cbn [node_errs_c]. unfold open_errs_c, oarm_errs. apply in_app_iff.
  assert (Hone : forall e0, efferr e = RelSpec.efferr_r e0 -> 1 <= e0 <= 4095 -> e = e0).
  { intros e0 E He0. exact (efferr_inj e e0 He He0 E). }
  unfold RelSpecF.orel in H. destruct H as [(e' & Hin & E & _) | H].
  - left. unfold RelSpecF.oerrs in Hin. rewrite (Hone e' E (errs_small_range e' (walk_small _ _ _ Hin))). exact Hin.
  - right. unfold RelSpecF.oarm_rel, RelSpecF.ores_of in H.
    destruct (Z.ldiff fl open_ignored_flags =? 0).
    + destruct (Fs.wr_res (Fs.resolve_res (oword_md (Z.ldiff fl open_ignored_flags)) (m_fs mo) (m_cwd mo) p))
        as [k [i| |[|]|lb]|par nm|kn|pre| | |dp nm]; cbn [RelSpec.resolved_rel rd_arm_errs] in H |- *;
        first
          [ contradiction
          | (unfold RelSpec.open_ok_rel in H; destruct H as [(e' & Hin & E & _) | (_ & E & _)];
             [ rewrite (Hone e' E (openat_errnos_range e' Hin)); exact Hin
             | exfalso; exact (alloc_fd_not_efferr _ e He (eq_sym E)) ])
          | (destruct H as [E _]; left; symmetry; apply Hone; [exact E| unfold ELOOP, ENOENT, ENOTDIR; lia]) ].
    + destruct (wc_excl (Z.ldiff fl open_ignored_flags)), (wc_app (Z.ldiff fl open_ignored_flags));
      destruct (Fs.wr_res (Fs.resolve_res (oword_md (Z.ldiff fl open_ignored_flags)) (m_fs mo) (m_cwd mo) p))
        as [k [i| |[|]|lb]|par nm|kn|pre| | |dp nm]; cbn [RelSpecF.create_arm_rel cr_arm_errs] in H |- *;
        cbv zeta in H;
        first
          [ contradiction
          | (destruct H as [E _]; left; symmetry; apply Hone; [exact E| unfold ENOENT, ENOTDIR, ELOOP, EEXIST, EISDIR; lia])
          | (unfold RelSpec.open_ok_rel in H; destruct H as [(e' & Hin & E & _) | (_ & E & _)];
             [ rewrite (Hone e' E (openat_errnos_range e' Hin)); exact Hin
             | exfalso; exact (alloc_fd_not_efferr _ e He (eq_sym E)) ])
          | (unfold RelSpecF.wr_ok_rel in H; destruct H as [(e' & Hin & E & _) | (_ & E & _)];
             [ rewrite (Hone e' E (openat_errnos_range e' Hin)); exact Hin
             | exfalso; exact (alloc_fd_not_efferr _ e He (eq_sym E)) ])
          | (unfold RelSpecF.txt_rel in H; destruct H as [(Hw & E & _) | H];
             [ rewrite Hw; apply in_app_iff; left; left; symmetry; apply Hone; [exact E| unfold ETXTBSY; lia]
             | apply in_app_iff; right; unfold RelSpecF.wr_ok_rel in H;
               destruct H as [(e' & Hin & E & _) | (_ & E & _)];
               [ rewrite (Hone e' E (openat_errnos_range e' Hin)); exact Hin
               | exfalso; exact (alloc_fd_not_efferr _ e He (eq_sym E)) ] ]) ].
Qed.

Lemma open_node_errno_in : forall p fl mo e mo' evs, 1 <= e <= 4095 -> nstep (open_node p fl) mo (efferr e) mo' evs ->
  In e (node_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) (open_node p fl)).
Proof.
  intros p fl mo e mo' evs He H. unfold open_node in *.
  destruct (Z.ldiff fl open_ignored_flags =? 0).
  - exact (open_errno_in p mo e mo' evs He H).
  - exact (openf_errno_in p fl mo e mo' evs He H).
Qed.

Lemma ul_lists_range : forall x,
  In x unlink_before_slashes_errnos \/ In x unlink_before_type_errnos \/ In x unlinkat_errnos -> 1 <= x <= 4095.
Proof. intros x H. apply errs_small_range. destruct H as [H|[H|H]]; small_tac. Qed.

(** Every errno answer of unlinkat(path, 0) is in [MgRefuse.node_errs_c]. *)
Lemma unlink_errno_in : forall p mo e mo' evs, 1 <= e <= 4095 -> nstep (NUnlinkat p false) mo (efferr e) mo' evs ->
  In e (node_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) (NUnlinkat p false)).
Proof.
  intros p mo e mo' evs He H. cbn [nstep unlink_res] in H. destruct H as [_ H].
  cbn [node_errs_c]. unfold unlink_errs_c. apply in_app_iff.
  assert (Hone : forall e0, efferr e = RelSpec.efferr_r e0 -> 1 <= e0 <= 4095 -> e = e0).
  { intros e0 E He0. exact (efferr_inj e e0 He He0 E). }
  unfold RelSpecF.urel in H. destruct H as [(e' & Hin & E & _) | H].
  - left. unfold RelSpecF.uerrs in Hin. rewrite (Hone e' E (errs_small_range e' (walk_small _ _ _ Hin))). exact Hin.
  - right. unfold RelSpecF.ures_of in H. destruct (Fs.resolve_parent (m_fs mo) (m_cwd mo) p) as [[r lk] ts].
    destruct r as [k [i| |d|lb]|par nm|kn|pre| | |dp nm]; destruct lk; try destruct ts;
      cbn [RelSpecF.unlink_arm_rel ul_arm_errs unlink_nonnorm_errno] in H |- *;
      first
        [ contradiction
        | (destruct H as [E _]; left; symmetry; apply Hone; [exact E| unfold ENOENT, ENOTDIR, ELOOP, EISDIR; lia])
        | (destruct H as [(er & Hin & E & _) | (E & _)];
           [ rewrite (Hone er E (ul_lists_range er ltac:(tauto)));
             first [exact Hin | apply in_app_iff; left; exact Hin]
           | first
               [ apply in_app_iff; right; left; symmetry; apply Hone; [exact E| unfold ENOENT, ENOTDIR, EISDIR; lia]
               | exfalso; exact (eff0_not_efferr 0 e ltac:(lia) He (eq_sym E)) ] ]) ].
Qed.

(* ------------------------------------------------------------------------- *)
(* The reference's open                                                      *)
(* ------------------------------------------------------------------------- *)

(** The reference's principal answer ([MgRef.r_open_prin]): read at [g], run from [st]. *)
Definition r_open_norm (g st : MSt) (p : path) (fl : Z) (n : node) : option (Z * MSt) :=
  match ms_prin g n with
  | PrOk => Some (bv_unsigned (alloc_fd (ms_fds g)),
                  ms_set_g (open_ghost p fl (bv_unsigned (alloc_fd (ms_fds g))) (ms_g st)) st)
  | PrErr e => Some (- e, st)
  | PrNone => None
  end.

Lemma r_open_eval : forall path fl md rs,
  mrpure (r_sys_open path fl md) rs =
  if open_guardW (ms_g rs) (bytes_of path) (Z.lor fl O_LARGEFILE) then None
  else if ms_refusable rs (open_node (bytes_of path) (Z.lor fl O_LARGEFILE))
  then match ms_w rs with
       | [] => r_open_norm rs rs (bytes_of path) (Z.lor fl O_LARGEFILE) (open_node (bytes_of path) (Z.lor fl O_LARGEFILE))
       | Some k :: w0 => Some (- ms_errno rs (open_node (bytes_of path) (Z.lor fl O_LARGEFILE)) k, ms_set_w w0 rs)
       | None :: w0 => r_open_norm rs (ms_set_w w0 rs) (bytes_of path) (Z.lor fl O_LARGEFILE)
                         (open_node (bytes_of path) (Z.lor fl O_LARGEFILE))
       end
  else r_open_norm rs rs (bytes_of path) (Z.lor fl O_LARGEFILE) (open_node (bytes_of path) (Z.lor fl O_LARGEFILE)).
Proof.
  intros path fl md rs.
  unfold mrpure, r_sys_open, r_open_prin, r_open_norm, r_ghost, r_letter, mbind, mget, mupd, mret, munr.
  cbv beta iota zeta delta [ebind ITree.bind fst snd].
  destruct (open_guardW (ms_g rs) (bytes_of path) (Z.lor fl O_LARGEFILE)); [reflexivity|].
  destruct (ms_refusable rs (open_node (bytes_of path) (Z.lor fl O_LARGEFILE))).
  - destruct (ms_w rs) as [|[k|] w0]; cbv beta iota zeta delta [ebind ITree.bind fst snd];
      [destruct (ms_prin rs (open_node (bytes_of path) (Z.lor fl O_LARGEFILE))); reflexivity
      | reflexivity
      | destruct (ms_prin rs (open_node (bytes_of path) (Z.lor fl O_LARGEFILE))); reflexivity].
  - destruct (ms_prin rs (open_node (bytes_of path) (Z.lor fl O_LARGEFILE))); reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* The open                                                                  *)
(* ------------------------------------------------------------------------- *)

Section Open.
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NAMEOK_OPEN : forall fs p fl, nameok fs -> nameok (open_fs fs p fl).

Local Notation RMiE := (RMiE nameok ne).
Local Notation SR := (SR nameok).

Lemma RMiE_openW : forall path fl md, bytes_of path <> [] -> (length (bytes_of path) < path_max)%nat ->
  RMiE eq (g_sys_openW path fl md) (r_sys_open path fl md).
Proof.
  intros path fl md Hne Hlen s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost nameok s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_sys_openW in Hp. apply wpathP_mget_bind_inv in Hp. cbv beta zeta in Hp.
  rewrite r_open_eval.
  set (p := bytes_of path) in *. set (fl' := Z.lor fl O_LARGEFILE) in *. clearbody p fl'.
  replace (open_guardW (ms_g rs) p fl') with (open_guardW s p fl') by (unfold open_guardW, open_held; rewrite Q2; reflexivity).
  destruct (open_guardW s p fl') eqn:Eg; [exfalso; eapply wpathP_munr_inv; exact Hp|].
  assert (Hab : Fs.path_absolute p = true).
  { unfold open_guardW, open_held in Eg. apply orb_false_iff in Eg as [Eg _]. apply negb_false_iff in Eg. exact Eg. }
  pose proof (open_node_abs p fl' Hab) as Hna.
  apply wpathP_msys_bind_inv in Hp as (rsp & v & mo1 & evs & tr' & HP & Hst & Hd & -> & Hk).
  rewrite <- (ms_refusable_eq rs mo (open_node p fl') (eq_sym R1) (eq_sym R2) Hna).
  destruct HP as (Hsafe & _ & Hmi & _).
  pose proof (open_node_ans s mo p fl' rsp mo1 evs (eq_sym G1) (eq_sym G2) Hab (oflags_of_nsafe p fl' mo Hsafe) Hst)
    as Hans.
  rewrite G1 in Hd.
  (* the plain open's continuation, for a failure and for a success *)
  assert (Kneg : v < 0 -> forall w1, wpathP (Pn ne) ((fun v0 => if 0 <=? v0 then mbind (mupd (open_ghost p fl' v0))
                                                       (fun _ => mret v0) else mret v0) v s) mo1 w1 tr' (Ok (a, s')) mo' w' ->
                 a = v /\ s' = s /\ mo' = mo1 /\ tr' = [] /\ w' = w1).
  { intros Hv w1 H. cbv beta in H. replace (0 <=? v) with false in H by (symmetry; apply Z.leb_gt; exact Hv).
    exact (wpathP_mret_inv _ _ _ _ _ _ _ _ _ _ H). }
  assert (Kpos : 0 <= v -> forall w1, wpathP (Pn ne) ((fun v0 => if 0 <=? v0 then mbind (mupd (open_ghost p fl' v0))
                                                       (fun _ => mret v0) else mret v0) v s) mo1 w1 tr' (Ok (a, s')) mo' w' ->
                 a = v /\ s' = open_ghost p fl' v s /\ mo' = mo1 /\ tr' = [] /\ w' = w1).
  { intros Hv w1 H. cbv beta in H. replace (0 <=? v) with true in H by (symmetry; apply Z.leb_le; exact Hv).
    apply wpathP_mupd_bind_inv in H. cbv beta in H. exact (wpathP_mret_inv _ _ _ _ _ _ _ _ _ _ H). }
  assert (Hv0 : 0 <= bv_unsigned (alloc_fd (m_fds mo))) by exact (proj1 (bv_unsigned_in_range 64 _)).
  (* the refusal: the letter's errno on both sides *)
  assert (Krefused : forall k w0, fs_refusable (open_node p fl') mo = true ->
            rmatch (open_node p fl') mo rsp (Some k) ->
            wpathP (Pn ne) ((fun v0 => if 0 <=? v0 then mbind (mupd (open_ghost p fl' v0)) (fun _ => mret v0)
                                       else mret v0) v s) mo1 w0 tr' (Ok (a, s')) mo' w' ->
            exists b rs', Some (- ms_errno rs (open_node p fl') k, ms_set_w w0 rs) = Some (b, rs') /\ a = b
              /\ TrR rs rs' (evs ++ tr') /\ SR s' mo' w' rs' /\ ps_so (gs_p s') = ps_so (gs_p s)).
  { intros k w0 Er [Hr Ersp] H.
    destruct (refused_refusal _ _ _ _ _ Hst Hr) as (e & He & _ & -> & ->).
    pose proof (fs_errs_at_range _ _ _ (errno_at_in _ _ k Er)) as Hrg.
    rewrite (ms_errno_eq rs mo _ k (eq_sym R1) (eq_sym R2) Hna) in Ersp, Hrg.
    rewrite Ersp, (dec_open_g_err _ _ _ Hrg) in Hd. injection Hd as <-.
    destruct (Kneg ltac:(lia) w0 H) as (-> & -> & -> & -> & ->).
    eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [apply TrR_log; reflexivity|].
    unfold SR, ms_set_w, ms_fds, ms_fs in *. cbn [ms_g ms_w]. repeat split; first [assumption | reflexivity]. }
  (* an unrefused answer: the principal one *)
  assert (Kun : forall w1, refused (open_node p fl') mo rsp = false ->
            wpathP (Pn ne) ((fun v0 => if 0 <=? v0 then mbind (mupd (open_ghost p fl' v0)) (fun _ => mret v0)
                                       else mret v0) v s) mo1 w1 tr' (Ok (a, s')) mo' w' ->
            forall st, gs_fds (ms_g st) = gs_fds s -> gs_fs (ms_g st) = gs_fs s -> ms_w st = w1 -> ms_log st = ms_log rs ->
            exists b rs', r_open_norm rs st p fl' (open_node p fl') = Some (b, rs') /\ a = b /\ TrR rs rs' (evs ++ tr')
              /\ SR s' mo' w' rs' /\ ps_so (gs_p s') = ps_so (gs_p s)).
  { intros w1 Hu H st S1 S2 S3 S4. unfold r_open_norm.
    rewrite <- (ms_prin_eq rs mo _ (eq_sym R1) (eq_sym R2) Hna).
    destruct (unrefused_cases _ _ _ _ _ (open_node_file p fl') Hst Hu) as [(Hpr & _) | (e & Hpr & Ersp & -> & ->)];
      rewrite Hpr.
    - (* the principal answer is the lowest free fd *)
      destruct Hans as [(e & He & Ersp & _) | (Hok & Hlk & Ersp & E1 & E2 & _)].
      + exfalso. subst rsp.
        pose proof (open_node_errno_in p fl' mo e mo1 evs He Hst) as Hin.
        assert (Hin' : In e (fs_errs_at (open_node p fl') mo)) by (unfold fs_errs_at, fs_errs_c; rewrite Hpr; exact Hin).
        rewrite (refused_of_in _ _ _ Hin') in Hu. discriminate Hu.
      + rewrite (open_node_evs _ _ _ _ _ _ Hst).
        rewrite Ersp in Hd. destruct (dec_open_g_succ mo _ v Hmi Hlk Hd) as [_ ->].
        destruct (Kpos Hv0 w1 H) as (-> & -> & -> & -> & ->).
        rewrite R1.
        eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [apply TrR_log; [exact S4 | reflexivity]|].
        unfold SR, open_ghost, ms_set_g, ms_fds, ms_fs. cbn [gs_fds gs_fs gs_p set_ghost ms_g ms_w].
        rewrite Z_to_bv_bv_unsigned, E1, E2, S1, S2, G1, G2.
        repeat split; first [reflexivity | assumption | exact (NAMEOK_OPEN _ p fl' Hn)].
    - (* the principal errno *)
      pose proof (node_errs_range _ _ _ _ _ (proj1 (proj2 (prin_err_facts _ _ _ _ _ Hpr)))) as Hrg.
      rewrite Ersp, (dec_open_g_err _ _ _ Hrg) in Hd. injection Hd as <-.
      destruct (Kneg ltac:(lia) w1 H) as (-> & -> & -> & -> & ->).
      eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [apply TrR_log; [exact S4 | reflexivity]|].
      unfold SR, ms_fds, ms_fs. rewrite S1, S2. repeat split; first [assumption | reflexivity]. }
  destruct (fs_refusable (open_node p fl') mo) eqn:Er.
  - destruct Hk as [Hb Hk]. rewrite R3.
    destruct w as [|[k|] w0]; cbn [hd tl] in Hb, Hk.
    + exact (Kun [] Hb Hk rs Q1 Q2 R3 eq_refl).
    + exact (Krefused k w0 eq_refl Hb Hk).
    + exact (Kun w0 Hb Hk (ms_set_w w0 rs) Q1 Q2 eq_refl eq_refl).
  - assert (Hu : refused (open_node p fl') mo rsp = false) by (unfold refused; rewrite Er; reflexivity).
    exact (Kun w Hu Hk rs Q1 Q2 R3 eq_refl).
Qed.

(** The reference's refusals' errnos are at most 4095. *)
Lemma ms_errno_bound : forall s n k, 0 <= ms_errno s n k <= 4095.
Proof.
  intros s n k. unfold ms_errno.
  destruct (nth_in_or_default (Nat.modulo k (length (fs_errs_c (ms_fds s) (ms_fs s) Fs.root n)))
              (fs_errs_c (ms_fds s) (ms_fs s) Fs.root n) 0) as [Hin|Hd].
  - pose proof (node_errs_range _ _ _ _ _ (fs_errs_sub _ _ _ _ _ Hin)). lia.
  - rewrite Hd. lia.
Qed.

(** The reference's open answers a negated errno of at most 4095, or a descriptor. *)
Lemma r_sys_open_range : forall path fl md rs b rs', mrpure (r_sys_open path fl md) rs = Some (b, rs') -> -4095 <= b.
Proof.
  intros path fl md rs b rs' H. rewrite r_open_eval in H.
  assert (Hn : forall g st p fl' n, r_open_norm g st p fl' n = Some (b, rs') -> -4095 <= b).
  { intros g st p fl' n E. unfold r_open_norm, ms_prin in E.
    destruct (prin_c (ms_fds g) (ms_fs g) Fs.root n) as [|e|] eqn:Ep.
    - injection E as <- _. pose proof (bv_unsigned_in_range 64 (alloc_fd (ms_fds g))). lia.
    - injection E as <- _. destruct (prin_err_facts _ _ _ _ _ Ep) as (_ & Hin & _).
      pose proof (node_errs_range _ _ _ _ _ Hin). lia.
    - discriminate E. }
  destruct (open_guardW _ _ _); [discriminate H|]. destruct (ms_refusable _ _); [|exact (Hn _ _ _ _ _ H)].
  destruct (ms_w rs) as [|[k|] w0]; [exact (Hn _ _ _ _ _ H)| |exact (Hn _ _ _ _ _ H)].
  injection H as <- _. pose proof (ms_errno_bound rs (open_node (bytes_of path) (Z.lor fl O_LARGEFILE)) k). lia.
Qed.

(** The sealed name of a name [open_pathb] admits is nonempty and shorter than PATH_MAX. *)
Lemma sealZ_ok : forall path, open_pathb path = true ->
  bytes_of (sealZ path) <> [] /\ (length (bytes_of (sealZ path)) < path_max)%nat.
Proof.
  intros path H. unfold bytes_of. rewrite length_map. unfold sealZ.
  assert (Hl : (1 <= length path)%nat /\ (length path < 4096)%nat).
  { unfold open_pathb in H. destruct path as [|c [|c' r]]; [discriminate H| cbn; lia|].
    apply Nat.ltb_lt in H. cbn [length] in *. lia. }
  unfold bytes_of. destruct (MuslSealMg.sealb (map (Z_to_bv 8) path)) eqn:Es.
  - unfold MuslSealMg.sealb in Es. discriminate Es.
  - split; [intros E; apply map_eq_nil in E; subst path; cbn in Hl; lia| unfold path_max; lia].
Qed.

(** RelHyps' open field at minigzip's records (the gz layer opens the sealed name). *)
Lemma RMiE_open : forall path fl md, open_pathb path = true ->
  RMiE Ropen (g_sys_openW (sealZ path) fl md) (r_sys_open (sealZ path) fl md).
Proof.
  intros path fl md Hp s mo w rs tr a s' mo' w' HS Hpath.
  destruct (sealZ_ok path Hp) as [Hne Hlen].
  destruct (RMiE_openW (sealZ path) fl md Hne Hlen s mo w rs tr a s' mo' w' HS Hpath) as (b & rs' & Er & <- & T & S).
  pose proof (r_sys_open_range _ _ _ _ _ _ Er) as Hb.
  exists a, rs'. split; [exact Er|]. split; [|split; [exact T| exact S]].
  split; [intros _; reflexivity|]. split; [tauto|]. split; exact Hb.
Qed.

End Open.

(* ------------------------------------------------------------------------- *)
(* unlink                                                                    *)
(* ------------------------------------------------------------------------- *)

(** The reference's principal answer of unlinkat(path, 0) ([MgRef.r_unlink_prin]): read at [g], run from [st]. *)
Definition r_unl_norm (g st : MSt) (p : path) (n : node) : option (Z * MSt) :=
  match ms_prin g n with
  | PrOk => Some (0, ms_set_g (set_ghost (gs_fds (ms_g st)) (unlink_fs (gs_fs (ms_g st)) p false) (ms_g st)) st)
  | PrErr e => Some (- e, st)
  | PrNone => None
  end.

Lemma r_unlink_eval : forall path rs,
  mrpure (r_unlinkat path 0) rs =
  if unlink_guardW (ms_g rs) (bytes_of path) false then None
  else if ms_refusable rs (NUnlinkat (bytes_of path) false)
  then match ms_w rs with
       | [] => r_unl_norm rs rs (bytes_of path) (NUnlinkat (bytes_of path) false)
       | Some k :: w0 => Some (- ms_errno rs (NUnlinkat (bytes_of path) false) k, ms_set_w w0 rs)
       | None :: w0 => r_unl_norm rs (ms_set_w w0 rs) (bytes_of path) (NUnlinkat (bytes_of path) false)
       end
  else r_unl_norm rs rs (bytes_of path) (NUnlinkat (bytes_of path) false).
Proof.
  intros path rs.
  unfold mrpure, r_unlinkat, r_unlink_prin, r_unl_norm, r_ghost, r_letter, mbind, mget, mupd, mret, munr.
  change (0 =? AT_REMOVEDIR) with false.
  cbv beta iota zeta delta [ebind ITree.bind fst snd].
  destruct (unlink_guardW (ms_g rs) (bytes_of path) false); [reflexivity|].
  destruct (ms_refusable rs (NUnlinkat (bytes_of path) false)).
  - destruct (ms_w rs) as [|[k|] w0]; cbv beta iota zeta delta [ebind ITree.bind fst snd];
      [destruct (ms_prin rs (NUnlinkat (bytes_of path) false)); reflexivity
      | reflexivity
      | destruct (ms_prin rs (NUnlinkat (bytes_of path) false)); reflexivity].
  - destruct (ms_prin rs (NUnlinkat (bytes_of path) false)); reflexivity.
Qed.

Section Unlink.
Variable nameok : Fs.Fs -> Prop.
Variable ne : node -> Model -> Prop.
Hypothesis NAMEOK_REM : forall fs p, nameok fs -> nameok (unlink_fs fs p false).

Local Notation RMiE := (RMiE nameok ne).
Local Notation SR := (SR nameok).

Lemma RMiE_unlinkW : forall path, RMiE eq (g_unlinkatW path 0) (r_unlinkat path 0).
Proof.
  intros path s mo w rs tr a s' mo' w' HS Hp.
  pose proof (SR_ghost nameok s mo w rs HS) as [Q1 Q2].
  destruct HS as ((G1 & G2 & Hn) & R1 & R2 & R3).
  unfold g_unlinkatW in Hp. apply wpathP_mget_bind_inv in Hp. cbv beta zeta in Hp.
  change (0 =? AT_REMOVEDIR) with false in Hp.
  rewrite r_unlink_eval.
  set (p := bytes_of path) in *. clearbody p.
  replace (unlink_guardW (ms_g rs) p false) with (unlink_guardW s p false)
    by (unfold unlink_guardW, unlink_guard; rewrite Q1, Q2; reflexivity).
  destruct (unlink_guardW s p false) eqn:Eg; [exfalso; eapply wpathP_munr_inv; exact Hp|].
  assert (Hab : Fs.path_absolute p = true).
  { unfold unlink_guardW, unlink_guard in Eg. apply orb_false_iff in Eg as [Eg _].
    apply orb_false_iff in Eg as [_ Eg]. apply negb_false_iff in Eg. exact Eg. }
  assert (Hna : node_abs (NUnlinkat p false) = true) by exact Hab.
  apply wpathP_msys_bind_inv in Hp as (rsp & v & mo1 & evs & tr' & _ & Hst & Hd & -> & Hk).
  rewrite <- (ms_refusable_eq rs mo (NUnlinkat p false) (eq_sym R1) (eq_sym R2) Hna).
  pose proof (unlink_node_ans s mo p false rsp mo1 evs (eq_sym G1) (eq_sym G2) Hab Eg Hst) as Hans.
  assert (Kneg : v <> 0 -> forall w1, wpathP (Pn ne) ((fun v0 => if v0 =? 0 then mbind (mupd (fun s0 =>
            set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) p false) s0)) (fun _ => mret v0) else mret v0) v s)
            mo1 w1 tr' (Ok (a, s')) mo' w' -> a = v /\ s' = s /\ mo' = mo1 /\ tr' = [] /\ w' = w1).
  { intros Hv w1 H. cbv beta in H. replace (v =? 0) with false in H by (symmetry; apply Z.eqb_neq; exact Hv).
    exact (wpathP_mret_inv _ _ _ _ _ _ _ _ _ _ H). }
  assert (Kzero : forall w1, wpathP (Pn ne) ((fun v0 => if v0 =? 0 then mbind (mupd (fun s0 =>
            set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) p false) s0)) (fun _ => mret v0) else mret v0) 0 s)
            mo1 w1 tr' (Ok (a, s')) mo' w' ->
            a = 0 /\ s' = set_ghost (gs_fds s) (unlink_fs (gs_fs s) p false) s /\ mo' = mo1 /\ tr' = [] /\ w' = w1).
  { intros w1 H. cbv beta in H. apply wpathP_mupd_bind_inv in H. cbv beta in H.
    exact (wpathP_mret_inv _ _ _ _ _ _ _ _ _ _ H). }
  (* an unrefused answer: the principal one *)
  assert (Kun : forall w1, refused (NUnlinkat p false) mo rsp = false ->
            wpathP (Pn ne) ((fun v0 => if v0 =? 0 then mbind (mupd (fun s0 =>
              set_ghost (gs_fds s0) (unlink_fs (gs_fs s0) p false) s0)) (fun _ => mret v0) else mret v0) v s)
              mo1 w1 tr' (Ok (a, s')) mo' w' ->
            forall st, gs_fds (ms_g st) = gs_fds s -> gs_fs (ms_g st) = gs_fs s -> ms_w st = w1 ->
            ms_log st = ms_log rs ->
            exists b rs', r_unl_norm rs st p (NUnlinkat p false) = Some (b, rs') /\ a = b /\ TrR rs rs' (evs ++ tr')
              /\ SR s' mo' w' rs' /\ ps_so (gs_p s') = ps_so (gs_p s)).
  { intros w1 Hu H st S1 S2 S3 S4. unfold r_unl_norm.
    rewrite <- (ms_prin_eq rs mo _ (eq_sym R1) (eq_sym R2) Hna).
    destruct (unrefused_cases (NUnlinkat p false) mo rsp mo1 evs eq_refl Hst Hu)
      as [(Hpr & _) | (e & Hpr & Ersp & -> & ->)]; rewrite Hpr.
    - (* the principal answer removes the name *)
      destruct Hans as [(e & He & Ersp & _) | (Ersp & E1 & E2 & _)].
      + exfalso. subst rsp.
        pose proof (unlink_errno_in p mo e mo1 evs He Hst) as Hin.
        assert (Hin' : In e (fs_errs_at (NUnlinkat p false) mo)) by (unfold fs_errs_at, fs_errs_c; rewrite Hpr; exact Hin).
        rewrite (refused_of_in _ _ _ Hin') in Hu. discriminate Hu.
      + rewrite (unlink_evs _ _ _ _ _ Hst).
        assert (Hz : dec_rz zero_ok rsp = Some 0) by (rewrite Ersp; apply dec_rz_val; [lia| reflexivity]).
        rewrite Hz in Hd. injection Hd as <-.
        destruct (Kzero w1 H) as (-> & -> & -> & -> & ->).
        eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [apply TrR_log; [exact S4 | reflexivity]|].
        unfold SR, ms_set_g, ms_fds, ms_fs. cbn [gs_fds gs_fs gs_p set_ghost ms_g ms_w].
        rewrite E1, E2, S1, S2, G1, G2.
        repeat split; first [reflexivity | assumption | exact (NAMEOK_REM _ p Hn)].
    - (* the principal errno *)
      pose proof (node_errs_range _ _ _ _ _ (proj1 (proj2 (prin_err_facts _ _ _ _ _ Hpr)))) as Hrg.
      rewrite Ersp, (dec_rz_err _ _ Hrg) in Hd. injection Hd as <-.
      destruct (Kneg ltac:(lia) w1 H) as (-> & -> & -> & -> & ->).
      eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [apply TrR_log; [exact S4 | reflexivity]|].
      unfold SR, ms_fds, ms_fs. rewrite S1, S2. repeat split; first [assumption | reflexivity]. }
  destruct (fs_refusable (NUnlinkat p false) mo) eqn:Er.
  - destruct Hk as [Hb Hk]. rewrite R3.
    destruct w as [|[k|] w0]; cbn [hd tl] in Hb, Hk.
    + exact (Kun [] Hb Hk rs Q1 Q2 R3 eq_refl).
    + destruct Hb as [Hr Ersp]. destruct (refused_refusal _ _ _ _ _ Hst Hr) as (e & He & _ & -> & ->).
      pose proof (fs_errs_at_range _ _ _ (errno_at_in _ _ k Er)) as Hrg.
      rewrite (ms_errno_eq rs mo _ k (eq_sym R1) (eq_sym R2) Hna) in Ersp, Hrg.
      rewrite Ersp, (dec_rz_err _ _ Hrg) in Hd. injection Hd as <-.
      destruct (Kneg ltac:(lia) w0 Hk) as (-> & -> & -> & -> & ->).
      eexists _, _. split; [reflexivity|]. split; [reflexivity|]. split; [apply TrR_log; reflexivity|].
      unfold SR, ms_set_w, ms_fds, ms_fs in *. cbn [ms_g ms_w]. repeat split; first [assumption | reflexivity].
    + exact (Kun w0 Hb Hk (ms_set_w w0 rs) Q1 Q2 eq_refl eq_refl).
  - assert (Hu : refused (NUnlinkat p false) mo rsp = false) by (unfold refused; rewrite Er; reflexivity).
    exact (Kun w Hu Hk rs Q1 Q2 R3 eq_refl).
Qed.

End Unlink.
