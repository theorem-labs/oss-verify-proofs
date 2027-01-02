(** * MgEq.MgPDDriver — S8: minigzip's plain driver in the errno-word logic (       , 2026-11-03; TL 21:05Z item 2,
             's E0 plan S8)

    gzio's GzEq/PDDriver (learnings-courier, 2026-10-21; md5 4c4c76f1) for minigzip's sealed driver
    (       's MgH/MgMainModel: [read_all_mg] opens [seal argv[1]];             's MgP/MgMain: [prog_rs]), over
    MgEq/MgPDW's word logic ([rword]),        's MgEq/MgPDNodes / MgPDMalloc and        's MgEq/MgPDStdio.
    What changes against PDDriver:
    - THE WORD: the driver's open of [seal argv[1]] is a refusable node like any other, so on that path it reads the
      word's FIRST LETTER ([stepW_open_l]: an error at a refusable open was refused, [Some _]; a success was refusable
      and unrefused, [None]).  The reference side is S3's [MgCanon.driver_open]; a run from word [w0] is described by
      the trace function at [w0] itself (gzio split off an [ok] bit).
    - THE CALLS: the harness is a section variable [run] with the word spec [H_RUN] over a section variable [fcalls]:
      payload, number of calls, file system, word -> results, the writes that reach their fd during the calls
      ([early]: each call's stderr chunks and the FIRST adapter line, which musl writes at once), the stdout bytes
      still buffered at the exit ([late]), and the file system.  [ctraceD] is S3's trace function over [fcalls];
      [ctraceD_mg] shows that S3's [MgCanon.ctrace_of] (0e919891, the first call split off:                      )
      IS [ctraceD] at [fcalls_of_mg] (the first call's writes and line early, then the later calls' writes; the later
      lines late).
    - [main_model_W] / [prog_twfW]: main_model_mg's / the program's whole word spec at [ctraceD].
    - THE NODE FACT (S9, TL 21:39Z item 1): [H_RUN], [main_model_W], [prog_with_W] and [prog_twfW] are over a section
      variable [ne] with [NE_NOMEM : ne -> no_enomemG] (       's MgSound takes the same;         rules whether
      [open_room] joins it).  The driver's own pieces stay at [no_enomemG] and are lifted by [mspecW_anti] (a stronger
      node fact constrains fewer steps).  At [ne := no_enomemG] this is f1c90ea9's statement.
    - THE OPEN AND THE READS on the model of Lib/Nodes: argv[1] resolves from the working folder ([ctraceD] and
      [read_all_mg_W] take it); an unrefused open takes MgRefuse's principal answer ([stepW_open_l]); a descriptor
      holds a file's inode, a folder's key, /dev/null or /dev/urandom, whose reads are [stepG_read_file],
      [stepG_read_dir], [stepG_read_null] and [stepG_read_rand] (a read of /dev/urandom delivers at least one byte,
      so the input reaches the bound: [read_loop_body_rand_W]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import Uapi.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes Decode Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO GzioHarness MuslSealMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgMainModel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW MgPDNodes MgPDMalloc MgPDStdio MgRef MgCanon.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Ltac splits := repeat (lazymatch goal with |- _ /\ _ => split | |- _ => fail end).

(** A stronger node fact constrains fewer steps: the word logic is antitone in it. *)
Lemma twfW_anti : forall (ne ne' : node -> Model -> Prop), (forall n mo, ne' n mo -> ne n mo) ->
  forall (X : list event -> Prop) {R} (t : itree node (exc R)) mo w tr P,
  twfW ne X t mo w tr P -> twfW ne' X t mo w tr P.
Proof.
  intros ne ne' Hne X R t. induction t as [r|n k IH|k IH]; intros mo w tr P H; cbn [twfW] in *.
  - exact H.
  - destruct H as (Hx & Hk). split; [exact Hx|].
    intros rsp mo' evs ((H1 & H2 & H3 & H4) & Hst & Hb). apply IH. apply Hk.
    split; [split; [exact H1| split; [exact (Hne _ _ H2)| split; [exact H3| exact H4]]]| split; [exact Hst| exact Hb]].
  - intros bs. apply IH. apply H.
Qed.

Lemma mspecW_anti : forall (ne ne' : node -> Model -> Prop), (forall n mo, ne' n mo -> ne n mo) ->
  forall (X : list event -> Prop) {St A : Type} (P : assnW (St:=St)) (m : M St A) (Q : A -> assnW (St:=St)),
  mspecW ne X P m Q -> mspecW ne' X P m Q.
Proof.
  intros ne ne' Hne X St A P m Q H s mo w tr HP. exact (twfW_anti ne ne' Hne X (m s) mo w tr _ (H s mo w tr HP)).
Qed.

(* ------------------------------------------------------------------------- *)
(* The diagnostics (PDDriver's)                                              *)
(* ------------------------------------------------------------------------- *)

Definition diag_bytes (d : diag_msg) : list Z :=
  match d with
  | DUsage a => msg_usage a
  | DCannotOpen p => msg_cannot_open p
  | DReadError p => msg_read_error p
  | DOom => concat pieces_oom
  | DTooBig => msg_too_big
  | DShortHdr => msg_short_hdr
  | DCfgOverrun => msg_cfg_overrun
  end.

Definition diag_short (d : diag_msg) : Prop :=
  match d with DUsage a | DCannotOpen a | DReadError a => zlength a < 2^32 | _ => True end.

Lemma concat_pieces_usage : forall a, concat (pieces_usage a) = msg_usage a.
Proof. intros a. unfold pieces_usage, msg_usage. cbn [concat]. rewrite !app_nil_l, app_nil_r. reflexivity. Qed.
Lemma concat_pieces_cannot_open : forall a, concat (pieces_cannot_open a) = msg_cannot_open a.
Proof. intros a. unfold pieces_cannot_open, msg_cannot_open. cbn [concat]. rewrite !app_nil_l. reflexivity. Qed.
Lemma concat_pieces_read_error : forall a, concat (pieces_read_error a) = msg_read_error a.
Proof. intros a. unfold pieces_read_error, msg_read_error. cbn [concat]. rewrite !app_nil_l. reflexivity. Qed.

Section Diag.
Context {St : Type}.
Variable X : list event -> Prop.

Lemma s_diag_W : forall d tr0 (Kt : St -> Model -> rword -> Prop), diag_short d ->
  mspecW no_enomemG X (fun s mo w tr => Kt s mo w /\ tr = tr0) (@s_diag St d)
               (fun _ s mo w tr => Kt s mo w /\ tr = tr0 ++ evw 2 (diag_bytes d)).
Proof.
  intros d tr0 Kt Hd. destruct d as [a|a|a| | | |]; cbn [s_diag diag_bytes diag_short] in *.
  - eapply mspecW_post; [apply stderr_fprintf_W; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo w tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_usage. reflexivity.
  - eapply mspecW_post; [apply stderr_fprintf_W; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo w tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_cannot_open. reflexivity.
  - eapply mspecW_post; [apply stderr_fprintf_W; repeat constructor; unfold zlength in *; cbn; lia|].
    intros _ s mo w tr [HK ->]. split; [exact HK|]. rewrite concat_pieces_read_error. reflexivity.
  - apply stderr_fwrite_W. vm_compute. reflexivity.
  - eapply mspecW_post; [apply stderr_fprintf_W; repeat constructor; vm_compute; reflexivity|].
    intros _ s mo w tr [HK ->]. split; [exact HK|]. reflexivity.
  - apply stderr_fwrite_W. vm_compute. reflexivity.
  - apply stderr_fwrite_W. vm_compute. reflexivity.
Qed.

End Diag.

(* ------------------------------------------------------------------------- *)
(* The fd table and the open                                                 *)
(* ------------------------------------------------------------------------- *)

Lemma alloc_fd_std : alloc_fd fds_std = Z_to_bv 64 3.
Proof. vm_compute. reflexivity. Qed.

Lemma fd_freeb_std : forall mo, m_fds mo = fds_std -> fd_freeb mo = true.
Proof. intros mo H. unfold fd_freeb. rewrite H, alloc_fd_std. vm_compute. reflexivity. Qed.

Lemma filter_idem : forall {A} (f : A -> bool) (l : list A), List.filter f (List.filter f l) = List.filter f l.
Proof.
  intros A f l. induction l as [|a l IH]; [reflexivity|]. cbn [List.filter].
  destruct (f a) eqn:E; [cbn [List.filter]; rewrite E, IH; reflexivity| exact IH].
Qed.

Lemma fd_insert_insert : forall l k e e', fd_insert (fd_insert l k e) k e' = fd_insert l k e'.
Proof.
  intros l k e e'. unfold fd_insert. cbn [List.filter fst]. rewrite bv_eqb_refl. cbn [negb]. f_equal. apply filter_idem.
Qed.

Lemma fd_remove_insert_std : forall e, fd_remove (fd_insert fds_std (Z_to_bv 64 3) e) (Z_to_bv 64 3) = fds_std.
Proof. intros e. vm_compute. reflexivity. Qed.

(** What a descriptor on the open's resolved entry reads (S3's [res_class]), by [Decode.open_ent_dev]'s entry. *)
Lemma open_ent_class : forall fs r ent, open_ent_dev r ent ->
  (exists k, ent = FdDir k /\ res_class fs r = OMDir)
  \/ (exists ino, ent = FdFile ino (Z_to_bv 64 0) /\ res_class fs r = OMFile (fs_ino_data fs ino))
  \/ (ent = FdDevNull true false /\ res_class fs r = OMFile [])
  \/ (ent = FdUrandom true false /\ res_class fs r = OMBig).
Proof.
  intros fs r ent H. destruct r as [k e| | | | | |]; [destruct e as [i| |d|b]; [| |destruct d|]|..];
    cbn [open_ent_dev res_class] in H |- *; try contradiction; subst ent;
    first [ right; left; eexists; split; reflexivity
          | left; eexists; split; reflexivity
          | right; right; left; split; reflexivity
          | right; right; right; split; reflexivity ].
Qed.

Lemma Z_to_bv_3 : forall v, 3 <= v <= 4096 -> Z_to_bv 64 v = Z_to_bv 64 3 -> v = 3.
Proof.
  intros v Hv E. apply (f_equal bv_unsigned) in E. rewrite !unsigned_lit in E by lia. exact E.
Qed.

(** The read open's step with letters: a refused step ([Some _] at a refusable open) is an errno that leaves the
    model; any other step takes the open's principal answer (MgRefuse's [prin_c]): an errno that leaves the model
    where the principal answer is no descriptor, else the lowest free descriptor bound to the resolved entry
    ([Decode.open_ent_dev]; the open of a device also unpins the descriptor). *)
Lemma stepW_open_l : forall p mo w rsp mo' evs a,
  stepG (NOpen p) mo w rsp mo' evs -> dec_open rsp = Some a ->
  evs = [] /\
  ((fs_refusable (NOpen p) mo = true /\ (exists k, hd None w = Some k) /\ mo' = mo /\ exists e, a = SErr e)
   \/ ((fs_refusable (NOpen p) mo = false \/ hd None w = None) /\
       ((prin_c (m_fds mo) (m_fs mo) (m_cwd mo) (NOpen p) <> PrOk /\ mo' = mo /\ exists e, a = SErr e)
        \/ (prin_c (m_fds mo) (m_fs mo) (m_cwd mo) (NOpen p) = PrOk /\
            exists v ent, a = SVal v /\ Z_to_bv 64 v = alloc_fd (m_fds mo) /\ 3 <= v <= 4096 /\
              open_ent_dev (RelSpecF.ores_of 0 mo p) ent /\
              mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 v) ent)
                      (if dev_ent ent then with_fd_unpinned (Z_to_bv 64 v) mo else mo))))).
Proof.
  intros p mo w rsp mo' evs a ((Hs & _ & Hmi & _) & Hst & Hb) Hd.
  assert (Hm : p <> [] -> (length p < path_max)%nat -> RelSpec.res_modeled (RelSpecF.ores_of 0 mo p)).
  { intros Hn Hl. cbn [nsafe] in Hs. destruct Hs as [[E|E]|(_ & _ & _ & Hm & _)]; [contradiction| lia| exact Hm]. }
  destruct (nstep_dec_open_dev p mo rsp mo' evs Hmi Hm Hst) as (Hev & a' & Hd' & Ha). subst evs.
  rewrite Hd in Hd'. injection Hd' as <-. split; [reflexivity|].
  pose proof (dec_plain_Some _ _ _ Hd) as Hrsp.
  assert (Hprin : refused (NOpen p) mo rsp = false ->
    (prin_c (m_fds mo) (m_fs mo) (m_cwd mo) (NOpen p) <> PrOk /\ mo' = mo /\ exists e, a = SErr e)
    \/ (prin_c (m_fds mo) (m_fs mo) (m_cwd mo) (NOpen p) = PrOk /\
        exists v ent, a = SVal v /\ Z_to_bv 64 v = alloc_fd (m_fds mo) /\ 3 <= v <= 4096 /\
          open_ent_dev (RelSpecF.ores_of 0 mo p) ent /\
          mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 v) ent)
                  (if dev_ent ent then with_fd_unpinned (Z_to_bv 64 v) mo else mo))).
  { intros Hf. destruct a as [e|v].
    - destruct Ha as (Emo & _). destruct Hrsp as (Ee & He). left.
      split; [|split; [exact Emo| exists e; reflexivity]].
      intros Hok. subst rsp.
      pose proof (open_errno_in p mo e mo' [] He Hst) as Hin.
      assert (Hin' : In e (fs_errs_at (NOpen p) mo)).
      { unfold fs_errs_at, fs_errs_c. rewrite Hok. exact Hin. }
      rewrite (refused_of_in _ _ _ Hin') in Hf. discriminate Hf.
    - destruct Ha as (Hv1 & Hv2 & Hv3 & ent & Hent & Emo). right.
      split; [|exists v, ent; split; [reflexivity|]; split; [exact Hv1|]; split; [exact Hv2|]; split; [exact Hent| exact Emo]].
      destruct (unrefused_cases (NOpen p) mo rsp mo' [] eq_refl Hst Hf) as [(Hok & _)|(e & Hpe & Ee & _)]; [exact Hok|].
      exfalso. destruct Hrsp as (Erv & _ & Hv).
      pose proof (node_errs_range _ _ _ _ _ (proj1 (proj2 (prin_err_facts _ _ _ _ _ Hpe)))) as He.
      apply (eff0_not_efferr v e Hv He). rewrite <- Erv. exact Ee. }
  unfold wbit in Hb. destruct (fs_refusable (NOpen p) mo) eqn:Er; rewrite ?Er in Hb; cbv iota in Hb.
  - unfold rmatch in Hb. destruct (hd None w) as [k|] eqn:Ew; rewrite ?Ew in Hb; cbv iota in Hb.
    + left. destruct Hb as [Hf _].
      destruct (refused_refusal _ _ _ _ _ Hst Hf) as (e & Hin & Ee & Emo & _).
      split; [reflexivity|]. split; [exists k; reflexivity|]. split; [exact Emo|].
      destruct a as [e'|v]; [exists e'; reflexivity| exfalso].
      destruct Hrsp as (Erv & _ & Hv). apply (eff0_not_efferr v e Hv (fs_errs_at_range _ _ _ Hin)).
      rewrite <- Erv. exact Ee.
    + right. split; [right; reflexivity|]. exact (Hprin Hb).
  - right. split; [left; reflexivity|]. apply Hprin. unfold refused. rewrite Er. reflexivity.
Qed.

(** The driver's reads of its input (PDNodes' two read lemmas, which MgPDNodes leaves to the driver): a file's
    descriptor holds its inode ([Lib.Nodes.nstep] reads [fs_ino_data]). *)
Lemma stepG_read_file : forall fd buf cnt mo w rsp mo' evs a ino off,
  0 <= cnt < 2^64 -> bv_unsigned off + cnt <= 2^63 - 1 ->
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdFile ino off) ->
  stepG (NRead fd buf cnt) mo w rsp mo' evs -> dec_read buf cnt rsp = Some a ->
  evs = [] /\ a = RdData (file_read (fs_ino_data (m_fs mo) ino) off (Z_to_bv 64 cnt))
  /\ mo' = with_fds (fd_insert (m_fds mo) (Z_to_bv 64 fd)
             (FdFile ino (off + len_word (file_read (fs_ino_data (m_fs mo) ino) off (Z_to_bv 64 cnt)))%bv)) mo.
Proof.
  intros fd buf cnt mo w rsp mo' evs a ino off Hc Hpos Hlk (_ & Hst & _) Hd.
  assert (Hnd : match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with Some e => fd_nodev e | None => True end).
  { rewrite Hlk. exact I. }
  destruct (nstep_dec_read fd buf cnt mo rsp mo' evs Hc Hnd Hst) as (-> & a' & Hd' & Ha). rewrite Hd in Hd'.
  injection Hd' as <-.
  split; [reflexivity|]. destruct a as [e|bs].
  - destruct Ha as (_ & [(_ & H)|[(_ & k & H)|[(_ & p' & off' & [H|H])|(_ & p' & off' & H & Hb)]]]); try congruence.
    rewrite Hlk in H. injection H as <- <-. unfold rw_pos_einvalb in Hb. apply Z.ltb_lt in Hb. lia.
  - destruct Ha as (p' & off' & data' & Hlk' & Hfs' & -> & ->). rewrite Hlk in Hlk'. injection Hlk' as <- <-.
    subst data'. auto.
Qed.

Lemma stepG_read_dir : forall fd buf cnt mo w rsp mo' evs a k,
  0 <= cnt < 2^64 -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdDir k) ->
  stepG (NRead fd buf cnt) mo w rsp mo' evs -> dec_read buf cnt rsp = Some a ->
  evs = [] /\ mo' = mo /\ exists e, a = RdErr e.
Proof.
  intros fd buf cnt mo w rsp mo' evs a k Hc Hlk (_ & Hst & _) Hd.
  assert (Hnd : match fd_lookup (m_fds mo) (Z_to_bv 64 fd) with Some e => fd_nodev e | None => True end).
  { rewrite Hlk. exact I. }
  destruct (nstep_dec_read fd buf cnt mo rsp mo' evs Hc Hnd Hst) as (-> & a' & Hd' & Ha). rewrite Hd in Hd'.
  injection Hd' as <-.
  split; [reflexivity|]. destruct a as [e|bs].
  - destruct Ha as (-> & _). split; [reflexivity| eauto].
  - destruct Ha as (p' & off' & data' & Hlk' & _). congruence.
Qed.

(** A read of /dev/null delivers no byte ([Lib.Nodes.nstep]'s device arm). *)
Lemma stepG_read_null : forall fd buf cnt mo w rsp mo' evs a,
  fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdDevNull true false) ->
  stepG (NRead fd buf cnt) mo w rsp mo' evs -> dec_read buf cnt rsp = Some a ->
  evs = [] /\ mo' = mo /\ a = RdData [].
Proof.
  intros fd buf cnt mo w rsp mo' evs a Hlk (_ & Hst & _) Hd.
  destruct Hst as [-> H]. rewrite Hlk in H. cbv beta iota in H. destruct H as [-> ->].
  split; [reflexivity|]. split; [reflexivity|].
  assert (E : dec_read buf cnt (eff0 (Z_to_bv 64 0)) = Some (RdData [])).
  { unfold dec_read, eff0. rewrite errno_of_lit by lia. reflexivity. }
  rewrite E in Hd. injection Hd as <-. reflexivity.
Qed.

(** A read of /dev/urandom delivers between one byte and the count, from the front of the declared stream, which
    stays infinite ([Lib.Nodes.minv_urandom]); the fd table, the file system and the working folder stay. *)
Lemma stepG_read_rand : forall fd buf cnt mo w rsp mo' evs a,
  0 < cnt < 2^63 -> fd_lookup (m_fds mo) (Z_to_bv 64 fd) = Some (FdUrandom true false) ->
  stepG (NRead fd buf cnt) mo w rsp mo' evs -> dec_read buf cnt rsp = Some a ->
  evs = [] /\ m_fds mo' = m_fds mo /\ m_fs mo' = m_fs mo /\ m_cwd mo' = m_cwd mo /\
  exists bs, a = RdData bs /\ (1 <= length bs)%nat /\ Z.of_nat (length bs) <= cnt.
Proof.
  intros fd buf cnt mo w rsp mo' evs a Hc Hlk ((_ & _ & Hmi & _) & Hst & _) Hd.
  destruct Hst as [-> H]. rewrite Hlk in H. cbv beta iota in H. destruct H as (k & Hk & -> & ->).
  assert (Hkr : 0 < k <= cnt).
  { destruct Hk as [-> | Hk]; [lia|].
    unfold LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.ReadWrite.random_page_stopb in Hk.
    apply andb_true_iff in Hk as [Hk _]. apply andb_true_iff in Hk as [H1 H2].
    apply Z.ltb_lt in H1. apply Z.ltb_lt in H2. lia. }
  pose proof (stream_take_z_infinite_length (m_urandom mo) k (minv_urandom mo Hmi) ltac:(lia)) as Hlen.
  split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
  exists (fst (stream_take_z (m_urandom mo) k)).
  assert (E : dec_read buf cnt (mkEffect (len_word (fst (stream_take_z (m_urandom mo) k)))
                 [(Z_to_bv 64 buf, fst (stream_take_z (m_urandom mo) k))] [])
              = Some (RdData (fst (stream_take_z (m_urandom mo) k)))).
  { unfold dec_read, len_word. rewrite bv_eqb_refl. rewrite unsigned_lit by lia. rewrite Hlen.
    replace ((1 <=? k)%Z) with true by (symmetry; apply Z.leb_le; lia).
    replace ((k <=? cnt)%Z) with true by (symmetry; apply Z.leb_le; lia).
    rewrite Z.eqb_refl. reflexivity. }
  rewrite E in Hd. injection Hd as <-. split; [reflexivity|]. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* Arithmetic of the read loop (submission 5's, PDDriver's)                  *)
(* ------------------------------------------------------------------------- *)

Lemma firstn_add_skipn : forall {A} n k (l : list A), (n <= length l)%nat ->
  firstn n l ++ firstn k (skipn n l) = firstn (n + k) l.
Proof.
  intros A n. induction n as [|n IH]; intros k l H; [reflexivity|].
  destruct l as [|x l]; cbn in H; [lia|]. cbn [firstn skipn app Nat.add]. f_equal. apply IH. lia.
Qed.

Lemma firstn_prefix_len : forall {A} n c (l : list A), (n <= length l)%nat ->
  firstn n l ++ firstn c (skipn n l) = firstn (n + length (firstn c (skipn n l))) l.
Proof.
  intros A n c l H. rewrite <- firstn_add_skipn by exact H. f_equal.
  rewrite length_firstn. rewrite firstn_min_length. reflexivity.
Qed.

Lemma file_read_lit : forall data n cnt, 0 <= cnt < 2^64 -> Z.of_nat n < 2^64 ->
  file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt) = firstn (Z.to_nat cnt) (skipn n data).
Proof.
  intros data n cnt Hc Hn. rewrite file_read_unguarded. unfold word_to_nat. rewrite !unsigned_lit by lia.
  rewrite Nat2Z.id. reflexivity.
Qed.

Definition capk (c : Z) : Prop := exists k, (k <= 10)%nat /\ c = 65536 * 2 ^ (Z.of_nat k).

Lemma capk_le : forall c, capk c -> 65536 <= c <= 67108864.
Proof.
  intros c (k & Hk & ->). split.
  - pose proof (Z.pow_le_mono_r 2 0 (Z.of_nat k) ltac:(lia) ltac:(lia)). lia.
  - pose proof (Z.pow_le_mono_r 2 (Z.of_nat k) 10 ltac:(lia) ltac:(lia)). change (2^10) with 1024 in *. lia.
Qed.

Lemma capk_double : forall c, capk c -> c < 67108864 -> capk (c * 2).
Proof.
  intros c (k & Hk & ->) Hlt. exists (S k). split.
  - destruct (Nat.eq_dec k 10) as [->|NE]; [cbn in Hlt; lia| lia].
  - rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia. lia.
Qed.

Lemma size_ok : forall n, 0 <= n <= 2^62 -> size_overflows n = false.
Proof. intros n Hn. unfold size_overflows. apply Z.leb_gt. lia. Qed.

Lemma zlength_map_bv : forall (data : list byte), zlength (map bv_unsigned data) = zlength data.
Proof. intros. unfold zlength. rewrite length_map. reflexivity. Qed.

Lemma evws_app_1 : forall (cs : list (Z * list Z)) (l : list Z), evws (cs ++ [(1, l)]) = evws cs ++ evw 1 l.
Proof. intros cs l. unfold evws. rewrite map_app, concat_app. cbn [map concat fst snd]. rewrite app_nil_r. reflexivity. Qed.

(* ------------------------------------------------------------------------- *)
(* The driver                                                                *)
(* ------------------------------------------------------------------------- *)

(** The ghost the harness reads: lps's initial fd table and the input file system. *)
Definition Gh (fs : Fs) (s : GSt) : Prop := gs_fds s = fds_std /\ gs_fs s = fs.

Section Drv.
Context {CE__ : Ceiling}.

(** The allocator invariant the driver carries to the harness, with its malloc / free specs. *)
Variable Ia : PState -> Prop.
Hypothesis Ia_malloc : forall X n (K : assnW (St:=PState)), fstable K -> size_overflows n = false ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia s) (raw_malloc n)
    (fun r s mo w tr => (K s mo w tr /\ Ia s) /\ r <> None).
Hypothesis Ia_free : forall X p (K : assnW (St:=PState)), fstable K ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia s) (raw_free p) (fun _ s mo w tr => K s mo w tr /\ Ia s).

Lemma lift_Ia : forall {A} X (c : Monad.M PState A) (K : assnW (St:=GSt)) (R : A -> Prop),
  fstableG K ->
  (forall Kp : assnW (St:=PState), fstable Kp ->
     mspecW no_enomemG X (fun s mo w tr => Kp s mo w tr /\ Ia s) c (fun a s mo w tr => (Kp s mo w tr /\ Ia s) /\ R a)) ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia (gs_p s)) (lift c)
    (fun a s mo w tr => (K s mo w tr /\ Ia (gs_p s)) /\ R a).
Proof.
  intros A X c K R HK Hc. apply mspecW_pointwise. intros s0 mo0 w0 tr0 H0.
  eapply mspecW_conseq; [apply (mspecW_lift_at X c s0 (fun p mo w tr => K (set_p p s0) mo w tr /\ Ia p)); apply Hc| |].
  - intros p mo w tr p' mo' Hp Hso Hfd Hfs. exact (HK (set_p p s0) mo w tr p' mo' Hp Hso Hfd Hfs).
  - intros s mo w tr (-> & -> & -> & ->). split; [reflexivity|]. cbv beta. rewrite set_p_gs_p. exact H0.
  - intros a s mo w tr (p & -> & (HKp & HI) & HR). split; [split; [exact HKp| exact HI]| exact HR].
Qed.

Lemma drv_malloc_Ia : forall X n (K : assnW (St:=GSt)), fstableG K -> size_overflows n = false ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia (gs_p s)) (drv_malloc_g n)
    (fun r s mo w tr => (K s mo w tr /\ Ia (gs_p s)) /\ r <> None).
Proof.
  intros X n K HK Hn. unfold drv_malloc_g. apply lift_Ia; [exact HK|]. intros Kp HKp. apply Ia_malloc; assumption.
Qed.

Lemma drv_free_Ia : forall X p (K : assnW (St:=GSt)), fstableG K ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ Ia (gs_p s)) (drv_free_g p)
    (fun _ s mo w tr => K s mo w tr /\ Ia (gs_p s)).
Proof.
  intros X p K HK. unfold drv_free_g.
  eapply mspecW_post; [apply (lift_Ia X (raw_free p) K (fun _ => True)); [exact HK|]|].
  - intros Kp HKp. eapply mspecW_post; [apply Ia_free; exact HKp|]. intros u s mo w tr H. split; [exact H| exact I].
  - intros u s mo w tr [H _]. exact H.
Qed.

Section ReadLoop.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable path : list Z.
Variable tr0 : list event.
Variable w1 : rword.

Local Notation mspecG := (mspecW no_enomemG X).

Definition Ifile (ino : Fs.ino) (data : list byte) (st : @rd_st bptr) : assnW (St:=GSt) :=
  fun s mo w tr => exists n, rd_content st = map bv_unsigned (firstn n data) /\ (n <= length data)%nat
    /\ m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (FdFile ino (Z_to_bv 64 (Z.of_nat n)))
    /\ m_fs mo = fs /\ fs_ino_data fs ino = data
    /\ Z.of_nat n <= rd_cap st /\ capk (rd_cap st) /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s)
    /\ w = w1 /\ tr = tr0.

Definition Qfile (ino : Fs.ino) (data : list byte) (r : rd_result (ptr:=bptr)) : assnW (St:=GSt) :=
  fun s mo w tr => m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s) /\ w = w1 /\
    match r with
    | RdExit => 67108864 <= zlength data /\ tr = tr0 ++ evw 2 msg_too_big
    | RdDone _ content => content = map bv_unsigned data /\ zlength data < 67108864 /\ tr = tr0
        /\ exists off, m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (FdFile ino off)
    end.

Definition Kobs (fds : list (word * FdEntry)) (so : stdout_st) (tr1 : list event) : assnW (St:=GSt) :=
  fun s mo w tr => m_fds mo = fds /\ m_fs mo = fs /\ ps_so (gs_p s) = so /\ Gh fs s /\ w = w1 /\ tr = tr1.

Lemma Kobs_fstable : forall fds so tr1, fstableG (Kobs fds so tr1).
Proof using fs w1.
  intros fds so tr1 s mo w tr p' mo' (H1 & H2 & H3 & (H4 & H4') & H5 & H6) Hso Hfd Hfs.
  unfold Kobs, Gh. cbn [set_p gs_p gs_fds gs_fs].
  split; [rewrite Hfd; exact H1|]. split; [rewrite Hfs; exact H2|]. split; [rewrite Hso; exact H3|].
  split; [split; assumption|]. split; assumption.
Qed.

Lemma read_loop_body_file_W : forall ino data st,
  mspecG (Ifile ino data st) (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path st)
    (fun r => match r with inl st' => Ifile ino data st' | inr v => Qfile ino data v end).
Proof.
  intros ino data st. unfold read_loop_body.
  apply mspecW_pointwise. intros s0 mo0 w2 tr1 (n & Hc & Hn & Hfd & Hfs & Hdata & Hcap & Hk & Hso & HG & HI & -> & ->).
  pose proof (capk_le _ Hk) as Hkb.
  assert (Hlen : zlength (rd_content st) = Z.of_nat n).
  { rewrite Hc. unfold zlength. rewrite length_map, length_firstn. lia. }
  eapply mspecW_bind with (Q1 := fun g s mo w tr => match g with
       | None => Qfile ino data RdExit s mo w tr
       | Some st1 => Ifile ino data st1 s mo w tr /\ rd_content st1 = rd_content st /\ Z.of_nat n < rd_cap st1 end).
  - destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Eq|NE].
    + destruct (MAX_INPUT <=? rd_cap st) eqn:Emax.
      * apply Z.leb_le in Emax. unfold MAX_INPUT in Emax.
        eapply mspecW_seq.
        { eapply mspecW_pre; [apply (s_diag_W X DTooBig tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w1)); exact I|].
          intros s mo w tr (-> & -> & -> & ->). auto. }
        intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). unfold Qfile.
        splits; try assumption; try reflexivity.
        assert (Z.of_nat n = 67108864) by lia. unfold zlength. lia.
      * apply Z.leb_gt in Emax. unfold MAX_INPUT in Emax.
        eapply mspecW_bind.
        { eapply mspecW_pre; [apply (drv_malloc_Ia X (rd_cap st * 2) (Kobs (m_fds mo0) stdout_init tr0));
            [apply Kobs_fstable| apply size_ok; lia]|].
          intros s mo w tr (-> & -> & -> & ->). unfold Kobs. splits; auto. }
        intros [nb|]; [|apply mspecW_pure; intros []; reflexivity].
        apply mspecW_pure. intros _.
        eapply mspecW_seq; [apply drv_free_Ia; apply Kobs_fstable|]. intros _.
        apply mspecW_ret. intros s mo w tr ((Hfd' & Hfs' & Hso' & HG' & -> & ->) & HI'). unfold Ifile. cbn [rd_content rd_cap].
        split; [|split; [reflexivity| lia]].
        exists n. splits; auto; try congruence; try lia. apply capk_double; [exact Hk| lia].
    + apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). split; [|split; [reflexivity| lia]].
      exists n. splits; auto.
  - intros [st1|]; [|apply mspecW_ret; intros s mo w tr H; exact H].
    apply mspecW_pointwise.
    intros s1 mo1 w3 tr1' ((n' & Hc1 & Hn1 & Hfd1 & Hfs1 & _ & Hcap1 & Hk1 & Hso1 & HG1 & HI1 & -> & ->) & Hc' & Hlt).
    assert (En : n' = n).
    { rewrite Hc in Hc'. rewrite Hc1 in Hc'. apply (f_equal (@length Z)) in Hc'. rewrite !length_map, !length_firstn in Hc'. lia. }
    subst n'.
    pose proof (capk_le _ Hk1) as Hkb1.
    eapply mspecW_bind with (Q1 := fun s' s mo w tr => s = s1 /\ mo = mo1 /\ w = w1 /\ tr = tr0); [apply mspecW_get; auto|].
    intros _.
    cbv zeta. rewrite Hlen.
    set (cnt := Z.min (rd_cap st1 - Z.of_nat n) 65536).
    assert (Hcnt : 0 < cnt <= rd_cap st1 - Z.of_nat n) by (unfold cnt; lia).
    assert (Hlk : fd_lookup (m_fds mo1) (Z_to_bv 64 3) = Some (FdFile ino (Z_to_bv 64 (Z.of_nat n)))).
    { rewrite Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity. }
    eapply mspecW_bind with (Q1 := fun a s mo w tr => s = s1 /\ w = w1 /\ tr = tr0 /\ m_fs mo = fs /\
        a = RdData (file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt)) /\
        m_fds mo = fd_insert fds_std (Z_to_bv 64 3)
          (FdFile ino (Z_to_bv 64 (Z.of_nat n + Z.of_nat (length (file_read data (Z_to_bv 64 (Z.of_nat n)) (Z_to_bv 64 cnt))))))).
    { apply msysW_plain; [exact I| reflexivity|].
      intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
      rewrite <- Hfs1 in Hdata.
      destruct (stepG_read_file 3 rstage cnt mo1 w1 rsp mo' evs a ino (Z_to_bv 64 (Z.of_nat n)) ltac:(lia)
                  ltac:(rewrite unsigned_lit by lia; lia) Hlk Hst Hd)
        as (-> & -> & ->).
      rewrite Hdata, app_nil_r. splits; [reflexivity| reflexivity| reflexivity| rewrite m_fs_with_fds; exact Hfs1| reflexivity|].
      rewrite m_fds_with_fds, Hfd1, fd_insert_insert. unfold len_word. rewrite lit_add_lit. reflexivity. }
    intros a. apply mspecW_pointwise. intros s2 mo2 w4 tr2 (-> & -> & -> & Hfs2 & -> & Hfd2).
    rewrite (file_read_lit data n cnt) in Hfd2 |- * by lia.
    set (bs := firstn (Z.to_nat cnt) (skipn n data)) in *.
    destruct (Nat.eqb_spec (length bs) 0) as [E0|NE0].
    + apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold Qfile.
      assert (Hsk : skipn n data = []).
      { apply length_zero_iff_nil in E0. unfold bs in E0.
        destruct (skipn n data) as [|x l] eqn:Esk; [reflexivity|]. exfalso.
        destruct (Z.to_nat cnt) eqn:Ec; [lia|]. cbn in E0. discriminate. }
      assert (Hnd : n = length data).
      { pose proof (length_skipn n data) as L. rewrite Hsk in L. cbn in L. lia. }
      splits; try assumption; try reflexivity.
      * rewrite Hc1. f_equal. subst n. apply firstn_all.
      * unfold zlength. lia.
      * exists (Z_to_bv 64 (Z.of_nat n + Z.of_nat (length bs))). exact Hfd2.
    + apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold Ifile. cbn [rd_content rd_cap].
      exists (n + length bs)%nat. splits; auto.
      * rewrite Hc1. unfold u8s_of_bytes. rewrite <- map_app. f_equal. apply firstn_prefix_len. exact Hn1.
      * unfold bs. rewrite length_firstn, length_skipn. lia.
      * rewrite Hfd2. f_equal. f_equal. f_equal. lia.
      * unfold bs. rewrite length_firstn. lia.
Qed.

Definition Idir (st : @rd_st bptr) : assnW (St:=GSt) :=
  fun s mo w tr => (exists k, fd_lookup (m_fds mo) (Z_to_bv 64 3) = Some (FdDir k)) /\ m_fs mo = fs
                 /\ ps_so (gs_p s) = stdout_init
                 /\ Gh fs s /\ Ia (gs_p s) /\ w = w1 /\ tr = tr0 /\ rd_content st = [] /\ rd_cap st = 65536.

Definition Qdir (r : rd_result (ptr:=bptr)) : assnW (St:=GSt) :=
  fun s mo w tr => r = RdExit /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s)
                 /\ tr = tr0 ++ evw 2 (msg_read_error path).

Lemma read_loop_body_dir_W : forall st, zlength path < 2^32 ->
  mspecG (Idir st) (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path st)
    (fun r => match r with inl st' => Idir st' | inr v => Qdir v end).
Proof.
  intros st Hpath. unfold read_loop_body.
  apply mspecW_pointwise. intros s0 mo0 w0 tr1 ((kd & Hfd) & Hfs & Hso & HG & HI & -> & -> & Hc & Hcap).
  rewrite Hc, Hcap. cbn [zlength length Z.of_nat]. change (0 =? 65536) with false. cbv iota.
  eapply mspecW_bind with (Q1 := fun g s mo w tr => g = Some st /\ s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0);
    [apply mspecW_ret; intros s mo w tr (-> & -> & -> & ->); auto|].
  intros g. apply mspecW_pointwise. intros s1 mo1 w2 tr2 (-> & -> & -> & -> & ->).
  eapply mspecW_bind with (Q1 := fun s' s mo w tr => s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0); [apply mspecW_get; auto|].
  intros _.
  cbv zeta. rewrite Hcap, Hc. change (Z.min (65536 - zlength (@nil Z)) 65536) with 65536.
  eapply mspecW_bind with (Q1 := fun a s mo w tr => s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0 /\ exists e, a = RdErr e).
  { apply msysW_plain; [exact I| reflexivity|].
    intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
    destruct (stepG_read_dir 3 rstage 65536 mo0 w1 rsp mo' evs a kd ltac:(lia) Hfd Hst Hd) as (-> & -> & He).
    rewrite app_nil_r. auto. }
  intros a. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (-> & -> & -> & -> & e & ->).
  eapply mspecW_seq.
  { eapply mspecW_pre; [apply (s_diag_W X (DReadError path) tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w1)); exact Hpath|].
    intros s mo w tr (-> & -> & -> & ->). auto. }
  intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). unfold Qdir. splits; auto.
Qed.

(** /dev/null: the first read delivers no byte, so the loop is done with no content. *)
Definition Inull (st : @rd_st bptr) : assnW (St:=GSt) :=
  fun s mo w tr => m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (FdDevNull true false) /\ m_fs mo = fs
                 /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s) /\ w = w1 /\ tr = tr0
                 /\ rd_content st = [] /\ rd_cap st = 65536.

Definition Qnull (r : rd_result (ptr:=bptr)) : assnW (St:=GSt) :=
  fun s mo w tr => (exists b, r = RdDone b []) /\ m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (FdDevNull true false)
                 /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s) /\ w = w1 /\ tr = tr0.

Lemma read_loop_body_null_W : forall st,
  mspecG (Inull st) (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path st)
    (fun r => match r with inl st' => Inull st' | inr v => Qnull v end).
Proof.
  intros st. unfold read_loop_body.
  apply mspecW_pointwise. intros s0 mo0 w0 tr1 (Hfd & Hfs & Hso & HG & HI & -> & -> & Hc & Hcap).
  rewrite Hc, Hcap. cbn [zlength length Z.of_nat]. change (0 =? 65536) with false. cbv iota.
  eapply mspecW_bind with (Q1 := fun g s mo w tr => g = Some st /\ s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0);
    [apply mspecW_ret; intros s mo w tr (-> & -> & -> & ->); auto|].
  intros g. apply mspecW_pointwise. intros s1 mo1 w2 tr2 (-> & -> & -> & -> & ->).
  eapply mspecW_bind with (Q1 := fun s' s mo w tr => s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0); [apply mspecW_get; auto|].
  intros _.
  cbv zeta. rewrite Hcap, Hc. change (Z.min (65536 - zlength (@nil Z)) 65536) with 65536.
  assert (Hlk : fd_lookup (m_fds mo0) (Z_to_bv 64 3) = Some (FdDevNull true false)).
  { rewrite Hfd, fd_lookup_insert, bv_eqb_refl. reflexivity. }
  eapply mspecW_bind with (Q1 := fun a s mo w tr => s = s0 /\ mo = mo0 /\ w = w1 /\ tr = tr0 /\ a = RdData []).
  { apply msysW_plain; [exact I| reflexivity|].
    intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
    destruct (stepG_read_null 3 rstage 65536 mo0 w1 rsp mo' evs a Hlk Hst Hd) as (-> & -> & ->).
    rewrite app_nil_r. auto. }
  intros a. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (-> & -> & -> & -> & ->).
  cbn [length Nat.eqb]. apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). cbv beta iota. unfold Qnull.
  splits; auto. eexists; reflexivity.
Qed.

(** /dev/urandom: every read delivers at least one byte ([stepG_read_rand]), so the content grows to the capacity
    and the capacity to the bound, where the driver refuses the input. *)
Definition Irand (st : @rd_st bptr) : assnW (St:=GSt) :=
  fun s mo w tr => m_fds mo = fd_insert fds_std (Z_to_bv 64 3) (FdUrandom true false) /\ m_fs mo = fs
    /\ zlength (rd_content st) <= rd_cap st /\ capk (rd_cap st) /\ ps_so (gs_p s) = stdout_init /\ Gh fs s
    /\ Ia (gs_p s) /\ w = w1 /\ tr = tr0.

Definition Qrand (r : rd_result (ptr:=bptr)) : assnW (St:=GSt) :=
  fun s mo w tr => r = RdExit /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s) /\ w = w1
    /\ tr = tr0 ++ evw 2 msg_too_big.

Lemma read_loop_body_rand_W : forall st,
  mspecG (Irand st) (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path st)
    (fun r => match r with inl st' => Irand st' | inr v => Qrand v end).
Proof.
  intros st. unfold read_loop_body.
  apply mspecW_pointwise. intros s0 mo0 w2 tr1 (Hfd & Hfs & Hcap & Hk & Hso & HG & HI & -> & ->).
  pose proof (capk_le _ Hk) as Hkb.
  eapply mspecW_bind with (Q1 := fun g s mo w tr => match g with
       | None => Qrand RdExit s mo w tr
       | Some st1 => Irand st1 s mo w tr /\ rd_content st1 = rd_content st /\ zlength (rd_content st) < rd_cap st1 end).
  - destruct (Z.eqb_spec (zlength (rd_content st)) (rd_cap st)) as [Eq|NE].
    + destruct (MAX_INPUT <=? rd_cap st) eqn:Emax.
      * eapply mspecW_seq.
        { eapply mspecW_pre; [apply (s_diag_W X DTooBig tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w1)); exact I|].
          intros s mo w tr (-> & -> & -> & ->). auto. }
        intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). unfold Qrand.
        splits; try assumption; reflexivity.
      * apply Z.leb_gt in Emax. unfold MAX_INPUT in Emax.
        eapply mspecW_bind.
        { eapply mspecW_pre; [apply (drv_malloc_Ia X (rd_cap st * 2) (Kobs (m_fds mo0) stdout_init tr0));
            [apply Kobs_fstable| apply size_ok; lia]|].
          intros s mo w tr (-> & -> & -> & ->). unfold Kobs. splits; auto. }
        intros [nb|]; [|apply mspecW_pure; intros []; reflexivity].
        apply mspecW_pure. intros _.
        eapply mspecW_seq; [apply drv_free_Ia; apply Kobs_fstable|]. intros _.
        apply mspecW_ret. intros s mo w tr ((Hfd' & Hfs' & Hso' & HG' & -> & ->) & HI'). unfold Irand.
        cbn [rd_content rd_cap].
        split; [|split; [reflexivity| lia]].
        splits; try assumption; try congruence; try lia; try reflexivity. apply capk_double; [exact Hk| lia].
    + apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). split; [|split; [reflexivity| lia]].
      unfold Irand. splits; auto.
  - intros [st1|]; [|apply mspecW_ret; intros s mo w tr H; exact H].
    apply mspecW_pointwise.
    intros s1 mo1 w3 tr1' ((Hfd1 & Hfs1 & Hcap1 & Hk1 & Hso1 & HG1 & HI1 & -> & ->) & Hc' & Hlt).
    pose proof (capk_le _ Hk1) as Hkb1.
    eapply mspecW_bind with (Q1 := fun s' s mo w tr => s = s1 /\ mo = mo1 /\ w = w1 /\ tr = tr0); [apply mspecW_get; auto|].
    intros _.
    cbv zeta.
    assert (Hcnt : 0 < Z.min (rd_cap st1 - zlength (rd_content st)) 65536 <= rd_cap st1 - zlength (rd_content st))
      by lia.
    assert (Hlk : fd_lookup (m_fds mo1) (Z_to_bv 64 3) = Some (FdUrandom true false)).
    { rewrite Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity. }
    eapply mspecW_bind with (Q1 := fun a s mo w tr => s = s1 /\ w = w1 /\ tr = tr0 /\ m_fs mo = fs /\
        m_fds mo = m_fds mo1 /\ exists bs, a = RdData bs /\ (1 <= length bs)%nat
          /\ Z.of_nat (length bs) <= Z.min (rd_cap st1 - zlength (rd_content st)) 65536).
    { apply msysW_plain; [exact I| reflexivity|].
      intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
      destruct (stepG_read_rand 3 rstage (Z.min (rd_cap st1 - zlength (rd_content st)) 65536) mo1 w1 rsp mo' evs a
                  ltac:(lia) Hlk Hst Hd) as (-> & Hfd' & Hfs' & _ & Ha).
      rewrite app_nil_r. split; [reflexivity|]. split; [reflexivity|]. split; [reflexivity|].
      split; [congruence|]. split; [exact Hfd'| exact Ha]. }
    intros a. apply mspecW_pointwise. intros s2 mo2 w4 tr2 (-> & -> & -> & Hfs2 & Hfd2 & bs & -> & Hb1 & Hb2).
    destruct (Nat.eqb_spec (length bs) 0) as [E0|NE0]; [exfalso; lia|].
    cbv beta iota. apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold Irand. cbn [rd_content rd_cap].
    split; [congruence|]. split; [exact Hfs2|]. split.
    + unfold u8s_of_bytes, zlength in *. rewrite length_app, length_map. rewrite Hc'. lia.
    + splits; assumption || reflexivity.
Qed.

End ReadLoop.

(* ------------------------------------------------------------------------- *)
(* The reference's trace (S3's, over the calls' function)                    *)
(* ------------------------------------------------------------------------- *)

(** The calls' reference: payload, number of calls, file system, word -> the results, the writes that reach their fd
    during the calls, the stdout bytes still buffered at the exit, the file system. *)
Variable fcalls : list Z -> nat -> Fs -> rword -> option (list Z * list (Z * list Z) * list Z * Fs).

Definition file_traceD (data : list Z) (fs : Fs) (w : rword) : option ctraceM :=
  let len := zlength data in
  if 67108864 <=? len then Some (mkCTM [(2, msg_too_big)] 2 fs)
  else if len <? 6 then Some (mkCTM [(2, msg_short_hdr)] 2 fs)
  else if len <? 6 + cfg_len data then Some (mkCTM [(2, msg_cfg_overrun)] 2 fs)
  else match fcalls (payload_of data) (cfg_calls data) fs w with
       | Some (rcs, early, late, fs') => Some (mkCTM (early ++ [(1, late)]) (exit_of data rcs) fs')
       | None => None
       end.

(** S3's trace once argv has two entries: the driver's open of [seal path] from [cwd] with the word. *)
Definition ra_traceD (path : list Z) (cwd : Fs.path) (fs : Fs) (w : rword) : option ctraceM :=
  match driver_open path cwd fs w with
  | (OMFail, _) => Some (mkCTM [(2, msg_cannot_open path)] 2 fs)
  | (OMDir, _) => Some (mkCTM [(2, msg_read_error path)] 2 fs)
  | (OMFile data, w1) => file_traceD (map bv_unsigned data) fs w1
  | (OMBig, _) => Some (mkCTM [(2, msg_too_big)] 2 fs)
  end.

Definition ctraceD (argv : list (list Z)) (cwd : Fs.path) (fs : Fs) (w : rword) : option ctraceM :=
  if negb (Z.of_nat (length argv) =? 2) then Some (mkCTM [(2, msg_usage (nth 0 argv []))] 2 fs)
  else ra_traceD (nth 1 argv []) cwd fs w.

(** [driver_open]: a refusable open reads the first letter, and a [Some _] letter is "cannot open". *)
Lemma driver_open_refused : forall path cwd fs w k,
  fs_refusable_c fds_std fs cwd (drv_node path) = true -> hd None w = Some k ->
  driver_open path cwd fs w = (OMFail, tl w).
Proof.
  intros path cwd fs w k Hr Hk. unfold driver_open. rewrite Hr.
  destruct w as [|c w']; cbn [hd] in Hk; [discriminate Hk|]. subst c. reflexivity.
Qed.

(** Any other letter, or an open that is not refusable, takes the class of the principal answer. *)
Lemma driver_open_taken : forall path cwd fs w,
  (fs_refusable_c fds_std fs cwd (drv_node path) = false \/ hd None w = None) ->
  driver_open path cwd fs w
    = (open_class_mg path cwd fs, if fs_refusable_c fds_std fs cwd (drv_node path) then tl w else w).
Proof.
  intros path cwd fs w H. unfold driver_open.
  destruct (fs_refusable_c fds_std fs cwd (drv_node path)); [|reflexivity].
  destruct H as [H|H]; [discriminate H|].
  destruct w as [|[k|] w']; cbn [hd] in H; [reflexivity| discriminate H| reflexivity].
Qed.

Lemma ctraceD_2 : forall argv cwd fs w, Z.of_nat (length argv) = 2 ->
  ctraceD argv cwd fs w = ra_traceD (nth 1 argv []) cwd fs w.
Proof. intros argv cwd fs w H. unfold ctraceD. rewrite H. reflexivity. Qed.

Lemma ctraceD_usage : forall argv cwd fs w, Z.of_nat (length argv) <> 2 ->
  ctraceD argv cwd fs w = Some (mkCTM [(2, msg_usage (nth 0 argv []))] 2 fs).
Proof. intros argv cwd fs w H. unfold ctraceD. apply Z.eqb_neq in H. rewrite H. reflexivity. Qed.

Section ReadAll.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable cwd : Fs.path.
Variable path : list Z.
Variable tr0 : list event.
Variable w0 : rword.
Hypothesis Hpath : zlength path < 2^32.

Local Notation mspecG := (mspecW no_enomemG X).
Local Notation p := (seal (map (Z_to_bv 8) path)).

Definition Qra (r : rd_result (ptr:=bptr)) : assnW (St:=GSt) :=
  fun s mo w tr => m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s) /\
    match r with
    | RdExit => exists ct, ra_traceD path cwd fs w0 = Some ct /\ cm_code ct = 2 /\ cm_fs ct = fs
                /\ tr = tr0 ++ evws (cm_out ct)
    | RdDone _ content => exists data w1, driver_open path cwd fs w0 = (OMFile data, w1)
                /\ content = map bv_unsigned data
                /\ zlength data < 67108864 /\ w = w1 /\ tr = tr0 /\ m_fds mo = fds_std
    end.

Lemma read_all_mg_W :
  mspecG (fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ m_cwd mo = cwd /\ ps_so (gs_p s) = stdout_init
                         /\ Gh fs s /\ Ia (gs_p s) /\ w = w0 /\ tr = tr0)
    (read_all_mg io_g drv_malloc_g drv_free_g rstage path) Qra.
Proof.
  unfold read_all_mg. apply mspecW_pointwise. intros s0 mo0 w1 tr1 (Hfd0 & Hfs0 & Hcwd0 & Hso0 & HG0 & HI0 & -> & ->).
  assert (Hrf : fs_refusable (NOpen p) mo0 = fs_refusable_c fds_std fs cwd (drv_node path)).
  { unfold fs_refusable, drv_node. rewrite Hfd0, Hfs0, Hcwd0. reflexivity. }
  assert (Hpr : prin_c (m_fds mo0) (m_fs mo0) (m_cwd mo0) (NOpen p) = prin_c fds_std fs cwd (drv_node path)).
  { unfold drv_node. rewrite Hfd0, Hfs0, Hcwd0. reflexivity. }
  assert (Hres : RelSpecF.ores_of 0 mo0 p = drv_res path cwd fs).
  { unfold RelSpecF.ores_of, drv_res. rewrite Hfs0, Hcwd0. reflexivity. }
  eapply mspecW_bind with (Q1 := fun a s mo w tr => s = s0 /\ tr = tr0 /\ m_fs mo = fs /\
      match a with
      | SErr _ => mo = mo0 /\ exists w', driver_open path cwd fs w0 = (OMFail, w')
      | SVal v => v = 3 /\ exists ent, m_fds mo = fd_insert fds_std (Z_to_bv 64 3) ent
          /\ driver_open path cwd fs w0 = (open_class_mg path cwd fs, w)
          /\ ((exists k, ent = FdDir k /\ open_class_mg path cwd fs = OMDir)
              \/ (exists ino, ent = FdFile ino (Z_to_bv 64 0) /\ open_class_mg path cwd fs = OMFile (fs_ino_data fs ino))
              \/ (ent = FdDevNull true false /\ open_class_mg path cwd fs = OMFile [])
              \/ (ent = FdUrandom true false /\ open_class_mg path cwd fs = OMBig))
      end).
  { apply msysW_node; [exact I|].
    intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
    destruct (stepW_open_l p mo0 w0 rsp mo' evs a Hst Hd) as (-> & Ha). rewrite app_nil_r.
    destruct Ha as [(Hr & (k & Hk) & -> & e & ->) | (Hu & Ha)].
    - split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfs0|]. cbv beta iota.
      split; [reflexivity|]. exists (tl w0). rewrite Hrf in Hr. exact (driver_open_refused path cwd fs w0 k Hr Hk).
    - assert (Htk : driver_open path cwd fs w0 = (open_class_mg path cwd fs, wrest (NOpen p) mo0 w0)).
      { rewrite (driver_open_taken path cwd fs w0 ltac:(rewrite <- Hrf; exact Hu)). unfold wrest. rewrite Hrf.
        reflexivity. }
      destruct Ha as [(Hnok & -> & e & ->) | (Hok & v & ent & -> & Hv & Hvr & Hent & ->)].
      + split; [reflexivity|]. split; [reflexivity|]. split; [exact Hfs0|]. cbv beta iota.
        split; [reflexivity|]. exists (wrest (NOpen p) mo0 w0). rewrite Htk. f_equal.
        unfold open_class_mg. rewrite <- Hpr.
        destruct (prin_c (m_fds mo0) (m_fs mo0) (m_cwd mo0) (NOpen p)) eqn:Ep;
          [exfalso; apply Hnok; first [reflexivity | exact Ep]| reflexivity| reflexivity].
      + rewrite Hfd0, alloc_fd_std in Hv. apply Z_to_bv_3 in Hv; [|exact Hvr]. subst v.
        assert (Hcl : open_class_mg path cwd fs = res_class fs (drv_res path cwd fs)).
        { unfold open_class_mg. rewrite <- Hpr, Hok. reflexivity. }
        rewrite Hres in Hent.
        split; [reflexivity|]. split; [reflexivity|].
        split; [rewrite m_fs_with_fds; destruct (dev_ent ent); rewrite ?m_fs_with_fd_unpinned; exact Hfs0|].
        cbv beta iota. split; [reflexivity|]. exists ent. split; [rewrite m_fds_with_fds, Hfd0; reflexivity|].
        split; [exact Htk|]. rewrite Hcl. exact (open_ent_class fs _ ent Hent). }
  intros a. apply mspecW_pointwise. intros s1 mo1 w2 tr2 (-> & -> & Hfs1 & Ha).
  destruct a as [e|v].
  - destruct Ha as (-> & w' & Hfail).
    eapply mspecW_seq.
    { eapply mspecW_pre; [apply (s_diag_W X (DCannotOpen path) tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w2)); exact Hpath|].
      intros s mo w tr (-> & -> & -> & ->). auto. }
    intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). unfold Qra. splits; auto.
    exists (mkCTM [(2, msg_cannot_open path)] 2 fs). splits; try reflexivity.
    + unfold ra_traceD. rewrite Hfail. reflexivity.
    + cbn [cm_out evws map concat fst snd]. rewrite app_nil_r. reflexivity.
  - destruct Ha as (-> & ent & Hfd1 & Hdo & Hcls).
    eapply mspecW_bind.
    { eapply mspecW_pre; [apply (drv_malloc_Ia X 65536 (Kobs fs w2 (m_fds mo1) stdout_init tr0));
        [apply Kobs_fstable| apply size_ok; lia]|].
      intros s mo w tr (-> & -> & -> & ->). unfold Kobs. splits; auto. }
    intros [buf|]; [|apply mspecW_pure; intros []; reflexivity]. apply mspecW_pure. intros _.
    destruct Hcls as [(kd & -> & Hcl)|[(ino & -> & Hcl)|[(-> & Hcl)|(-> & Hcl)]]].
    + (* a folder: the read answers EISDIR *)
      eapply mspecW_bind.
      { eapply mspecW_pre.
        - apply (mspecW_loop no_enomemG X (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path)
                  (Idir fs tr0 w2) (Qdir fs path tr0)).
          intros st. apply read_loop_body_dir_W. exact Hpath.
        - intros s mo w tr ((Hfd & Hfs & Hso & HG & -> & ->) & HI). unfold Idir. cbn [rd_content rd_cap]. splits; auto.
          exists kd. rewrite Hfd, Hfd1, fd_lookup_insert, bv_eqb_refl. reflexivity. }
      intros r. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (-> & Hfs2 & Hso2 & HG2 & HI2 & ->).
      apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold Qra. splits; auto.
      exists (mkCTM [(2, msg_read_error path)] 2 fs). splits; try reflexivity.
      * unfold ra_traceD. rewrite Hdo, Hcl. reflexivity.
      * cbn [cm_out evws map concat fst snd]. rewrite app_nil_r. reflexivity.
    + (* a file: its inode's bytes *)
      eapply mspecW_bind.
      { eapply mspecW_pre.
        - apply (mspecW_loop no_enomemG X (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path)
                  (Ifile fs tr0 w2 ino (fs_ino_data fs ino)) (Qfile fs tr0 w2 ino (fs_ino_data fs ino))).
          intros st. apply read_loop_body_file_W.
        - intros s mo w tr ((Hfd & Hfs & Hso & HG & -> & ->) & HI). unfold Ifile. exists 0%nat. cbn [rd_content rd_cap firstn map].
          splits; auto; try lia.
          + rewrite Hfd, Hfd1. reflexivity.
          + exists 0%nat. split; [lia| reflexivity]. }
      intros r. destruct r as [|buf' content].
      * apply mspecW_ret. intros s mo w tr (Hfs2 & Hso2 & HG2 & HI2 & _ & Hbig & ->). unfold Qra. splits; auto.
        exists (mkCTM [(2, msg_too_big)] 2 fs). splits; try reflexivity.
        unfold ra_traceD. rewrite Hdo, Hcl. unfold file_traceD. cbv zeta.
        rewrite zlength_map_bv. destruct (Z.leb_spec 67108864 (zlength (fs_ino_data fs ino))); [reflexivity| lia].
      * apply mspecW_pointwise. intros s2 mo2 w3 tr3 (Hfs2 & Hso2 & HG2 & HI2 & -> & -> & Hsmall & -> & off & Hfd2).
        eapply mspecW_bind with (Q1 := fun _ s mo w tr => s = s2 /\ m_fs mo = fs /\ w = w2 /\ tr = tr0 /\ m_fds mo = fds_std).
        { apply msysW_plain; [exact I| reflexivity|].
          intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
          assert (Hlk : fd_lookup (m_fds mo2) (Z_to_bv 64 3) <> None).
          { rewrite Hfd2, fd_lookup_insert, bv_eqb_refl. discriminate. }
          destruct (stepG_close_open 3 mo2 w2 rsp mo' evs Hlk Hst) as (-> & ->).
          rewrite app_nil_r, m_fs_with_fds, m_fds_with_fds, Hfd2, fd_remove_insert_std. splits; auto. }
        intros _. apply mspecW_ret. intros s mo w tr (-> & Hfs3 & -> & -> & Hfd3). unfold Qra. splits; auto.
        exists (fs_ino_data fs ino), w2. split; [rewrite Hdo, Hcl; reflexivity|].
        splits; auto.
    + (* /dev/null: no bytes *)
      eapply mspecW_bind.
      { eapply mspecW_pre.
        - apply (mspecW_loop no_enomemG X (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path)
                  (Inull fs tr0 w2) (Qnull fs tr0 w2)).
          intros st. apply read_loop_body_null_W.
        - intros s mo w tr ((Hfd & Hfs & Hso & HG & -> & ->) & HI). unfold Inull. cbn [rd_content rd_cap].
          splits; auto. rewrite Hfd, Hfd1. reflexivity. }
      intros r. apply mspecW_pointwise. intros s2 mo2 w3 tr3 ((b & Eb) & Hfd2 & Hfs2 & Hso2 & HG2 & HI2 & -> & ->).
      subst r. cbv iota.
      eapply mspecW_bind with (Q1 := fun _ s mo w tr => s = s2 /\ m_fs mo = fs /\ w = w2 /\ tr = tr0 /\ m_fds mo = fds_std).
      { apply msysW_plain; [exact I| reflexivity|].
        intros s mo w tr rsp mo' evs a (-> & -> & -> & ->) Hst Hd.
        assert (Hlk : fd_lookup (m_fds mo2) (Z_to_bv 64 3) <> None).
        { rewrite Hfd2, fd_lookup_insert, bv_eqb_refl. discriminate. }
        destruct (stepG_close_open 3 mo2 w2 rsp mo' evs Hlk Hst) as (-> & ->).
        rewrite app_nil_r, m_fs_with_fds, m_fds_with_fds, Hfd2, fd_remove_insert_std. splits; auto. }
      intros _. apply mspecW_ret. intros s mo w tr (-> & Hfs3 & -> & -> & Hfd3). unfold Qra. splits; auto.
      exists [], w2. split; [rewrite Hdo, Hcl; reflexivity|].
      splits; first [reflexivity | assumption | (unfold zlength; cbn [length Z.of_nat]; lia)].
    + (* /dev/urandom: the input bound *)
      eapply mspecW_bind.
      { eapply mspecW_pre.
        - apply (mspecW_loop no_enomemG X (read_loop_body io_g drv_malloc_g drv_free_g rstage 3 path)
                  (Irand fs tr0 w2) (Qrand fs tr0 w2)).
          intros st. apply read_loop_body_rand_W.
        - intros s mo w tr ((Hfd & Hfs & Hso & HG & -> & ->) & HI). unfold Irand. cbn [rd_content rd_cap].
          splits; auto;
            first [ rewrite Hfd, Hfd1; reflexivity
                  | (unfold zlength; cbn [length Z.of_nat]; lia)
                  | (exists 0%nat; split; [lia| reflexivity]) ]. }
      intros r. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (Er & Hfs2 & Hso2 & HG2 & HI2 & -> & ->). subst r.
      cbv iota. apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold Qra. splits; auto.
      exists (mkCTM [(2, msg_too_big)] 2 fs). splits; try reflexivity.
      unfold ra_traceD. rewrite Hdo, Hcl. reflexivity.
Qed.

End ReadAll.

(* ------------------------------------------------------------------------- *)
(* main_model_mg                                                             *)
(* ------------------------------------------------------------------------- *)

(** What the harness needs from the driver, and what it gives back: the calls end where [fcalls] ends (the file
    system), [run]'s status is the adapter's verdict, and the trace so far plus stdout's buffer is the calls' early
    writes and the late stdout bytes.  [NM] is the row's premise on the input file system. *)
Definition run_pre (fs : Fs) (wh : rword) (tr0 : list event) : assnW (St:=GSt) :=
  fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s)
    /\ w = wh /\ tr = tr0.

Definition run_post (fs : Fs) (payload : list Z) (ncalls : nat) (wh : rword) (tr0 : list event) (status : Z)
    : assnW (St:=GSt) :=
  fun s mo w tr => exists rcs early late, fcalls payload ncalls fs wh = Some (rcs, early, late, m_fs mo)
    /\ status = (if bad_of rcs then 78 else 0)
    /\ zlength (so_buf (ps_so (gs_p s))) < 2^62
    /\ tr ++ evw 1 (so_buf (ps_so (gs_p s))) = tr0 ++ evws early ++ evw 1 late.

Variable NM : Fs -> Prop.
Variable run : Z -> list Z -> M GSt Z.
(** The node fact a step may assume (S9: a section variable until        's ruling on [open_room]). *)
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.
Hypothesis H_RUN : forall X fs cfg payload wh tr0, zlength payload < 67108864 -> Forall (fun b => 0 <= b) payload ->
  NM fs ->
  mspecW ne X (run_pre fs wh tr0) (run cfg payload)
    (fun status => run_post fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0 status).

Lemma Forall_skipn_ok : forall {A} (P : A -> Prop) n l, Forall P l -> Forall P (skipn n l).
Proof. intros A P n. induction n as [|n IH]; intros [|x l] H; cbn; auto. inversion H; subst. apply IH. assumption. Qed.

Lemma bytes_nonneg : forall (data : list byte), Forall (fun b => 0 <= b) (map bv_unsigned data).
Proof. intros data. induction data as [|x data IH]; cbn; constructor; [| exact IH]. pose proof (bv_unsigned_in_range _ x). lia. Qed.

Section Main.
Variable X : list event -> Prop.
Variable rstage : Z.
Variable fs : Fs.
Variable cwd : Fs.path.
Variable tr0 : list event.
Variable w0 : rword.

Local Notation mspecG := (mspecW no_enomemG X).

Definition Qmain (argv : list (list Z)) (code : Z) : assnW (St:=GSt) :=
  fun s mo w tr => exists ct, ctraceD argv cwd fs w0 = Some ct /\ code = cm_code ct
     /\ m_fs mo = cm_fs ct /\ zlength (so_buf (ps_so (gs_p s))) < 2^62
     /\ tr ++ evw 1 (so_buf (ps_so (gs_p s))) = tr0 ++ evws (cm_out ct).

Lemma err_exit_W : forall d buf fds w1 tr1, diag_short d ->
  mspecG (fun s mo w tr => Kobs fs w1 fds stdout_init tr1 s mo w tr /\ Ia (gs_p s))
    (mbind (io_diag io_g d) (fun _ => mbind (drv_free_g buf) (fun _ => mret 2)))
    (fun c s mo w tr => c = 2 /\ m_fs mo = fs /\ ps_so (gs_p s) = stdout_init /\ tr = tr1 ++ evw 2 (diag_bytes d)).
Proof.
  intros d buf fds w1 tr1 Hd.
  eapply mspecW_seq with (R := fun s mo w tr => Kobs fs w1 fds stdout_init (tr1 ++ evw 2 (diag_bytes d)) s mo w tr /\ Ia (gs_p s)).
  { eapply mspecW_conseq; [apply (s_diag_W X d tr1 (fun s mo w => m_fds mo = fds /\ m_fs mo = fs
        /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ w = w1 /\ Ia (gs_p s))); exact Hd| |].
    - intros s mo w tr ((H1 & H2 & H3 & H4 & H5 & H6) & HI). splits; auto.
    - intros _ s mo w tr ((H1 & H2 & H3 & H4 & H5 & HI) & H6). unfold Kobs. splits; auto. }
  intros _. eapply mspecW_seq; [apply drv_free_Ia; apply Kobs_fstable|]. intros _.
  apply mspecW_ret. intros s mo w tr ((H1 & H2 & H3 & H4 & H5 & H6) & HI). auto.
Qed.

Lemma ftraceD_ok : forall content wh, zlength content < 67108864 ->
  ~ zlength content < HDR_MIN -> ~ zlength content < HDR_MIN + Z.land (le16 content) 0x7fff ->
  file_traceD content fs wh =
    match fcalls (skipn (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content)
                 (Z.to_nat (Z.land (if 0 <? Z.land (le16 content) 0x7fff then znth content 2 else 0) 3 + 1)) fs wh with
    | Some (rcs, early, late, fs') => Some (mkCTM (early ++ [(1, late)]) (exit_of content rcs) fs')
    | None => None
    end.
Proof.
  intros content wh Hb H1 H2. unfold file_traceD, HDR_MIN, le16 in *.
  destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [lia|].
  unfold cfg_len, payload_of, cfg_calls, cfg_word in *.
  destruct (Z.ltb_spec (zlength content) (6 + Z.land (znth content 0 + znth content 1 * 256) 32767)); [lia|].
  reflexivity.
Qed.

Lemma main_model_W : forall argv, Forall (fun a => zlength a < 2^32) argv -> NM fs ->
  mspecW ne X (fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ m_cwd mo = cwd /\ ps_so (gs_p s) = stdout_init
                         /\ Gh fs s /\ Ia (gs_p s) /\ w = w0 /\ tr = tr0)
    (main_model_mg io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv) (Qmain argv).
Proof.
  intros argv Hargv HNM. unfold main_model_mg.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspecW_pointwise. intros s0 mo0 w1 tr1 (Hfd0 & Hfs0 & Hcwd0 & Hso0 & HG0 & HI0 & -> & ->).
  destruct (Z.eqb_spec (Z.of_nat (length argv)) 2) as [E2|NE2]; cbn [negb].
  - eapply mspecW_bind; [eapply mspecW_pre; [apply (mspecW_anti _ _ NE_NOMEM);
                                             apply (read_all_mg_W X rstage fs cwd (nth 1 argv []) tr0 w0 (Hnth 1%nat))|]|].
    { intros s mo w tr (-> & -> & -> & ->). splits; auto. }
    intros [|buf content].
    + apply mspecW_ret. intros s mo w tr (Hfs & Hso & HG & HI & ct & Hct & Hcode & Hcfs & ->). exists ct.
      rewrite ctraceD_2 by exact E2. splits; [exact Hct| congruence| congruence| rewrite Hso; unfold zlength; cbn; lia|].
      rewrite Hso. cbn [so_buf stdout_init evw map]. rewrite app_nil_r. reflexivity.
    + apply mspecW_pointwise.
      intros s1 mo1 w2 tr2 (Hfs1 & Hso1 & HG1 & HI1 & data & w1' & Hdo & -> & Hsmall & -> & -> & Hfd1).
      assert (Hct : forall wh, driver_open (nth 1 argv []) cwd fs w0 = (OMFile data, wh) ->
                ctraceD argv cwd fs w0 = file_traceD (map bv_unsigned data) fs wh).
      { intros wh Ho. rewrite ctraceD_2 by exact E2. unfold ra_traceD. rewrite Ho. reflexivity. }
      specialize (Hct w1' Hdo).
      pose proof (zlength_map_bv data) as Hzl.
      set (content := map bv_unsigned data) in *.
      assert (Herr : forall d, diag_short d -> file_traceD content fs w1' = Some (mkCTM [(2, diag_bytes d)] 2 fs) ->
                mspecW ne X (fun s mo w tr => s = s1 /\ mo = mo1 /\ w = w1' /\ tr = tr0)
                  (mbind (io_diag io_g d) (fun _ => mbind (drv_free_g buf) (fun _ => mret 2))) (Qmain argv)).
      { intros d Hd Hft.
        eapply mspecW_conseq; [apply (mspecW_anti _ _ NE_NOMEM); apply (err_exit_W d buf (m_fds mo1) w1' tr0 Hd)| |].
        - intros s mo w tr (-> & -> & -> & ->). unfold Kobs. splits; auto.
        - intros c s mo w tr (-> & Hfs & Hso & ->). exists (mkCTM [(2, diag_bytes d)] 2 fs). rewrite Hct, Hft.
          splits; auto; rewrite Hso; [unfold zlength; cbn; lia|]. cbn [so_buf stdout_init evw map cm_out evws concat fst snd].
          rewrite !app_nil_r. reflexivity. }
      cbv zeta.
      destruct (Z.ltb_spec (zlength content) HDR_MIN) as [Hshort|Hlong].
      * apply Herr; [exact I|]. unfold file_traceD, HDR_MIN in *.
        destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [reflexivity| lia].
      * destruct (Z.ltb_spec (zlength content) (HDR_MIN + Z.land (le16 content) 0x7fff)) as [Hov|Hok].
        -- apply Herr; [exact I|]. unfold file_traceD, HDR_MIN, cfg_len, cfg_word, le16 in *.
           destruct (Z.leb_spec 67108864 (zlength content)); [lia|]. destruct (Z.ltb_spec (zlength content) 6); [lia|].
           destruct (Z.ltb_spec (zlength content) (6 + Z.land (znth content 0 + znth content 1 * 256) 32767)); [reflexivity| lia].
        -- set (cfg := if 0 <? Z.land (le16 content) 0x7fff then znth content 2 else 0) in *.
           set (payload := skipn (Z.to_nat (6 + Z.land (le16 content) 0x7fff)) content) in *.
           eapply mspecW_seq with (R := run_pre fs w1' tr0).
           { apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). unfold run_pre. splits; auto. }
           intros _.
           eapply mspecW_bind.
           { apply H_RUN; [| | exact HNM].
             - subst payload. unfold zlength in *. rewrite length_skipn. lia.
             - subst payload content. apply Forall_skipn_ok, bytes_nonneg. }
           intros status. apply mspecW_pointwise. intros s2 mo2 w3 tr3 (rcs & early & late & Hrc & -> & Hz & Htr).
           assert (Hft : ctraceD argv cwd fs w0
                         = Some (mkCTM (early ++ [(1, late)]) (exit_of content rcs) (m_fs mo2))).
           { rewrite Hct, (ftraceD_ok content w1') by lia. fold cfg payload. rewrite Hrc. reflexivity. }
           eapply mspecW_bind with (Q1 := fun st' s mo w tr => s = s2 /\ mo = mo2 /\ w = w3 /\ tr = tr3
               /\ st' = exit_of content rcs).
           { unfold exit_of, cfg_word. fold (le16 content). destruct (Z.testbit (le16 content) 15).
             - eapply mspecW_bind with (Q1 := fun n s mo w tr => (s = s2 /\ mo = mo2 /\ w = w3 /\ tr = tr3) /\ n = 0);
                 [apply mspecW_ret; intros s mo w tr H; split; [exact H| reflexivity]|].
               intros n. apply mspecW_pure. intros ->. apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->).
               splits; reflexivity.
             - apply mspecW_ret. intros s mo w tr (-> & -> & -> & ->). splits; auto. }
           intros status'. apply mspecW_pointwise. intros s3 mo3 w4 tr4 (-> & -> & -> & -> & ->).
           eapply mspecW_seq.
           { eapply mspecW_pre; [apply (mspecW_anti _ _ NE_NOMEM); apply (drv_free_W X buf
               (fun s mo w tr => m_fs mo = m_fs mo2 /\ ps_so (gs_p s) = ps_so (gs_p s2) /\ tr = tr3))|].
             - intros s mo w tr p' mo' (H1 & H2 & H3) Hso Hfd Hfs. cbn [set_p gs_p]. splits; congruence.
             - intros s mo w tr (-> & -> & -> & ->). splits; auto. }
           intros _. apply mspecW_ret. intros s mo w tr (Hfs & Hso & ->).
           exists (mkCTM (early ++ [(1, late)]) (exit_of content rcs) (m_fs mo2)). rewrite Hso.
           splits; [exact Hft| reflexivity| exact Hfs| exact Hz|].
           cbn [cm_out]. rewrite evws_app_1. exact Htr.
  - eapply mspecW_seq.
    { eapply mspecW_pre; [apply (mspecW_anti _ _ NE_NOMEM);
        apply (s_diag_W X (DUsage (nth 0 argv [])) tr0 (fun s mo w => s = s0 /\ mo = mo0 /\ w = w0)); exact (Hnth 0%nat)|].
      intros s mo w tr (-> & -> & -> & ->). auto. }
    intros _. apply mspecW_ret. intros s mo w tr ((-> & -> & ->) & ->). exists (mkCTM [(2, msg_usage (nth 0 argv []))] 2 fs).
    rewrite ctraceD_usage by exact NE2. cbn [cm_code cm_out cm_fs evws map concat fst snd].
    splits; auto; rewrite Hso0; [unfold zlength; cbn; lia|]. cbn [so_buf stdout_init evw map]. rewrite !app_nil_r. reflexivity.
Qed.

End Main.

(* ------------------------------------------------------------------------- *)
(* The whole program                                                         *)
(* ------------------------------------------------------------------------- *)

(** What a whole run from word [w0] ends with: [ctraceD]'s trace at [w0]. *)
Definition Xc (argv : list (list Z)) (cwd : Fs.path) (fs : Fs) (w0 : rword) (tr : list event) : Prop :=
  exists ct, ctraceD argv cwd fs w0 = Some ct /\ tr = cm_events ct.

Lemma exit_of_code : forall data rcs, exit_of data rcs = 0 \/ exit_of data rcs = 78.
Proof. intros data rcs. unfold exit_of. destruct (Z.testbit _ _); [auto|]. destruct (bad_of rcs); auto. Qed.

Lemma ctraceD_code : forall argv cwd fs w ct, ctraceD argv cwd fs w = Some ct ->
  cm_code ct = 0 \/ cm_code ct = 2 \/ cm_code ct = 78.
Proof.
  intros argv cwd fs w ct E. unfold ctraceD in E. destruct (negb _); [injection E as <-; auto|].
  unfold ra_traceD in E. destruct (driver_open _ cwd fs w) as [[| |data|] w1]; try (injection E as <-; auto).
  unfold file_traceD in E. cbv zeta in E.
  repeat match type of E with context [if ?c then _ else _] => destruct c end; try (injection E as <-; auto).
  destruct (fcalls _ _ _ _) as [[[[rcs early] late] fs']|]; [|discriminate E].
  injection E as <-. cbn [cm_code]. destruct (exit_of_code (map bv_unsigned data) rcs); auto.
Qed.

Lemma exit_code_small : forall c, c = 0 \/ c = 2 \/ c = 78 -> exit_code c = Z_to_bv 64 c.
Proof. intros c [->|[->| ->]]; apply bv_eq; vm_compute; reflexivity. Qed.

Section Prog.
Variable rstage : Z.
Variable fs : Fs.
Variable cwd : Fs.path.
Variable argv : list (list Z).
Variable w0 : rword.
Hypothesis Hargv : Forall (fun a => zlength a < 2^32) argv.
Hypothesis HNM : NM fs.

Local Notation X := (Xc argv cwd fs w0).
Local Notation mspecG := (mspecW no_enomemG X).

Definition P0 : assnW (St:=GSt) := fun s mo w tr => m_fds mo = fds_std /\ m_fs mo = fs /\ m_cwd mo = cwd
  /\ ps_so (gs_p s) = stdout_init /\ Gh fs s /\ Ia (gs_p s) /\ w = w0 /\ tr = [].

Lemma startup_W : mspecG P0 startup_g (fun _ => P0).
Proof.
  unfold startup_g. eapply mspecW_seq with (R := P0); [|intros _; apply mspecW_ret; auto].
  apply msysW_plain; [exact I| reflexivity|].
  intros s mo w tr rsp mo' evs a (H1 & H2 & H8 & H3 & H4 & H5 & H6 & H7) Hst _.
  pose proof (stepG_set_tid_cwd mo w rsp mo' evs Hst) as Hc.
  destruct (stepG_set_tid mo w rsp mo' evs Hst) as (-> & Hfd & Hfs). rewrite app_nil_r.
  unfold P0. splits; congruence.
Qed.

Lemma exit_model_W : forall code,
  mspecG (Qmain fs cwd [] w0 argv code) (exit_model io_g code) (fun _ _ _ _ _ => False).
Proof.
  intros code. unfold exit_model. apply mspecW_pointwise. intros s0 mo0 w1 tr1 (ct & Hct & Hcode & Hfs & Hl & Htr).
  eapply mspecW_seq.
  { eapply mspecW_pre; [apply (stdout_exit_flush_W (fun g => ps_so (gs_p g)) (fun so g => set_p (set_so_ps so (gs_p g)) g)
        X (fun _ _ => eq_refl) (fun _ => True) (fun _ _ _ => I) (fun mo w => m_fs mo = cm_fs ct) (ps_so (gs_p s0)) tr1 Hl)|].
    intros s mo w tr (-> & -> & -> & ->). unfold SoA. auto. }
  intros _. apply msysW_exit. intros s mo w tr (Hfs' & ->). exists ct. split; [exact Hct|].
  rewrite Htr, Hfs', Hcode, exit_code_small by exact (ctraceD_code _ _ _ _ _ Hct). unfold cm_events. reflexivity.
Qed.

Lemma prog_with_W : mspecW ne X P0 (prog_with_rs run rstage argv) (fun _ _ _ _ _ => False).
Proof using Hargv HNM H_RUN Ia_malloc Ia_free NE_NOMEM.
  unfold prog_with_rs. eapply mspecW_seq; [apply (mspecW_anti _ _ NE_NOMEM); apply startup_W|]. intros _.
  eapply mspecW_bind; [eapply mspecW_pre; [apply (main_model_W X rstage fs cwd [] w0 argv Hargv HNM)|]|].
  - intros s mo w tr H. exact H.
  - intros code. apply (mspecW_anti _ _ NE_NOMEM). apply exit_model_W.
Qed.

End Prog.

(** S8: the program tree from lps's initial model [mo], for every word [w0]: every exit along a path that follows
    [w0] is [ctraceD]'s trace at that word. *)
Theorem prog_twfW : forall segs rstage mo argv w0,
  Forall (fun a => zlength a < 2^32) (argv_Z argv) -> m_fds mo = fds_std -> NM (m_fs mo) ->
  Ia (ps_init (reservedZ segs)) ->
  twfW ne (Xc (argv_Z argv) (m_cwd mo) (m_fs mo) w0) (prog_rs run segs rstage mo argv) mo w0 [] (fun _ _ _ _ => True).
Proof.
  intros segs rstage mo argv w0 Hargv Hfd HNM HI. unfold prog_rs. apply twfW_ebind.
  eapply twfW_mono.
  - apply (prog_with_W rstage (m_fs mo) (m_cwd mo) (argv_Z argv) w0 Hargv HNM). unfold P0, Gh, gs_init. cbn [gs_p gs_fds gs_fs].
    splits; auto.
  - intros p mo' w' tr' [].
Qed.

End Drv.

(* ------------------------------------------------------------------------- *)
(* S3's current trace function is ctraceD at its calls                       *)
(* ------------------------------------------------------------------------- *)

(** S3's calls read as [fcalls] (MgCanon 0e919891, the first-call split of                      ): the first call's
    writes and its adapter line reach their fds at once, then the later calls' writes; the later lines stay in stdout's
    buffer until the exit. *)
Definition fcalls_of_mg (strerror : Z -> list Z) (vsnprintf : list Z -> list gz_arg -> option (list Z)) (gfuel : nat)
    (d : list Z) (n : nat) (fs : Fs) (w : rword) : option (list Z * list (Z * list Z) * list Z * Fs) :=
  match mg_ref_call strerror vsnprintf gfuel d fds_std fs w with
  | Some (r1, outs1, fds1, fs1, w1) =>
      match mg_calls strerror vsnprintf gfuel d (Nat.pred n) fds1 fs1 w1 with
      | Some (rs, outs2, _, fs', _) => Some (r1 :: rs, outs1 ++ [(1, dec_line r1)] ++ outs2, concat (map dec_line rs), fs')
      | None => None
      end
  | None => None
  end.

Lemma ctraceD_mg : forall strerror vsnprintf gfuel argv cwd fs w,
  ctraceD (fcalls_of_mg strerror vsnprintf gfuel) argv cwd fs w = ctrace_of strerror vsnprintf gfuel argv cwd fs w.
Proof.
  intros strerror vsnprintf gfuel argv cwd fs w. unfold ctraceD, ctrace_of, ra_traceD.
  destruct (negb _); [reflexivity|].
  destruct (driver_open _ cwd fs w) as [[| |data|] w1]; try reflexivity.
  unfold file_traceD, file_traceM, fcalls_of_mg. cbv zeta.
  destruct (67108864 <=? _); [reflexivity|]. destruct (_ <? 6); [reflexivity|]. destruct (_ <? 6 + _); [reflexivity|].
  destruct (mg_ref_call _ _ _ _ _ _ _) as [[[[[r1 outs1] fds1] fs1] w2]|]; [|reflexivity].
  destruct (mg_calls _ _ _ _ _ _ _ _) as [[[[[rs outs2] fds'] fs'] w3]|]; [|reflexivity].
  rewrite <- !app_assoc. reflexivity.
Qed.
