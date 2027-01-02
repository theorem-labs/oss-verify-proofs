(** * MgEq.MgNodesMF — lps-gzio-model's GzioNodesMF lemmas at minigzip's node type, and the errno letters
    (       , 2026-11-03; S4 of plan note mgz-eq-plan-1950)

    GzH/GzioNodesMF's lemmas (       's             copy, md5 9b7b2187, l.75-310) over MgEq/MgRefuse's copies of its
    definitions.  The only change is in the two explicit [destruct n as [...]] patterns ([nstep_mf_iff], [fo_exists]),
    which gain minigzip's three stdio nodes (NIoctlF fd, NReadvF fd b0 n0 b1 n1, NWritevF fd bufs); they inject nothing,
    so the existing [try] arms close them.
    New, for the errno letters of MgEq/MgEqStmt:
    - [errs_len] / [errno_at_in]: a refusable node's injected list is not empty, so [errno_at n k] is one of them;
    - [errno_at_of_in]: every injected errno is [errno_at n k] for some k;
    - [refused_with]: at a refusable node every injected errno is an [nstep] answer, and it is refused;
    - [node_step_letter]: [node_step_word] with a letter: the machine has a step at the row's configuration whose answer
      matches the letter at a refusable node ([None] always; [Some k] there);
    mgz-w (2026-11-19, model c0dd863a): GzH/GzioNodesMF e1bcc50f's c0dd hunks (gz-ab move297: the write
    nodes have one answer each; an AT_REMOVEDIR unlinkat of a file is refusable), at minigzip's node type;
    - [letter_of]: every step at a refusable node matches some letter.

             e1 (lps #2049 e8396b0b; team-lead ruling (a) of 2026-11-24): the refusal list depends on the state
    (MgEq/MgRefuse's [fs_errs_at n mo] / [fs_refusable n mo]: every errno the node answers but its principal answer
    [prin_c]).  The three facts about the file nodes' relations that the lemmas below rest on are proved here once,
    arm by arm: [node_errs_sound] (every errno of [node_errs_c] is an answer, the model and the events unchanged),
    [node_cases] (every answer is such an errno, or an answer that is none of [errs_small]'s errnos while [node_ok_c]
    holds) and [node_ok_sound] (where [node_ok_c] holds, such an answer exists).  [nstep_mf_iff], [refused_refusal],
    [unrefused_fo], [refused_exists], [unrefused_exists], [node_step_word], [machine_step_node] and the letter lemmas
    keep their shapes over [fs_errs_at n mo] (was [fs_errs n]); [errs_len], [errno_at_in], [errno_at_of_in],
    [refused_with] read [fs_errs_at n mo].  New: [unrefused_cases] (an unrefused step takes the principal answer).
    Gone: [create_res_mf], [mf_before_type_in], [mf_before_type_not] (they read the c0dd863a bodies), and
    [fo_refusable_noerr] / [fo_unrefused], which are false on #2049 (a forced-only answer may be a refusal: the walk's
    -ELOOP beside a followed link); [file_nodeb] moved to MgRefuse. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Exec ITree Nodes RelSpec RelSpecF OpenShort.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodes GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Open Scope Z_scope.

Lemma or_false_r : forall (A P : Prop), A <-> A \/ (false = true /\ P).
Proof. intros A P. split; [left; assumption | intros [H | [H _]]; [exact H | discriminate H]]. Qed.

(** gz-ab move297 (model c0dd863a): each write node has exactly one answer. *)
Lemma mf_writef_det : forall fd bs mo rsp1 mo1 evs1 rsp2 mo2 evs2,
  nstep (NWriteF fd bs) mo rsp1 mo1 evs1 -> nstep (NWriteF fd bs) mo rsp2 mo2 evs2 -> rsp1 = rsp2.
Proof.
  intros fd bs mo rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2. cbn [nstep] in H1, H2.
  destruct H1 as [_ H1], H2 as [_ H2]. unfold write_res in H1, H2. cbv zeta in H1, H2.
  repeat match goal with
         | H : context [match ?x with _ => _ end] |- _ => destruct x
         end;
    try contradiction; destruct H1 as [-> _], H2 as [-> _]; reflexivity.
Qed.

Lemma mf_writer_det : forall fd k mo rsp1 mo1 evs1 rsp2 mo2 evs2,
  nstep (NWriteR fd k) mo rsp1 mo1 evs1 -> nstep (NWriteR fd k) mo rsp2 mo2 evs2 -> rsp1 = rsp2.
Proof.
  intros fd k mo rsp1 mo1 evs1 rsp2 mo2 evs2 H1 H2. cbn [nstep] in H1, H2.
  destruct H1 as (_ & _ & e1 & E1 & ->), H2 as (_ & _ & e2 & E2 & ->). congruence.
Qed.

(* ------------------------------------------------------------------------- *)
(*          e1: the errno lists and the answers of the file nodes on #2049    *)
(* ------------------------------------------------------------------------- *)

Lemma zinb_In : forall e es, zinb e es = true <-> In e es.
Proof.
  intros e es. unfold zinb. rewrite existsb_exists. split.
  - intros (x & Hx & E). apply Z.eqb_eq in E. subst x. exact Hx.
  - intros H. exists e. split; [exact H | apply Z.eqb_refl].
Qed.

Lemma zinb_false : forall e es, zinb e es = false -> ~ In e es.
Proof. intros e es H Hin. apply zinb_In in Hin. rewrite Hin in H. discriminate H. Qed.

(** Every errno these lists hold. *)
Definition errs_small : list Z :=
  [ENOMEM; EACCES; ELOOP; ENOENT; ENAMETOOLONG; EMFILE; ENFILE; ENOTDIR; EISDIR; EEXIST; ETXTBSY; EROFS;
   EOVERFLOW; EPERM].

Lemma errs_small_range : forall e, In e errs_small -> 1 <= e <= 4095.
Proof.
  intros e He. cbv [errs_small] in He.
  repeat (destruct He as [<- | He]; [first [ cbv; split; intro Hc; discriminate Hc | vm_compute; lia ] |]).
  destruct He.
Qed.

Ltac small_tac :=
  repeat match goal with
  | H : In _ (_ ++ _) |- _ => apply in_app_iff in H; destruct H as [H|H]
  | H : In _ [] |- _ => destruct H
  | H : In _ (_ :: _) |- _ => destruct H as [<-|H]
  | H : In _ openat_errnos |- _ => cbv [openat_errnos] in H
  | H : In _ unlinkat_errnos |- _ => cbv [unlinkat_errnos] in H
  | H : In _ unlink_before_type_errnos |- _ => cbv [unlink_before_type_errnos] in H
  | H : In _ unlink_before_slashes_errnos |- _ => cbv [unlink_before_slashes_errnos] in H
  | H : In _ write_errnos |- _ => cbv [write_errnos] in H
  | H : In _ (if ?b then _ else _) |- _ => destruct b
  end;
  apply zinb_In; vm_compute; reflexivity.

Lemma walk_small : forall lk w e, In e (walk_errnos lk w) -> In e errs_small.
Proof.
  intros lk w e H. unfold walk_errnos in H.
  (* mgz-ag1 (lps 7706b902): Fs.wr_followed (bool) became Fs.wr_follows (nat); walk_errnos tests
     [Nat.leb eloop_follows (Fs.wr_follows w)], which small_tac's [if] case splits *)
  destruct lk; destruct (Fs.wr_res w); destruct (Fs.wr_long w);
    cbn [orb] in H; small_tac.
Qed.

Lemma rd_arm_small : forall r e, In e (rd_arm_errs r) -> In e errs_small.
Proof.
  intros r e H. destruct r as [k ent| | | | | |]; [destruct ent|..]; cbn [rd_arm_errs] in H; small_tac.
Qed.

Lemma cr_arm_small : forall fds excl r e, In e (cr_arm_errs fds excl r) -> In e errs_small.
Proof.
  intros fds excl r e H. destruct r as [k ent| | | | | |]; [destruct excl; [|destruct ent]|..];
    cbn [cr_arm_errs] in H; small_tac.
Qed.

Lemma ul_arm_small : forall r lk ts e, In e (ul_arm_errs r lk ts) -> In e errs_small.
Proof.
  intros r lk ts e H. destruct r as [k ent| | | | | |]; [destruct ent|..]; destruct lk; destruct ts;
    cbn [ul_arm_errs unlink_nonnorm_errno] in H; small_tac.
Qed.

Lemma node_errs_small : forall fds fs cwd n e, In e (node_errs_c fds fs cwd n) -> In e errs_small.
Proof.
  intros fds fs cwd n e H. destruct n; cbn [node_errs_c] in H; try (destruct H; fail).
  - destruct (path_max <=? length path)%nat; [small_tac|].
    destruct path as [|b q]; [small_tac|].
    unfold open_errs_c, oarm_errs in H. apply in_app_iff in H as [H|H]; [exact (walk_small _ _ _ H)|].
    exact (rd_arm_small _ _ H).
  - unfold open_errs_c, oarm_errs in H. apply in_app_iff in H as [H|H]; [exact (walk_small _ _ _ H)|].
    destruct (Z.eqb (Z.ldiff fl open_ignored_flags) 0); [exact (rd_arm_small _ _ H) | exact (cr_arm_small _ _ _ _ H)].
  - destruct rmdir; [destruct H|]. unfold unlink_errs_c in H. apply in_app_iff in H as [H|H]; [exact (walk_small _ _ _ H)|].
    destruct (Fs.resolve_parent fs cwd path) as [[r lk] ts]. exact (ul_arm_small _ _ _ _ H).
Qed.

Lemma node_errs_range : forall fds fs cwd n e, In e (node_errs_c fds fs cwd n) -> 1 <= e <= 4095.
Proof. intros fds fs cwd n e H. exact (errs_small_range e (node_errs_small fds fs cwd n e H)). Qed.

Lemma fs_inj_small : forall n e, In e (fs_inj n) -> In e errs_small.
Proof. intros n e H. destruct n; cbn [fs_inj fs_node_errnos] in H; small_tac. Qed.

Lemma fs_inj_range : forall n e, In e (fs_inj n) -> 1 <= e <= 4095.
Proof. intros n e H. exact (errs_small_range e (fs_inj_small n e H)). Qed.

Lemma fs_node_errnos_file : forall n, file_nodeb n = true -> fs_node_errnos n = Some (fs_inj n).
Proof. intros n H. destruct n; first [reflexivity | discriminate H]. Qed.

(** [ret_in_errnos] of an errno, on lists of errnos. *)
Lemma ret_in_small : forall es e, (forall x, In x es -> 1 <= x <= 4095) -> 1 <= e <= 4095 ->
  ret_in_errnos es (errno_ret e) = true -> In e es.
Proof.
  intros es e Hes He H. unfold ret_in_errnos in H. apply existsb_exists in H as (x & Hx & Ex).
  unfold bv_eqb in Ex. apply Z.eqb_eq in Ex.
  rewrite (errno_ret_unsigned e He), (errno_ret_unsigned x (Hes x Hx)) in Ex.
  assert (e = x) as -> by lia. exact Hx.
Qed.

Lemma ret_in_sub : forall l1 l2 r, (forall x, In x l1 -> In x l2) ->
  ret_in_errnos l2 r = false -> ret_in_errnos l1 r = false.
Proof.
  intros l1 l2 r Hs H. unfold ret_in_errnos in *. apply Bool.not_true_iff_false. intros H1.
  apply existsb_exists in H1 as (x & Hx & Ex). apply Bool.not_true_iff_false in H. apply H.
  apply existsb_exists. exists x. split; [exact (Hs x Hx) | exact Ex].
Qed.

(** The lowest free descriptor and the 0 of an unlink are none of these errnos. *)
Lemma alloc_fd_not_small : forall fds, ret_in_errnos errs_small (alloc_fd fds) = false.
Proof. intros fds. apply small_not_in_errnos; [exact errs_small_range | apply LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Fs.Open.alloc_fd_le]. Qed.

Lemma fd_free_c_none : forall fds, fd_lookup fds (alloc_fd fds) = None -> fd_free_c fds = true.
Proof. intros fds H. unfold fd_free_c. rewrite H. reflexivity. Qed.

Lemma fd_free_c_lookup : forall fds, fd_free_c fds = true -> fd_lookup fds (alloc_fd fds) = None.
Proof. intros fds H. unfold fd_free_c in H. destruct (fd_lookup fds (alloc_fd fds)); [discriminate H | reflexivity]. Qed.

Lemma zero_not_small : ret_in_errnos errs_small (Z_to_bv 64 0) = false.
Proof. apply small_not_in_errnos; [exact errs_small_range|]. vm_compute. discriminate. Qed.

Lemma ret_not_small_not_inj : forall n r, ret_in_errnos errs_small r = false -> ret_in_errnos (fs_inj n) r = false.
Proof. intros n r H. apply (ret_in_sub _ errs_small); [exact (fs_inj_small n) | exact H]. Qed.

(* --- the read-word arm --- *)

Lemma rd_arm_sound : forall mo r e, In e (rd_arm_errs r) -> resolved_rel mo r (efferr e) mo.
Proof.
  intros mo r e H. destruct r as [k ent| | | | | |]; [destruct ent as [i| |d|b]; [| |destruct d|]|..];
    cbn [rd_arm_errs resolved_rel] in *;
    first [ (left; exists e; split; [exact H | split; reflexivity])
          | (destruct H as [<- | []]; split; reflexivity)
          | destruct H ].
Qed.

Lemma rd_arm_cases : forall mo r rsp mo', resolved_rel mo r rsp mo' ->
  (exists e, In e (rd_arm_errs r) /\ rsp = efferr e /\ mo' = mo)
  \/ (rd_arm_ok (m_fds mo) r = true /\ ret_in_errnos errs_small (eff_ret rsp) = false).
Proof.
  intros mo r rsp mo' H. destruct r as [k ent| | | | | |]; [destruct ent as [i| |d|b]; [| |destruct d|]|..];
    cbn [rd_arm_errs rd_arm_ok resolved_rel] in *;
    first [ (destruct H as [(e & He & -> & ->) | (Hlk & -> & ->)];
             [ left; exists e; split; [exact He | split; reflexivity]
             | right; split; [exact (fd_free_c_none _ Hlk) | rewrite eff_ret_mkEffect; apply alloc_fd_not_small ] ])
          | (destruct H as [-> ->]; left; eexists; split; [left; reflexivity | split; reflexivity])
          | contradiction ].
Qed.

Lemma rd_arm_ok_sound : forall mo r, rd_arm_ok (m_fds mo) r = true ->
  exists rsp mo', resolved_rel mo r rsp mo' /\ ret_in_errnos errs_small (eff_ret rsp) = false.
Proof.
  intros mo r H. destruct r as [k ent| | | | | |]; [destruct ent as [i| |d|b]; [| |destruct d|]|..];
    cbn [rd_arm_ok resolved_rel] in *; try discriminate H;
    (do 2 eexists; split; [right; split; [exact (fd_free_c_lookup _ H) | split; reflexivity]
                          | rewrite eff_ret_mkEffect; apply alloc_fd_not_small]).
Qed.

(* --- the write-create arm --- *)

Lemma cr_arm_sound : forall mo app excl r e, In e (cr_arm_errs (m_fds mo) excl r) ->
  create_arm_rel app excl mo r (efferr e) mo.
Proof.
  intros mo app excl r e H. destruct r as [k ent| | | | | |]; cbn [cr_arm_errs create_arm_rel] in *.
  - destruct excl; cbv beta iota in H |- *; [destruct H as [<- | []]; split; reflexivity|].
    destruct ent as [i| |d|b]; cbv beta iota in H |- *.
    + unfold txt_rel. apply in_app_iff in H as [H|H].
      * left. destruct (ino_write_held (m_fds mo) i); [destruct H|]. destruct H as [<- | []].
        split; [reflexivity | split; reflexivity].
      * right. destruct app; cbv beta iota; unfold wr_ok_rel; left; exists e; (split; [exact H | split; reflexivity]).
    + destruct H as [<- | []]; split; reflexivity.
    + destruct d; cbv beta iota; left; exists e; (split; [exact H | split; reflexivity]).
    + destruct H as [<- | []]; split; reflexivity.
  - cbv zeta. unfold wr_ok_rel. left. exists e. split; [exact H | split; reflexivity].
  - destruct H as [<- | []]; split; reflexivity.
  - destruct H as [<- | []]; split; reflexivity.
  - destruct H as [<- | []]; split; reflexivity.
  - destruct H.
  - destruct H as [<- | []]; split; reflexivity.
Qed.

Lemma wr_ok_cases : forall mo fs' ent rsp mo', wr_ok_rel mo fs' ent rsp mo' ->
  (exists e, In e openat_errnos /\ rsp = efferr e /\ mo' = mo)
  \/ (fd_free_c (m_fds mo) = true /\ ret_in_errnos errs_small (eff_ret rsp) = false).
Proof.
  intros mo fs' ent rsp mo' [(e & He & -> & ->) | (Hlk & -> & ->)].
  - left. exists e. split; [exact He | split; reflexivity].
  - right. split; [exact (fd_free_c_none _ Hlk) | rewrite eff_ret_mkEffect; apply alloc_fd_not_small].
Qed.

Lemma cr_arm_cases : forall mo app excl r rsp mo', create_arm_rel app excl mo r rsp mo' ->
  (exists e, In e (cr_arm_errs (m_fds mo) excl r) /\ rsp = efferr e /\ mo' = mo)
  \/ (cr_arm_ok (m_fds mo) excl r = true /\ ret_in_errnos errs_small (eff_ret rsp) = false).
Proof.
  intros mo app excl r rsp mo' H. destruct r as [k ent| | | | | |]; cbn [cr_arm_errs cr_arm_ok create_arm_rel] in *.
  - destruct excl; cbv beta iota in H |- *.
    { destruct H as [-> ->]. left. eexists. split; [left; reflexivity | split; reflexivity]. }
    destruct ent as [i| |d|b]; cbv beta iota in H |- *.
    + unfold txt_rel in H. destruct H as [(Hw & -> & ->) | H].
      * left. exists ETXTBSY. rewrite Hw. split; [left; reflexivity | split; reflexivity].
      * destruct app; cbv beta iota in H;
          (destruct (wr_ok_cases _ _ _ _ _ H) as [(e & He & -> & ->) | (Hf & Hn)];
           [ left; exists e; split; [apply in_app_iff; right; exact He | split; reflexivity]
           | right; split; [exact Hf | exact Hn] ]).
    + destruct H as [-> ->]. left. eexists. split; [left; reflexivity | split; reflexivity].
    + destruct d; cbv beta iota in H;
        (destruct H as [(e & He & -> & ->) | (Hlk & -> & ->)];
         [ left; exists e; split; [exact He | split; reflexivity]
         | right; split; [exact (fd_free_c_none _ Hlk) | rewrite eff_ret_mkEffect; apply alloc_fd_not_small] ]).
    + destruct H as [-> ->]. left. eexists. split; [left; reflexivity | split; reflexivity].
  - cbv zeta in H.
    destruct (wr_ok_cases _ _ _ _ _ H) as [(e & He & -> & ->) | (Hf & Hn)].
    + left. exists e. split; [exact He | split; reflexivity].
    + right. split; [exact Hf | exact Hn].
  - destruct H as [-> ->]. left. eexists. split; [left; reflexivity | split; reflexivity].
  - destruct H as [-> ->]. left. eexists. split; [left; reflexivity | split; reflexivity].
  - destruct H as [-> ->]. left. eexists. split; [left; reflexivity | split; reflexivity].
  - contradiction.
  - destruct H as [-> ->]. left. eexists. split; [left; reflexivity | split; reflexivity].
Qed.

Lemma cr_arm_ok_sound : forall mo app excl r, cr_arm_ok (m_fds mo) excl r = true ->
  exists rsp mo', create_arm_rel app excl mo r rsp mo' /\ ret_in_errnos errs_small (eff_ret rsp) = false.
Proof.
  intros mo app excl r H. destruct r as [k ent| | | | | |]; cbn [cr_arm_ok create_arm_rel] in *; try discriminate H.
  - destruct excl; cbv beta iota in H |- *; [destruct ent; discriminate H|].
    destruct ent as [i| |d|b]; cbv beta iota in H |- *; cbn [negb andb] in H; try discriminate H;
      pose proof (fd_free_c_lookup _ H) as Hlk.
    + destruct app; cbv beta iota; do 2 eexists;
        (split; [unfold txt_rel, wr_ok_rel; right; right; split; [exact Hlk | split; reflexivity]|]);
        rewrite eff_ret_mkEffect; apply alloc_fd_not_small.
    + destruct d; cbv beta iota; do 2 eexists;
        (split; [right; split; [exact Hlk | split; reflexivity] | rewrite eff_ret_mkEffect; apply alloc_fd_not_small]).
  - pose proof (fd_free_c_lookup _ H) as Hlk. cbv zeta. do 2 eexists.
    split; [unfold wr_ok_rel; right; split; [exact Hlk | split; reflexivity]|].
    rewrite eff_ret_mkEffect. apply alloc_fd_not_small.
Qed.

(* --- the unlink arm --- *)

Lemma ul_arm_sound : forall mo r lk ts e, In e (ul_arm_errs r lk ts) -> unlink_arm_rel mo r lk ts (efferr e) mo.
Proof.
  intros mo r lk ts e H. destruct r as [k ent| | | | | |]; [destruct ent|..]; destruct lk; destruct ts;
    cbn [ul_arm_errs unlink_arm_rel unlink_nonnorm_errno] in *;
    first [ (destruct H; fail)
          | (destruct H as [<- | []]; split; reflexivity)
          | (apply in_app_iff in H as [H | [<- | []]];
             [ left; exists e; split; [exact H | split; reflexivity]
             | right; split; reflexivity ])
          | (left; exists e; split; [exact H | split; reflexivity]) ].
Qed.

Lemma ul_arm_cases : forall mo r lk ts rsp mo', unlink_arm_rel mo r lk ts rsp mo' ->
  (exists e, In e (ul_arm_errs r lk ts) /\ rsp = efferr e /\ mo' = mo)
  \/ (ul_arm_ok r lk ts = true /\ ret_in_errnos errs_small (eff_ret rsp) = false).
Proof.
  intros mo r lk ts rsp mo' H. destruct r as [k ent| | | | | |]; [destruct ent|..]; destruct lk; destruct ts;
    cbn [ul_arm_errs ul_arm_ok unlink_arm_rel unlink_nonnorm_errno negb] in *;
    first [ contradiction
          | (destruct H as [-> ->]; left; eexists; split; [left; reflexivity | split; reflexivity])
          | (destruct H as [(e & He & -> & ->) | (-> & ->)];
             [ left; exists e; split; [apply in_app_iff; left; exact He | split; reflexivity]
             | left; eexists; split; [apply in_app_iff; right; left; reflexivity | split; reflexivity] ])
          | (destruct H as [(e & He & -> & ->) | (-> & ->)];
             [ left; exists e; split; [exact He | split; reflexivity]
             | right; split; [reflexivity | rewrite eff_ret_mkEffect; apply zero_not_small] ]) ].
Qed.

Lemma ul_arm_ok_sound : forall mo r lk ts, ul_arm_ok r lk ts = true ->
  exists rsp mo', unlink_arm_rel mo r lk ts rsp mo' /\ ret_in_errnos errs_small (eff_ret rsp) = false.
Proof.
  intros mo r lk ts H. destruct r as [k ent| | | | | |]; [destruct ent|..]; destruct lk; destruct ts;
    cbn [ul_arm_ok unlink_arm_rel unlink_nonnorm_errno negb] in *; try discriminate H;
    (do 2 eexists; split; [right; split; reflexivity|]);
    rewrite eff_ret_mkEffect; apply zero_not_small.
Qed.

(* --- the nodes --- *)

(** Every errno of [node_errs_c] is an answer of the node, the model and the events unchanged. *)
Lemma node_errs_sound : forall n mo e, file_nodeb n = true ->
  In e (node_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) n) -> nstep n mo (efferr e) mo [].
Proof.
  intros n mo e Hf H. destruct n; try discriminate Hf; cbn [node_errs_c] in H; cbn [nstep].
  - split; [reflexivity|]. unfold orel0x.
    destruct (path_max <=? length path)%nat.
    { destruct H as [<- | [<- | []]]; split; [left | | right |]; reflexivity. }
    destruct path as [|b q].
    { destruct H as [<- | [<- | []]]; split; [left | | right |]; reflexivity. }
    unfold open_errs_c, oarm_errs in H. apply in_app_iff in H as [H|H].
    + left. exists e. split; [exact H | split; reflexivity].
    + right. unfold oarm_rel. cbn [Z.eqb] in H |- *. exact (rd_arm_sound mo _ e H).
  - cbn [wcreate_res]. split; [reflexivity|].
    unfold open_errs_c, oarm_errs in H. apply in_app_iff in H as [H|H].
    + left. exists e. split; [exact H | split; reflexivity].
    + right. unfold oarm_rel. destruct (Z.eqb (Z.ldiff fl open_ignored_flags) 0).
      * exact (rd_arm_sound mo _ e H).
      * exact (cr_arm_sound mo _ _ _ e H).
  - destruct rmdir; [destruct H|]. cbn [unlink_res]. split; [reflexivity|].
    unfold unlink_errs_c in H. apply in_app_iff in H as [H|H].
    + left. exists e. split; [exact H | split; reflexivity].
    + right. unfold ures_of. destruct (Fs.resolve_parent (m_fs mo) (m_cwd mo) path) as [[r lk] ts].
      exact (ul_arm_sound mo r lk ts e H).
Qed.

(** Every answer of a file node is an errno of [node_errs_c], the model and the events unchanged, or an answer that is
    no injected errno while [node_ok_c] holds. *)
Lemma node_cases : forall n mo rsp mo' evs, file_nodeb n = true -> nstep n mo rsp mo' evs ->
  (exists e, In e (node_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) n) /\ rsp = efferr e /\ mo' = mo /\ evs = [])
  \/ (node_ok_c (m_fds mo) (m_fs mo) (m_cwd mo) n = true /\ ret_in_errnos errs_small (eff_ret rsp) = false).
Proof.
  intros n mo rsp mo' evs Hf H. destruct n; try discriminate Hf; cbn [node_errs_c node_ok_c fs_inj fs_node_errnos].
  - cbn [nstep] in H. destruct H as [-> H]. unfold orel0x in H.
    destruct (path_max <=? length path)%nat.
    { destruct H as [[-> | ->] ->]; left; eexists; (split; [|split; [reflexivity | split; reflexivity]]);
        [left | right; left]; reflexivity. }
    destruct path as [|b q].
    { destruct H as [[-> | ->] ->]; left; eexists; (split; [|split; [reflexivity | split; reflexivity]]);
        [left | right; left]; reflexivity. }
    unfold open_errs_c, open_ok_c, oarm_errs, oarm_ok. cbn [Z.eqb].
    destruct H as [(e & He & -> & ->) | H].
    + left. exists e. split; [apply in_app_iff; left; exact He | split; [reflexivity | split; reflexivity]].
    + unfold oarm_rel in H. cbn [Z.eqb] in H.
      destruct (rd_arm_cases _ _ _ _ H) as [(e & He & -> & ->) | Hok].
      * left. exists e. split; [apply in_app_iff; right; exact He | split; [reflexivity | split; reflexivity]].
      * right. exact Hok.
  - cbn [nstep wcreate_res] in H. destruct H as [-> H].
    unfold open_errs_c, open_ok_c, oarm_errs, oarm_ok.
    destruct H as [(e & He & -> & ->) | H].
    + left. exists e. split; [apply in_app_iff; left; exact He | split; [reflexivity | split; reflexivity]].
    + unfold oarm_rel in H. destruct (Z.eqb (Z.ldiff fl open_ignored_flags) 0).
      * destruct (rd_arm_cases _ _ _ _ H) as [(e & He & -> & ->) | Hok].
        -- left. exists e. split; [apply in_app_iff; right; exact He | split; [reflexivity | split; reflexivity]].
        -- right. exact Hok.
      * destruct (cr_arm_cases _ _ _ _ _ _ H) as [(e & He & -> & ->) | Hok].
        -- left. exists e. split; [apply in_app_iff; right; exact He | split; [reflexivity | split; reflexivity]].
        -- right. exact Hok.
  - destruct rmdir; cbn [nstep unlink_res] in H; [contradiction|]. destruct H as [-> H].
    unfold unlink_errs_c, unlink_ok_c. unfold urel, ures_of in H.
    destruct H as [(e & He & -> & ->) | H].
    + left. exists e. split; [apply in_app_iff; left; exact He | split; [reflexivity | split; reflexivity]].
    + destruct (Fs.resolve_parent (m_fs mo) (m_cwd mo) path) as [[r lk] ts].
      destruct (ul_arm_cases _ _ _ _ _ _ H) as [(e & He & -> & ->) | Hok].
      * left. exists e. split; [apply in_app_iff; right; exact He | split; [reflexivity | split; reflexivity]].
      * right. exact Hok.
Qed.

(** Where [node_ok_c] holds, the node has an answer that is no injected errno. *)
Lemma node_ok_sound : forall n mo, node_ok_c (m_fds mo) (m_fs mo) (m_cwd mo) n = true ->
  exists rsp mo' evs, nstep n mo rsp mo' evs /\ ret_in_errnos errs_small (eff_ret rsp) = false.
Proof.
  intros n mo H. destruct n; cbn [node_ok_c] in H; try discriminate H; cbn [fs_inj fs_node_errnos].
  - destruct (path_max <=? length path)%nat eqn:El; [discriminate H|].
    destruct path as [|b q]; [discriminate H|].
    unfold open_ok_c, oarm_ok in H. cbn [Z.eqb] in H.
    destruct (rd_arm_ok_sound mo _ H) as (rsp & mo' & Hr & Hn). exists rsp, mo', []. split; [|exact Hn].
    cbn [nstep]. split; [reflexivity|]. unfold orel0x. rewrite El. right. unfold oarm_rel. exact Hr.
  - unfold open_ok_c, oarm_ok in H.
    assert (Hx : exists rsp mo', oarm_rel (Z.ldiff fl open_ignored_flags) mo
                                   (ores_of (Z.ldiff fl open_ignored_flags) mo path) rsp mo'
                                 /\ ret_in_errnos errs_small (eff_ret rsp) = false).
    { unfold oarm_rel, ores_of. destruct (Z.eqb (Z.ldiff fl open_ignored_flags) 0).
      - exact (rd_arm_ok_sound mo _ H).
      - exact (cr_arm_ok_sound mo _ _ _ H). }
    destruct Hx as (rsp & mo' & Hr & Hn). exists rsp, mo', []. split; [|exact Hn].
    cbn [nstep wcreate_res]. split; [reflexivity|]. right. exact Hr.
  - destruct rmdir; [discriminate H|]. unfold unlink_ok_c in H.
    assert (Hx : exists rsp mo', urel path mo rsp mo' /\ ret_in_errnos errs_small (eff_ret rsp) = false).
    { unfold urel, ures_of. destruct (Fs.resolve_parent (m_fs mo) (m_cwd mo) path) as [[r lk] ts].
      destruct (ul_arm_ok_sound mo r lk ts H) as (rsp & mo' & Hr & Hn). exists rsp, mo'. split; [right; exact Hr | exact Hn]. }
    destruct Hx as (rsp & mo' & Hr & Hn). exists rsp, mo', []. split; [|exact Hn].
    cbn [nstep unlink_res]. split; [reflexivity | exact Hr].
Qed.

(** A refusable node is a file node. *)
Lemma refusable_file : forall n mo, fs_refusable n mo = true -> file_nodeb n = true.
Proof. intros n mo H. destruct n; first [reflexivity | (exfalso; cbv in H; discriminate H)]. Qed.

(* --- the principal answer and the refusals --- *)

Lemma fs_errs_sub : forall fds fs cwd n e, In e (fs_errs_c fds fs cwd n) -> In e (node_errs_c fds fs cwd n).
Proof.
  intros fds fs cwd n e H. unfold fs_errs_c in H.
  destruct (prin_c fds fs cwd n); [exact H | apply filter_In in H; exact (proj1 H) | exact H].
Qed.

Lemma fs_errs_of : forall fds fs cwd n e, In e (node_errs_c fds fs cwd n) -> prin_c fds fs cwd n <> PrErr e ->
  In e (fs_errs_c fds fs cwd n).
Proof.
  intros fds fs cwd n e H Hp. unfold fs_errs_c. destruct (prin_c fds fs cwd n) as [|p|]; [exact H| |exact H].
  apply filter_In. split; [exact H|]. apply negb_true_iff. apply Z.eqb_neq. intros ->. apply Hp. reflexivity.
Qed.

Lemma prin_not_in : forall fds fs cwd n p, prin_c fds fs cwd n = PrErr p -> ~ In p (fs_errs_c fds fs cwd n).
Proof.
  intros fds fs cwd n p Hp H. unfold fs_errs_c in H. rewrite Hp in H. apply filter_In in H as [_ H].
  rewrite Z.eqb_refl in H. discriminate H.
Qed.

Lemma prin_ok_facts : forall fds fs cwd n, prin_c fds fs cwd n = PrOk -> node_ok_c fds fs cwd n = true.
Proof.
  intros fds fs cwd n H. unfold prin_c in H. destruct (node_ok_c fds fs cwd n); [reflexivity|].
  revert H. generalize (node_errs_c fds fs cwd n) as L. intros L H.
  destruct (List.find (fun e => negb (zinb e (fs_inj n))) L); [discriminate H|].
  destruct L; discriminate H.
Qed.

Lemma prin_err_facts : forall fds fs cwd n p, prin_c fds fs cwd n = PrErr p ->
  node_ok_c fds fs cwd n = false /\ In p (node_errs_c fds fs cwd n) /\
  (zinb p (fs_inj n) = true -> forall e, In e (node_errs_c fds fs cwd n) -> zinb e (fs_inj n) = true).
Proof.
  intros fds fs cwd n p H. unfold prin_c in H. destruct (node_ok_c fds fs cwd n); [discriminate H|].
  split; [reflexivity|]. revert H. generalize (node_errs_c fds fs cwd n) as L. intros L H.
  destruct (List.find (fun e => negb (zinb e (fs_inj n))) L) eqn:Ef.
  - injection H as <-. apply List.find_some in Ef as [Hin Hz]. split; [exact Hin|].
    intros Hp. apply negb_true_iff in Hz. rewrite Hz in Hp. discriminate Hp.
  - assert (Hall : forall e, In e L -> zinb e (fs_inj n) = true).
    { intros e He. pose proof (List.find_none _ _ Ef e He) as Hn. cbv beta in Hn. apply negb_false_iff in Hn.
      exact Hn. }
    destruct L as [|e0 es]; [discriminate H|]. injection H as <-.
    split; [left; reflexivity|]. intros _. exact Hall.
Qed.

Lemma prin_none_facts : forall fds fs cwd n, prin_c fds fs cwd n = PrNone ->
  node_ok_c fds fs cwd n = false /\ node_errs_c fds fs cwd n = [].
Proof.
  intros fds fs cwd n H. unfold prin_c in H. destruct (node_ok_c fds fs cwd n); [discriminate H|].
  split; [reflexivity|]. revert H. generalize (node_errs_c fds fs cwd n) as L. intros L H.
  destruct (List.find (fun e => negb (zinb e (fs_inj n))) L); [discriminate H|].
  destruct L; [reflexivity | discriminate H].
Qed.

Lemma fs_errs_at_node : forall n mo e, In e (fs_errs_at n mo) ->
  In e (node_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) n).
Proof. intros n mo e H. exact (fs_errs_sub _ _ _ _ _ H). Qed.

Lemma fs_errs_at_range : forall n mo e, In e (fs_errs_at n mo) -> 1 <= e <= 4095.
Proof. intros n mo e H. exact (node_errs_range _ _ _ _ _ (fs_errs_at_node n mo e H)). Qed.

Lemma ret_not_small_not_errs : forall n mo r, ret_in_errnos errs_small r = false ->
  ret_in_errnos (fs_errs_at n mo) r = false.
Proof.
  intros n mo r H. apply (ret_in_sub _ errs_small); [| exact H].
  intros x Hx. exact (node_errs_small _ _ _ _ _ (fs_errs_at_node n mo x Hx)).
Qed.

(** A refusal makes the node refusable, and is refused. *)
Lemma refusable_of_in : forall n mo e, In e (fs_errs_at n mo) -> fs_refusable n mo = true.
Proof.
  intros n mo e H. unfold fs_refusable, fs_refusable_c. unfold fs_errs_at in H.
  destruct (fs_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) n); [destruct H | reflexivity].
Qed.

Lemma refused_of_in : forall n mo e, In e (fs_errs_at n mo) -> refused n mo (efferr e) = true.
Proof.
  intros n mo e H. unfold refused. rewrite (refusable_of_in n mo e H). cbn [andb].
  unfold efferr, eff0. rewrite eff_ret_mkEffect. apply errno_in_errnos. exact H.
Qed.

(** An errno of the node that is not a refusal is the principal answer. *)
Lemma prin_of_not_in : forall n mo e, In e (node_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) n) ->
  ~ In e (fs_errs_at n mo) -> prin_c (m_fds mo) (m_fs mo) (m_cwd mo) n = PrErr e.
Proof.
  intros n mo e He Hn. destruct (prin_c (m_fds mo) (m_fs mo) (m_cwd mo) n) as [|p|] eqn:Ep.
  - exfalso. apply Hn. apply fs_errs_of; [exact He | rewrite Ep; discriminate].
  - destruct (Z.eq_dec e p) as [-> | Hne]; [reflexivity|]. exfalso. apply Hn.
    apply fs_errs_of; [exact He | rewrite Ep; intros Hc; injection Hc as Hc; exact (Hne (eq_sym Hc))].
  - exfalso. apply Hn. apply fs_errs_of; [exact He | rewrite Ep; discriminate].
Qed.

Theorem nstep_mf_iff : forall n mo rsp mo' evs,
  nstep n mo rsp mo' evs <->
  nstep_fo n mo rsp mo' evs \/ (fs_refusable n mo = true /\ refusal (fs_errs_at n mo) mo rsp mo' evs).
Proof.
  intros n mo rsp mo' evs. destruct (file_nodeb n) eqn:Hf.
  - pose proof (fs_node_errnos_file n Hf) as Hes. split.
    + intros Hst. destruct (ret_in_errnos (fs_inj n) (eff_ret rsp)) eqn:Ei.
      2: { left. split; [exact Hst|]. intros Hsp. unfold fs_spurious in Hsp. rewrite Hes in Hsp.
           destruct Hsp as [Ht _]. rewrite Ht in Ei. discriminate Ei. }
      destruct (node_cases n mo rsp mo' evs Hf Hst) as [(e & He & -> & -> & ->) | (_ & Eo)];
        [| rewrite (ret_not_small_not_inj n _ Eo) in Ei; discriminate Ei].
      destruct (zinb e (fs_errs_at n mo)) eqn:Ez.
      * apply zinb_In in Ez. right. split; [exact (refusable_of_in n mo e Ez)|].
        exists e. split; [exact Ez | repeat split].
      * left. split; [exact Hst|]. intros Hsp. unfold fs_spurious in Hsp. rewrite Hes in Hsp.
        destruct Hsp as (_ & rsp2 & mo2 & evs2 & H2 & E2).
        pose proof (prin_of_not_in n mo e He (zinb_false _ _ Ez)) as Hp.
        destruct (prin_err_facts _ _ _ _ _ Hp) as (Hok & _ & Hall).
        assert (Hei : zinb e (fs_inj n) = true).
        { apply zinb_In. exact (ret_in_small _ _ (fs_inj_range n) (node_errs_range _ _ _ _ _ He) Ei). }
        destruct (node_cases n mo rsp2 mo2 evs2 Hf H2) as [(e2 & He2 & -> & _ & _) | (Ho & _)].
        -- pose proof (Hall Hei e2 He2) as Hz2. apply zinb_In in Hz2.
           unfold efferr, eff0 in E2. rewrite eff_ret_mkEffect in E2.
           rewrite (errno_in_errnos _ _ Hz2) in E2. discriminate E2.
        -- rewrite Ho in Hok. discriminate Hok.
    + intros [Hfo | (_ & e & He & -> & -> & ->)]; [exact (nstep_fo_sub _ _ _ _ _ Hfo)|].
      exact (node_errs_sound n mo e Hf (fs_errs_at_node n mo e He)).
  - assert (Hr : fs_refusable n mo = false).
    { destruct (fs_refusable n mo) eqn:E; [|reflexivity]. rewrite (refusable_file n mo E) in Hf. discriminate Hf. }
    rewrite Hr.
    assert (Hfo : nstep n mo rsp mo' evs <-> nstep_fo n mo rsp mo' evs).
    { destruct n; try discriminate Hf;
        try (match goal with
             | |- nstep ?n0 _ _ _ _ <-> _ =>
                 let Hp := fresh "Hp" in pose proof (nstep_fo_plain n0 mo rsp mo' evs eq_refl) as Hp; tauto
             end).
      + (* NWriteF (gz-ab move297, model c0dd863a): one answer, so no spurious refusal *)
        unfold nstep_fo, fs_spurious. cbn [fs_node_errnos]. split.
        * intros H. split; [exact H|]. intros (Hr2 & rsp2 & mo2 & evs2 & H2 & Hr3).
          rewrite (mf_writef_det _ _ _ _ _ _ _ _ _ H H2) in Hr2. congruence.
        * intros [H _]. exact H.
      + (* NWriteR (gz-ab move297, model c0dd863a): one answer, as NWriteF *)
        unfold nstep_fo, fs_spurious. cbn [fs_node_errnos]. split.
        * intros H. split; [exact H|]. intros (Hr2 & rsp2 & mo2 & evs2 & H2 & Hr3).
          rewrite (mf_writer_det _ _ _ _ _ _ _ _ _ H H2) in Hr2. congruence.
        * intros [H _]. exact H. }
    split.
    + intros H. left. apply Hfo. exact H.
    + intros [H | [Hc _]]; [apply Hfo; exact H | discriminate Hc].
Qed.

Lemma refusal_refused : forall n mo rsp mo' evs,
  fs_refusable n mo = true -> refusal (fs_errs_at n mo) mo rsp mo' evs -> refused n mo rsp = true.
Proof. intros n mo rsp mo' evs _ (e & He & -> & _ & _). exact (refused_of_in n mo e He). Qed.

Theorem refused_refusal : forall n mo rsp mo' evs,
  nstep n mo rsp mo' evs -> refused n mo rsp = true -> refusal (fs_errs_at n mo) mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs Hst Hd. unfold refused in Hd. apply andb_prop in Hd as [Hr He].
  destruct (node_cases n mo rsp mo' evs (refusable_file n mo Hr) Hst) as [(e & He2 & -> & -> & ->) | (_ & Eo)].
  - exists e. split; [| repeat split].
    exact (ret_in_small _ _ (fs_errs_at_range n mo) (node_errs_range _ _ _ _ _ He2) He).
  - rewrite (ret_not_small_not_errs n mo _ Eo) in He. discriminate He.
Qed.

Theorem unrefused_fo : forall n mo rsp mo' evs,
  nstep n mo rsp mo' evs -> refused n mo rsp = false -> nstep_fo n mo rsp mo' evs.
Proof.
  intros n mo rsp mo' evs Hst Hd. apply nstep_mf_iff in Hst as [Hfo | [Hr Hrf]]; [exact Hfo|].
  rewrite (refusal_refused _ _ _ _ _ Hr Hrf) in Hd. discriminate Hd.
Qed.

(**          e1: an unrefused step takes the principal answer: the answer that is no errno, or the principal errno
    (the model and the events unchanged). *)
Lemma unrefused_cases : forall n mo rsp mo' evs, file_nodeb n = true -> nstep n mo rsp mo' evs ->
  refused n mo rsp = false ->
  (prin_c (m_fds mo) (m_fs mo) (m_cwd mo) n = PrOk /\ ret_in_errnos errs_small (eff_ret rsp) = false)
  \/ (exists p, prin_c (m_fds mo) (m_fs mo) (m_cwd mo) n = PrErr p /\ rsp = efferr p /\ mo' = mo /\ evs = []).
Proof.
  intros n mo rsp mo' evs Hf Hst Hd.
  destruct (node_cases n mo rsp mo' evs Hf Hst) as [(e & He & -> & -> & ->) | (Ho & Eo)].
  - right. exists e. split; [| repeat split]. apply (prin_of_not_in n mo e He). intros Hin.
    rewrite (refused_of_in n mo e Hin) in Hd. discriminate Hd.
  - left. split; [| exact Eo].
    destruct (prin_c (m_fds mo) (m_fs mo) (m_cwd mo) n) as [|p|] eqn:Ep; [reflexivity | |].
    + destruct (prin_err_facts _ _ _ _ _ Ep) as (Hok & _). rewrite Ho in Hok. discriminate Hok.
    + destruct (prin_none_facts _ _ _ _ Ep) as [Hok _]. rewrite Ho in Hok. discriminate Hok.
Qed.

(* ------------------------------------------------------------------------- *)
(* Realizability                                                             *)
(* ------------------------------------------------------------------------- *)

(** At a refusable node every admitted injected errno is an [nstep] answer (model and events unchanged), and it is
    refused. *)
Lemma refused_with : forall n mo e, fs_refusable n mo = true -> In e (fs_errs_at n mo) ->
  nstep n mo (efferr e) mo [] /\ refused n mo (efferr e) = true.
Proof.
  intros n mo e Hr Hin.
  split; [exact (node_errs_sound n mo e (refusable_file n mo Hr) (fs_errs_at_node n mo e Hin))
         | exact (refused_of_in n mo e Hin)].
Qed.

(** A refusable node's admitted injected list is not empty. *)
Lemma errs_len : forall n mo, fs_refusable n mo = true -> (0 < length (fs_errs_at n mo))%nat.
Proof.
  intros n mo H. unfold fs_refusable, fs_refusable_c in H.
  unfold fs_errs_at. destruct (fs_errs_c (m_fds mo) (m_fs mo) (m_cwd mo) n); [discriminate H | cbn; lia].
Qed.

Theorem refused_exists : forall n mo,
  fs_refusable n mo = true -> exists rsp mo' evs, nstep n mo rsp mo' evs /\ refused n mo rsp = true.
Proof.
  intros n mo Hr. pose proof (errs_len n mo Hr) as L.
  destruct (fs_errs_at n mo) as [|e es] eqn:E; [cbn in L; lia|].
  assert (Hin : In e (fs_errs_at n mo)) by (rewrite E; left; reflexivity).
  destruct (refused_with n mo e Hr Hin) as [Hst Hd]. exists (efferr e), mo, []. split; assumption.
Qed.

(** A safe file node has a forced-only step. *)
Lemma fo_exists : forall n mo,
  file_nodeb n = true -> nsafe n mo -> exists rsp mo' evs, nstep_fo n mo rsp mo' evs.
Proof.
  intros n mo Hf Hs.
  assert (Hp : exists rsp mo' evs, nstep n mo rsp mo' evs /\ ret_in_errnos (fs_inj n) (eff_ret rsp) = false).
  { destruct n; try discriminate Hf; cbn [fs_inj fs_node_errnos].
    - destruct (open_has_plain_answer path mo Hs) as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2, [].
      split; [cbn [nstep]; split; [reflexivity | exact Hr] | exact Hn].
    - destruct (openf_has_plain_answer path fl mo Hs) as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2, [].
      split; [cbn [nstep wcreate_res]; split; [reflexivity | exact Hr] | exact Hn].
    - assert (Hr0 : rmdir = false) by (cbn [nsafe] in Hs; exact (proj1 Hs)). subst rmdir.
      destruct (unlink_has_plain_answer path mo Hs) as (rsp2 & mo2 & Hr & Hn). exists rsp2, mo2, [].
      split; [cbn [nstep unlink_res]; split; [reflexivity | exact Hr] | exact Hn]. }
  destruct Hp as (rsp & mo' & evs & H & Hn). exists rsp, mo', evs. split; [exact H|].
  intros Hsp. unfold fs_spurious in Hsp. rewrite (fs_node_errnos_file n Hf) in Hsp.
  destruct Hsp as [Ht _]. rewrite Ht in Hn. discriminate Hn.
Qed.

Theorem unrefused_exists : forall n mo,
  file_nodeb n = true -> nsafe n mo -> exists rsp mo' evs, nstep n mo rsp mo' evs /\ refused n mo rsp = false.
Proof.
  intros n mo Hf Hs.
  destruct (prin_c (m_fds mo) (m_fs mo) (m_cwd mo) n) as [|p|] eqn:Ep.
  - destruct (node_ok_sound n mo (prin_ok_facts _ _ _ _ Ep)) as (rsp & mo' & evs & H & Eo).
    exists rsp, mo', evs. split; [exact H|]. unfold refused. rewrite (ret_not_small_not_errs n mo _ Eo).
    apply andb_false_r.
  - destruct (prin_err_facts _ _ _ _ _ Ep) as (_ & Hin & _).
    exists (efferr p), mo, []. split; [exact (node_errs_sound n mo p Hf Hin)|].
    unfold refused. destruct (ret_in_errnos (fs_errs_at n mo) (eff_ret (efferr p))) eqn:E; [|apply andb_false_r].
    exfalso. apply (prin_not_in _ _ _ _ _ Ep).
    exact (ret_in_small _ _ (fs_errs_at_range n mo) (node_errs_range _ _ _ _ _ Hin) E).
  - destruct (fo_exists n mo Hf Hs) as (rsp & mo' & evs & H). apply nstep_fo_sub in H.
    destruct (prin_none_facts _ _ _ _ Ep) as [Hok Hnil].
    destruct (node_cases n mo rsp mo' evs Hf H) as [(e & He & _) | (Ho & _)].
    + rewrite Hnil in He. destruct He.
    + rewrite Ho in Hok. discriminate Hok.
Qed.

(* ------------------------------------------------------------------------- *)
(* E0's road (B): the machine's step at a node, with any admissible bit      *)
(* ------------------------------------------------------------------------- *)

(** For the learnings courier's machine-to-tree lemma (SIM_CALL_COMPLETE, road (B), TL 05:20Z): at a machine state
    that is at node [n] ([Lib.Nodes.at_node]; every node but exit), with lps's model invariant and the node safe,
    the machine has a step at the row's configuration whose answer is an [nstep] answer carrying refusal bit [b],
    for [b = false] always and for [b = true] at a refusable node.  [Lib.Nodes.nonexit_node_facts] gives that the
    node relation is the machine's (both ways) and that an answer exists; [refused_exists] / [unrefused_exists]
    pick the bit. *)
Theorem node_step_word : forall segs n ms mo b,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (b = true -> fs_refusable n mo = true) ->
  exists rsp mo' evs, nstep n mo rsp mo' evs /\ refused n mo rsp = b
    /\ m_halted mo' = None /\ minv mo'
    /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')).
Proof.
  intros segs n ms mo b Hne Hat Hmi Hh Hs Hb.
  destruct (nonexit_node_facts segs n ms mo Hne Hat Hmi Hh Hs) as (_ & Hcpl & (rsp0 & mo0 & evs0 & H0)).
  assert (Hpick : exists rsp mo' evs, nstep n mo rsp mo' evs /\ refused n mo rsp = b).
  { destruct b.
    - destruct (refused_exists n mo (Hb eq_refl)) as (rsp & mo' & evs & H & Hr). exists rsp, mo', evs. split; assumption.
    - destruct (fs_refusable n mo) eqn:Hr.
      + exact (unrefused_exists n mo (refusable_file n mo Hr) Hs).
      + exists rsp0, mo0, evs0. split; [exact H0|]. unfold refused. rewrite Hr. reflexivity. }
  destruct Hpick as (rsp & mo' & evs & H & Hr).
  destruct (Hcpl rsp mo' evs H) as (Hh' & Hmi' & Hss).
  exists rsp, mo', evs. split; [exact H|]. split; [exact Hr|]. split; [exact Hh'|]. split; [exact Hmi'| exact Hss].
Qed.

(** And every machine step at such a node is an [nstep] step, whose refusal bit is read off its answer. *)
Theorem machine_step_node : forall segs n ms mo evs X,
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs X ->
  exists rsp mo', X = SNext (mkCfg (nret ms rsp) mo') /\ nstep n mo rsp mo' evs
    /\ (refused n mo rsp = true -> refusal (fs_errs_at n mo) mo rsp mo' evs).
Proof.
  intros segs n ms mo evs X Hne Hat Hmi Hh Hs Hss.
  destruct (nonexit_node_facts segs n ms mo Hne Hat Hmi Hh Hs) as (Hsnd & _ & _).
  destruct (Hsnd evs X Hss) as (rsp & mo' & -> & H).
  exists rsp, mo'. split; [reflexivity|]. split; [exact H|]. intros Hr. exact (refused_refusal _ _ _ _ _ H Hr).
Qed.

(* ------------------------------------------------------------------------- *)
(* Errno letters                                                             *)
(* ------------------------------------------------------------------------- *)

(** The errno a letter names at a refusable node is one of the admitted injected errnos there. *)
Lemma errno_at_in : forall n mo k, fs_refusable n mo = true -> In (errno_at n mo k) (fs_errs_at n mo).
Proof.
  intros n mo k H. unfold errno_at. apply nth_In. apply Nat.mod_upper_bound.
  pose proof (errs_len n mo H) as L. lia.
Qed.

(** Every admitted injected errno is named by some letter. *)
Lemma errno_at_of_in : forall n mo e, In e (fs_errs_at n mo) -> exists k, errno_at n mo k = e.
Proof.
  intros n mo e Hin. destruct (In_nth (fs_errs_at n mo) e 0 Hin) as (k & Hk & E).
  exists k. unfold errno_at. rewrite Nat.mod_small by exact Hk. exact E.
Qed.

(** Every step at a refusable node matches some letter: [None] if unrefused, [Some k] for its errno if refused. *)
Lemma letter_of : forall n mo rsp mo' evs, nstep n mo rsp mo' evs -> exists c, rmatch n mo rsp c.
Proof.
  intros n mo rsp mo' evs Hst. destruct (refused n mo rsp) eqn:Hd.
  - destruct (refused_refusal _ _ _ _ _ Hst Hd) as (e & Hin & -> & _ & _).
    destruct (errno_at_of_in n mo e Hin) as (k & Ek). exists (Some k). cbn [rmatch]. rewrite Ek.
    split; [exact Hd | reflexivity].
  - exists None. exact Hd.
Qed.

(** [node_step_word] with a letter: at a machine state at node [n] (not exit) with lps's model invariant and the node
    safe, the machine has a step at the row's configuration whose answer is an [nstep] answer that matches [c] at a
    refusable node; a letter [Some k] is asked only at a refusable node. *)
Theorem node_step_letter : forall segs n ms mo (c : option nat),
  match n with NExit _ => False | _ => True end ->
  at_node segs n ms -> minv mo -> m_halted mo = None -> nsafe n mo ->
  (c <> None -> fs_refusable n mo = true) ->
  exists rsp mo' evs, nstep n mo rsp mo' evs /\ (fs_refusable n mo = true -> rmatch n mo rsp c)
    /\ m_halted mo' = None /\ minv mo'
    /\ sstep_cfg segs alloc_forced_cfg (mkCfg ms mo) evs (SNext (mkCfg (nret ms rsp) mo')).
Proof.
  intros segs n ms mo c Hne Hat Hmi Hh Hs Hc.
  destruct (nonexit_node_facts segs n ms mo Hne Hat Hmi Hh Hs) as (_ & Hcpl & (rsp0 & mo0 & evs0 & H0)).
  assert (Hpick : exists rsp mo' evs, nstep n mo rsp mo' evs /\ (fs_refusable n mo = true -> rmatch n mo rsp c)).
  { destruct c as [k|].
    - assert (Hr : fs_refusable n mo = true) by (apply Hc; discriminate).
      destruct (refused_with n mo (errno_at n mo k) Hr (errno_at_in n mo k Hr)) as [Hst Hd].
      exists (efferr (errno_at n mo k)), mo, []. split; [exact Hst|]. intros _. cbn [rmatch].
      split; [exact Hd | reflexivity].
    - destruct (fs_refusable n mo) eqn:Hr.
      + destruct (unrefused_exists n mo (refusable_file n mo Hr) Hs) as (rsp & mo' & evs & H & Hd).
        exists rsp, mo', evs. split; [exact H|]. intros _. exact Hd.
      + exists rsp0, mo0, evs0. split; [exact H0|]. intros E. discriminate E. }
  destruct Hpick as (rsp & mo' & evs & H & Hr).
  destruct (Hcpl rsp mo' evs H) as (Hh' & Hmi' & Hss).
  exists rsp, mo', evs. split; [exact H|]. split; [exact Hr|]. split; [exact Hh'|]. split; [exact Hmi'| exact Hss].
Qed.
