(** * MgEq.MgCanonRow — S9: minigzip's plain canon row from its named hypotheses (       , 2026-11-03; TL 21:39Z
      item 1,        's E0 plan S9; gzio's PlainE0/GzEq/PDCanonRow)

    [canon_row_plain]: MgEq/MgEqStmt's [CANON_ROW] at the plain image (Lib/Image's [psegs]), with S3's canonical trace
    function ([MgCanon.ctrace_of] at [gm_strerrorW]) and the row's name premise [nameok], from:
    - [H_IMPL]: the sealed program tree refines the image (       's MgH/ImplMgClosed [impl_mg_closed], with
                  's MgP/MgMain [prog_mg_s_eq] on a valid argv);
    - [H_SAFE]: its leaves are unreachable and it is safe at [nstep] (            's S7, MgP/MgTopM
      [prog_mg_s_model_ok_M]);
    - [H_NE]: it is safe at the node fact [ne] (gzio's was GzLB/LBRow's [prog_run_no_enomemG], the live budget, at
      [ne := no_enomemG]; minigzip has no such file yet);
    - [H_RUN]: the harness's word spec at every ceiling, over S3's calls ([MgPDDriver.fcalls_of_mg]): S5 (       , in
      progress) proves it; it is S8's [MgPDDriver.H_RUN] at minigzip's adapter.
    The driver's word spec is S8's [MgPDDriver.prog_twfW] at the allocator invariant [True] ([Ia_true_malloc] /
    [Ia_true_free], gzio's), and [MgPDDriver.ctraceD_mg] turns its trace function into S3's.  The row is
           's MgEq/MgPDRow [row_of_twfW].  [ne] is a section variable with [NE_NOMEM] (TL 21:39Z).
    [canon_row_plain_room]: the same at        's RULED node fact (21:42Z, S5 point (e)) [ne_room] = [no_enomemG] and
    MgEq/MgSoundStmt's [open_room], with [H_NE] split into [H_NOMEM] (the budget) and [H_ROOM] (a free lowest
    descriptor at every open, from the safety side).  No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Ceiling Image Stage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Malloc Monad Stdio Driver Prog.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgMain.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgEq Require Import MgRefuse MgEqStmt MgNodesMF MgPDW MgPDNodes MgPDMalloc MgPDDriver MgPDRow MgCanon MgSoundStmt.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

(** The driver's allocator invariant at [True]: MgPDMalloc's malloc and free specs (gzio's PDCanonRow). *)
Section IaTrue.
Context {CE__ : Ceiling}.

Lemma Ia_true_malloc : forall X n (K : assnW (St:=PState)), fstable K -> size_overflows n = false ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ True) (raw_malloc n)
    (fun r s mo w tr => (K s mo w tr /\ True) /\ r <> None).
Proof.
  intros X n K HK Hn. apply raw_malloc_W; [|exact Hn].
  intros s mo w tr s' mo' [H _] Hso Hfd Hfs. split; [exact (HK s mo w tr s' mo' H Hso Hfd Hfs)| exact I].
Qed.

Lemma Ia_true_free : forall X p (K : assnW (St:=PState)), fstable K ->
  mspecW no_enomemG X (fun s mo w tr => K s mo w tr /\ True) (raw_free p) (fun _ s mo w tr => K s mo w tr /\ True).
Proof.
  intros X p K HK. apply raw_free_W.
  intros s mo w tr s' mo' [H _] Hso Hfd Hfs. split; [exact (HK s mo w tr s' mo' H Hso Hfd Hfs)| exact I].
Qed.

End IaTrue.

Section Row.
(** The plain top's vsnprintf and gz fuel (the instance fixes them), the image's entry and headers, the limit. *)
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variables (pc : N) (ph : PhdrInfo) (lim : Z).
(** The adapter's line writer (the instance: MgH/MgDrvDefs' [emit_out_mg], as S7 and ImplMgClosed take it). *)
Variable out : list Z -> M GSt unit.
(** minigzip's name premise on the input file system (MgEqStmt's [nameok]). *)
Variable nameok : Fs -> Prop.
(** The node fact a step may assume: a section variable until         rules on [open_room] (TL 21:39Z). *)
Variable ne : node -> Model -> Prop.
Hypothesis NE_NOMEM : forall n mo, ne n mo -> no_enomemG n mo.

Local Notation fcallsR := (fcalls_of_mg gm_strerrorW vsnprintf gfuel).
Local Notation ctraceR := (ctrace_of gm_strerrorW vsnprintf gfuel).

(** minigzip's adapter at a ceiling, over the plain gz record. *)
Definition run_of (CE : Ceiling) : Z -> list Z -> M GSt Z :=
  @run_mg CE _ _ (@gr_opsMg CE vsnprintf) gfuel gm_strerrorW out.

(** The program tree of a run: the sealed plain program at the run's ceiling. *)
Definition tree_of (en : ExecEntry) (inp : ProcInput) : itree node (exc unit) :=
  @prog_mg_s (ceiling_of_sp (bv_unsigned (en_sp en))) _ _ (@gr_opsMg (ceiling_of_sp (bv_unsigned (en_sp en))) vsnprintf)
    gfuel gm_strerrorW out psegs pstage (mo0 psegs lim en inp) (in_argv inp).

Definition row_pre (en : ExecEntry) (inp : ProcInput) : Prop :=
  valid_entry (mkImage psegs pc ph) en inp /\ valid_input inp /\ nameok (in_fs inp).

Hypothesis H_IMPL : forall en inp, row_pre en inp ->
  impl psegs (at_node psegs) (tree_of en inp) (epost (fun (_ : unit) (_ : machine_state) => True))
    (ms0 psegs pc ph en inp).
Hypothesis H_SAFE : forall en inp, row_pre en inp ->
  leaves_unreachable_m nstep (tree_of en inp) (mo0 psegs lim en inp)
  /\ tsafe nstep nsafe (tree_of en inp) (mo0 psegs lim en inp).
Hypothesis H_NE : forall en inp, row_pre en inp -> tsafe nstep ne (tree_of en inp) (mo0 psegs lim en inp).
Hypothesis H_RUN : forall (CE : Ceiling) X fs cfg payload wh tr0,
  zlength payload < 67108864 -> Forall (fun b => 0 <= b) payload -> nameok fs ->
  mspecW ne X (run_pre (fun _ => True) fs wh tr0) (run_of CE cfg payload)
    (fun status => run_post fcallsR fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0 status).

(** S9: THE PLAIN CANON ROW. *)
Theorem canon_row_plain : CANON_ROW nameok ctraceR psegs pc ph lim.
Proof.
  intros en inp Hve Hvi HN.
  assert (Hpre : row_pre en inp) by (split; [exact Hve| split; [exact Hvi| exact HN]]).
  set (CE := ceiling_of_sp (bv_unsigned (en_sp en))).
  set (mo := mo0 psegs lim en inp).
  destruct (H_SAFE en inp Hpre) as [Hl Hs].
  assert (Hfs : m_fs mo = in_fs inp)
    by (unfold mo, mo0; exact (m_fs_init_model (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp)).
  assert (Hfd : m_fds mo = fds_std)
    by (unfold mo, mo0; exact (m_fds_init_model (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp)).
  assert (HNM : nameok (m_fs mo)) by (rewrite Hfs; exact HN).
  (* the driver's open of argv[1] resolves from the input's working folder *)
  assert (Hcwd : m_cwd mo = in_cwd inp) by (unfold mo, mo0; reflexivity).
  assert (Htw : forall w, twfW ne (Xw (ctraceR (argv_Z (in_argv inp)) (in_cwd inp) (in_fs inp)) w) (tree_of en inp)
                            mo w [] (fun _ _ _ _ => True)).
  { intros w.
    pose proof (@prog_twfW CE (fun _ => True) Ia_true_malloc Ia_true_free fcallsR nameok (run_of CE) ne NE_NOMEM
                  (H_RUN CE) psegs pstage mo (in_argv inp) w (md_argv_Z_short _ (proj1 Hvi)) Hfd HNM I) as H.
    unfold Xc in H. rewrite Hfs, Hcwd, ctraceD_mg in H. exact H. }
  destruct (row_of_twfW ne (ctraceR (argv_Z (in_argv inp)) (in_cwd inp) (in_fs inp)) psegs pc ph lim en inp
              (tree_of en inp) _ _
              (valid_input_either_channel_reader _ (valid_input_either_of_valid_input _ Hvi))
              (H_IMPL en inp Hpre) Hl Hs (H_NE en inp Hpre) Htw) as [Htr Herr].
  split; [| exact Herr]. intros tr. rewrite Htr. reflexivity.
Qed.

End Row.

(** Safety at two node facts is safety at their conjunction. *)
Lemma tsafe_and : forall (P Q : node -> Model -> Prop) {R} (t : itree node R) mo,
  tsafe nstep P t mo -> tsafe nstep Q t mo -> tsafe nstep (fun n mo => P n mo /\ Q n mo) t mo.
Proof.
  intros P Q R t. induction t as [r0|n k IH|k IH]; intros mo H1 H2; cbn [tsafe] in *; [exact I| |].
  - destruct H1 as [Hs1 Hk1]. destruct H2 as [Hs2 Hk2]. split; [exact (conj Hs1 Hs2)|].
    intros rsp mo' evs Hst. apply IH; [exact (Hk1 _ _ _ Hst)| exact (Hk2 _ _ _ Hst)].
  - intros bs. apply IH; [exact (H1 bs)| exact (H2 bs)].
Qed.

(**        's ruled node fact (21:42Z, S5 point (e)): no ENOMEM, and the lowest descriptor free at every open. *)
Definition ne_room (n : node) (mo : Model) : Prop := no_enomemG n mo /\ open_room n mo.

Section Room.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Variables (pc : N) (ph : PhdrInfo) (lim : Z).
Variable out : list Z -> M GSt unit.
Variable nameok : Fs -> Prop.

Local Notation fcallsR := (fcalls_of_mg gm_strerrorW vsnprintf gfuel).
Local Notation ctraceR := (ctrace_of gm_strerrorW vsnprintf gfuel).
Local Notation treeR := (tree_of vsnprintf gfuel lim out).
Local Notation preR := (row_pre pc ph nameok).

Hypothesis H_IMPL : forall en inp, preR en inp ->
  impl psegs (at_node psegs) (treeR en inp) (epost (fun (_ : unit) (_ : machine_state) => True))
    (ms0 psegs pc ph en inp).
Hypothesis H_SAFE : forall en inp, preR en inp ->
  leaves_unreachable_m nstep (treeR en inp) (mo0 psegs lim en inp)
  /\ tsafe nstep nsafe (treeR en inp) (mo0 psegs lim en inp).
(** The budget side: no ENOMEM along the tree (gzio's NOENOMEM_TREE, GzLB/LBRow). *)
Hypothesis H_NOMEM : forall en inp, preR en inp -> tsafe nstep no_enomemG (treeR en inp) (mo0 psegs lim en inp).
(** The safety side: a free lowest descriptor at every open along the tree (       's obligation on S7 / S9). *)
Hypothesis H_ROOM : forall en inp, preR en inp -> tsafe nstep open_room (treeR en inp) (mo0 psegs lim en inp).
(** S5's object at the ruled node fact. *)
Hypothesis H_RUN : forall (CE : Ceiling) X fs cfg payload wh tr0,
  zlength payload < 67108864 -> Forall (fun b => 0 <= b) payload -> nameok fs ->
  mspecW ne_room X (run_pre (fun _ => True) fs wh tr0) (run_of vsnprintf gfuel out CE cfg payload)
    (fun status => run_post fcallsR fs payload (Z.to_nat (Z.land cfg 3 + 1)) wh tr0 status).

(** S9 AT THE RULED NODE FACT. *)
Theorem canon_row_plain_room : CANON_ROW nameok ctraceR psegs pc ph lim.
Proof.
  exact (canon_row_plain vsnprintf gfuel pc ph lim out nameok ne_room (fun n mo H => proj1 H) H_IMPL H_SAFE
           (fun en inp Hp => tsafe_and _ _ _ _ (H_NOMEM en inp Hp) (H_ROOM en inp Hp)) H_RUN).
Qed.

End Room.
