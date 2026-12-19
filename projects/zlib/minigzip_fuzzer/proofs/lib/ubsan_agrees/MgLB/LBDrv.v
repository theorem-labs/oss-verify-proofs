(** * GzLB.LBDrv — no ENOMEM along gzio_fuzzer's source program tree: the driver and the top (NOENOMEM_TREE_A,
    steps 1-2; port-small, 2026-10-21)

    Submission 5's live-budget chain (Spec/LB_Logic, LB_Raw's [QI], LB_Alloc's allocator specs, LB_Init's [QI_init],
    LB_PDriver's driver lemmas) over gzio's program GzM/MDriverMF's [prog_run run], for any harness [run] that meets
    [run_LS_stmt] (step 3's object), in GzLB/LBLogicS' [mspecLS] (each node's safety assumed; the program's own
    [tsafe nstep nsafe] supplies it).
    - [QIg X]: [QI X Pstat_g] on the [PState] inside [GSt] (the ghost plays no part).  [Pstat_g] allows 32 live
      blocks of a class (submission 5's compress_fuzzer: 16); [mal_okG] / [OK_sumG] are LB_Main's [mal_okQ] /
      [OK_sum] at gzio's sizes: up to 31 live blocks, [SUMMAX_G] live bytes (the driver's two input-sized blocks and
      16 MiB for the harness and the gz layer), one request of at most [MAX_INPUT + 1] bytes.
    - The driver: GzLB/LBReadB's [read_all_LB] (LB_PDriver's [read_all_L] with the input's bytes carried) and
      LB_PDriver's [exit_model_L] at [St := GSt], the allocator lifted through GzSt's [lift]; [main_model_LS] is
      LB_PDriver's [main_model_L] for a harness in [mspecLS] over a payload of bytes ([run_LS_stmt]'s [Forall byte8]
      premise: the harness's case 16 makes a gzbuffer size from an input byte).
    - [prog_run_noerr]: the program's [tsafe nstep nsafe] gives [tsafe nstep node_noerr] (no errno from an mmap that
      is not MAP_FIXED or from an mprotect: submission 5's [no_enomem], GzEq/PDNodes' [no_enomemG]), at a limit of at
      least [KLIM + SMALLREQ]. *)

From Stdlib Require Import ZArith NArith List Lia Bool Permutation String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState ITree Nodes Decode Ceiling Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe STree Malloc Stdio Driver Prog KInv KStep.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.Spec Require Import Unforced.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import MI_Inv MI_Cnt.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LB_Logic LB_Inv LB_Sum LB_StmtA LB_Raw LB_Init LB_Alloc LB_PDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_agrees.MgLB Require Import LBLogicS LBLiftS LBReadB.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Local Open Scope Z_scope.

Section WithCeiling.
Context {CE__ : Ceiling}.

(** ** Sizes *)

Definition Pstat_g (c : Z) : Z := 32.

Lemma Pstat_g_nonneg : forall c, 0 <= Pstat_g c.
Proof. intros c. unfold Pstat_g. lia. Qed.

Definition SUMMAX_G : Z := 2 * (MAX_INPUT + 1) + 2 ^ 24.

Lemma PHI_Pstat_g : PHI Pstat_g + SUMMAX_G + 32 * (IB + UNIT + 4096) + (MAX_INPUT + 1) + 4096 <= LBUDGET.
Proof. vm_compute. discriminate. Qed.

Definition szsumG (X : list (bptr * Z)) : Z := fold_right (fun xb a => snd xb + a) 0 X.
Definition nonnegXG (X : list (bptr * Z)) : Prop := Forall (fun xb => 0 <= snd xb) X.

Definition mal_okG (X : list (bptr * Z)) (n : Z) : Prop :=
  ROOMX X Pstat_g n /\ PHI Pstat_g + R63X X + bigb n <= LBUDGET.

Lemma bigb_leG n : 0 <= n -> bigb n <= n + IB + UNIT + 4096.
Proof.
  intros Hn. unfold bigb. destruct (MMAP_THRESHOLD <=? n); [| unfold IB, UNIT; lia].
  pose proof (round_up_pg_spec (n + IB + UNIT)) as [[_ H] _]. lia.
Qed.

Lemma R63X_sumG X : nonnegXG X -> R63X X <= szsumG X + zlen X * (IB + UNIT + 4096).
Proof.
  induction X as [|[p n] X IH]; intros SX.
  - unfold R63X, zsum, zlen, szsumG. cbn. lia.
  - rewrite R63X_cons. inversion SX as [|x l Hx HX]; subst. cbn [snd] in Hx. specialize (IH HX).
    pose proof (bigb_leG n ltac:(lia)). unfold zlen, szsumG in *. cbn [length fold_right snd]. rewrite Nat2Z.inj_succ.
    unfold IB, UNIT in *. lia.
Qed.

Lemma OK_sumG : forall X n, (length X <= 31)%nat -> nonnegXG X -> szsumG X <= SUMMAX_G -> 0 <= n <= MAX_INPUT + 1 ->
  mal_okG X n.
Proof.
  intros X n HL SX HS Hn. assert (HzL : zlen X <= 31) by (unfold zlen; lia).
  pose proof (zcount_le_len (fun xb => negb (MMAP_THRESHOLD <=? snd xb) && (size_to_class (snd xb) =? size_to_class n)) X)
    as HLR.
  pose proof (zcount_le_len (fun xb => MMAP_THRESHOLD <=? snd xb) X) as Hn63.
  split.
  - unfold ROOMX, LRX, n63X. split; intros _; unfold Pstat_g; lia.
  - pose proof (R63X_sumG X SX). pose proof (bigb_leG n ltac:(lia)). pose proof PHI_Pstat_g.
    pose proof (R63X_nonneg X). unfold IB, UNIT, MAX_INPUT in *. lia.
Qed.

Lemma OK_firstG : mal_okG [] 65536.
Proof.
  apply OK_sumG; [cbn; lia| constructor| unfold szsumG, SUMMAX_G, MAX_INPUT; cbn; lia| unfold MAX_INPUT; lia].
Qed.

Lemma OK_growG : forall b k, (k <= 9)%nat -> mal_okG [(b, 65536 * 2 ^ Z.of_nat k)] (65536 * 2 ^ Z.of_nat k * 2).
Proof.
  intros b k Hk. assert (Hp1 : 0 < 2 ^ Z.of_nat k) by (apply Z.pow_pos_nonneg; lia).
  assert (Hp2 : 2 ^ Z.of_nat k <= 2 ^ 9) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in Hp2.
  apply OK_sumG; [cbn; lia| | unfold szsumG, SUMMAX_G, MAX_INPUT; cbn [fold_right snd]; lia| unfold MAX_INPUT; lia].
  constructor; [cbn [snd]; lia| constructor].
Qed.

(** ** The model's live budget on [GSt] *)

Definition QIg (X : list (bptr * Z)) : assn GSt := fun s mo => QI X Pstat_g (gs_p s) mo.

Lemma QIg_minv : forall X s mo, QIg X s mo -> minv mo /\ m_halted mo = None.
Proof. intros X s mo H. exact (QI_minv _ _ _ _ H). Qed.

Lemma QIg_fds : forall X s mo mo', QIg X s mo -> m_vmmaps mo' = m_vmmaps mo -> minv mo' -> m_halted mo' = None ->
  m_kernel mo' = m_kernel mo -> QIg X s mo'. (* mgz-w r14: + kernel (APPENDED; package 48 rc30 Spec/LB_Main QI_fds' l.84) *)
Proof. intros X s mo mo' H. exact (QI_fds _ _ _ _ _ H). Qed.

Lemma QIg_live : forall X s mo, QIg X s mo -> live mo <= LBUDGET.
Proof. intros X s mo H. exact (QI_live _ _ _ _ H). Qed.

Lemma QIg_perm : forall X Y s mo, Permutation X Y -> QIg X s mo -> QIg Y s mo.
Proof. intros X Y s mo HP H. exact (QI_perm _ _ _ _ _ HP H). Qed.

Lemma QIg_set_so : forall X s mo v, QIg X s mo -> QIg X (set_p (set_so_ps v (gs_p s)) s) mo.
Proof. intros X s mo v H. exact (QI_set_so _ _ _ _ v H). Qed.

(** The driver's allocator: submission 5's, lifted. *)
Lemma drv_malloc_g_L : forall X n, 0 <= n ->
  mspecL LBUDGET (fun s mo => QIg X s mo /\ mal_okG X n) (drv_malloc_g n)
         (fun r s mo => match r with Some p => QIg ((p, n) :: X) s mo /\ n < 2 ^ 63 | None => QIg X s mo end).
Proof.
  intros X n Hn. unfold drv_malloc_g.
  exact (mspecL_lift LBUDGET (raw_malloc n) _ _ (raw_malloc_LQ X Pstat_g n Hn)).
Qed.

Lemma drv_free_g_L : forall X p n, mspecL LBUDGET (QIg ((p, n) :: X)) (drv_free_g p) (fun _ => QIg X).
Proof. intros X p n. unfold drv_free_g. exact (mspecL_lift LBUDGET (raw_free p) _ _ (raw_free_LQ X Pstat_g p n)). Qed.

(** stdout and stderr on [GSt]: LB_PDriver's lemmas at [QIg]. *)
Lemma writev_g_L : forall X fd bufs (dec : resp -> option Z),
  mspecL LBUDGET (QIg X) (msys (NWritev fd bufs) dec) (fun _ => QIg X).
Proof. intros X. exact (writev_L LBUDGET (QIg X) (QIg_live X)). Qed.

Lemma ioctl_g_L : forall X fd req, mspecL LBUDGET (QIg X) (msys (NIoctl fd req) dec_ioctl) (fun _ => QIg X).
Proof. intros X. exact (ioctl_L LBUDGET (QIg X) (QIg_live X)). Qed.

Lemma diag_g_L : forall X d, mspecL LBUDGET (QIg X) (io_diag io_g d) (fun _ => QIg X).
Proof. intros X d. unfold io_g, io_S. cbn [io_diag]. exact (s_diag_L LBUDGET (QIg X) (writev_g_L X) d). Qed.

Lemma exit_g_L : forall X, mspecL LBUDGET (QIg X) (io_exit io_g) (fun _ => QIg X).
Proof.
  intros X. unfold io_g, io_S. cbn [io_exit].
  exact (stdout_exit_flush_L _ _ LBUDGET (QIg X) (fun s mo v H => QIg_set_so X s mo v H) (writev_g_L X) (ioctl_g_L X)).
Qed.

Lemma startup_g_L : forall X, mspecL LBUDGET (QIg X) startup_g (fun _ => QIg X).
Proof.
  intros X. unfold startup_g. eapply mspecL_seq; [|intros _; apply mspecL_ret; intros s mo H; exact H].
  apply mspecL_sys; [intros; exact Logic.I|]. intros s mo Ho. intros rsp mo' evs Hst.
  destruct (QIg_minv _ _ _ Ho) as [Hmi Hh].
  pose proof (nstep_dec_set_tid mo rsp mo' evs Hmi Hst) as (_ & t & Hdec & _ & Hmo).
  assert (Hvm : m_vmmaps mo' = m_vmmaps mo) by (destruct Hmo as [[_ ->]|[_ ->]]; reflexivity).
  destruct (I_after_node LBUDGET (QIg X) (QIg_minv X) (QIg_fds X) (QIg_live X) _ _ _ _ _ _ Ho Hst Logic.I Hvm)
    as [Ho' LB].
  split; [exact LB|]. intros; exact Ho'.
Qed.

(** ** The driver, for a harness at the live budget *)

Variable rstage : Z.

Section MainLS.
Variable run : Z -> list Z -> Monad.M GSt Z.

(** Step 3's object: the harness from the driver's input buffer [(b, cap)], at the live budget. *)
Definition run_LS_stmt : Prop :=
  forall b cap cfg payload, 65536 <= cap <= MAX_INPUT -> zlength payload <= MAX_INPUT -> Forall byte8 payload ->
  mspecLS LBUDGET (QIg [(b, cap)]) (run cfg payload) (fun _ s mo => exists Y, QIg (Y ++ [(b, cap)]) s mo).

Hypothesis Hrun : run_LS_stmt.

Local Notation read_all_LG :=
  (read_all_LB LBUDGET io_g drv_malloc_g drv_free_g rstage QIg mal_okG drv_malloc_g_L drv_free_g_L QIg_perm diag_g_L
     QIg_minv QIg_fds QIg_live OK_firstG OK_growG).

Lemma main_model_LS : forall argv,
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspecLS LBUDGET (QIg []) (main_model io_g drv_malloc_g drv_free_g rstage (fun _ => mret tt) run (mret 0) argv)
          (fun _ s mo => exists X', QIg X' s mo).
Proof.
  intros argv Hargv Hpaths. unfold main_model.
  assert (Hnth : forall i, zlength (nth i argv []) < 2^32).
  { intros i. destruct (nth_in_or_default i argv []) as [Hin| ->]; [|unfold zlength; cbn; lia].
    exact (proj1 (Forall_forall _ _) Hargv _ Hin). }
  apply mspecLS_if; intros Hlen2.
  { eapply mspecLS_seq; [apply mspecL_LS, diag_g_L|]. intros _. apply mspecLS_ret. intros s mo Ho. exists []; exact Ho. }
  assert (Hp1 : path_okZ (nth 1 argv [])).
  { apply Bool.negb_false_iff in Hlen2. apply Z.eqb_eq in Hlen2.
    destruct argv as [|a0 [|a1 rest]]; cbn in Hlen2; try lia. cbn. inversion Hpaths; assumption. }
  eapply mspecLS_bind; [apply read_all_LG; [apply Hnth| exact Hp1]|].
  intros [|buf content]; cbn beta iota; [apply mspecLS_ret; intros s mo H; exact H|].
  apply mspecLS_pure. intros [Hlen Hby]. apply mspecLS_exI. intros k. apply mspecLS_pure_l. intros Hk.
  apply (mspecLS_pre LBUDGET _ (fun s mo => QIg [(buf, 65536 * 2 ^ Z.of_nat k)] s mo
                                         /\ zlength content <= 65536 * 2 ^ Z.of_nat k)); [| intros s mo H; exact H].
  apply mspecLS_pointwise. intros s0 mo0 [Ho0 Hck].
  apply (mspecLS_pre LBUDGET _ (QIg [(buf, 65536 * 2 ^ Z.of_nat k)])); [| intros s mo [-> ->]; exact Ho0].
  pose proof (pow2_le_1024 k Hk) as Hp.
  apply mspecLS_if; intros _.
  { eapply mspecLS_seq; [apply mspecL_LS, diag_g_L|]. intros _.
    eapply mspecLS_seq; [apply mspecL_LS, drv_free_g_L|]. intros _. apply mspecLS_ret. intros s mo Ho; exists []; exact Ho. }
  apply mspecLS_if; intros _.
  { eapply mspecLS_seq; [apply mspecL_LS, diag_g_L|]. intros _.
    eapply mspecLS_seq; [apply mspecL_LS, drv_free_g_L|]. intros _. apply mspecLS_ret. intros s mo Ho; exists []; exact Ho. }
  eapply mspecLS_seq; [apply mspecLS_ret; intros s mo H; exact H|]. intros _.
  assert (Hcap : 65536 <= 65536 * 2 ^ Z.of_nat k <= MAX_INPUT)
    by (pose proof (Z.pow_pos_nonneg 2 (Z.of_nat k) ltac:(lia) ltac:(lia)); unfold MAX_INPUT; lia).
  eapply mspecLS_seq;
    [apply (Hrun _ _ _ _); [exact Hcap| etransitivity; [| exact Hlen]; unfold zlength; rewrite length_skipn; lia| apply byte8_skipn; exact Hby]|].
  intros status.
  apply mspecLS_exI. intros Y.
  eapply mspecLS_seq with (R := QIg (Y ++ [(buf, 65536 * 2 ^ Z.of_nat k)])).
  { destruct (Z.testbit _ 15); [|apply mspecLS_ret; intros s mo H; exact H].
    eapply mspecLS_seq; [apply mspecLS_ret; intros s mo H; exact H|]. intros n. apply mspecLS_ret. intros s mo H; exact H. }
  intros status'. eapply mspecLS_seq; [eapply mspecLS_pre; [apply mspecL_LS, (drv_free_g_L Y)|]|].
  { intros s mo Ho. eapply QIg_perm; [|exact Ho]. apply Permutation_sym, Permutation_cons_append. }
  intros _. apply mspecLS_ret. intros s mo Ho. exists Y. exact Ho.
Qed.

Lemma prog_with_run_LS : forall argv,
  Forall (fun a => zlength a < 2^32) argv -> Forall path_okZ (tl argv) ->
  mspecLS LBUDGET (QIg []) (prog_with_r run rstage argv) (fun _ _ _ => False).
Proof.
  intros argv Hargv Hpaths. unfold prog_with_r.
  eapply mspecLS_bind; [apply mspecL_LS, startup_g_L|]. intros u.
  eapply mspecLS_bind; [apply (main_model_LS argv Hargv Hpaths)|]. intros code.
  apply mspecL_LS. exact (exit_model_L LBUDGET io_g QIg exit_g_L code).
Qed.

(** gzio_fuzzer's program, with the harness [run]: no errno from an mmap / mprotect along its tree, given its safety
    and a limit of at least [KLIM + SMALLREQ]. *)
Theorem prog_run_noerr : forall segs pc ph lim en inp,
  segs_ok segs -> KLIM + SMALLREQ <= lim ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  (* mgz-w round 14 (c0dd; package 48 rc30 Spec/LB_Main prog_noerr_gen l.148-178): the start model is the run's own
     start, with_vdso of init_model (TopLevel mo0), as GzM/MDriver's prog_g_model_ok states it. *)
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en)))
              (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  tsafe nstep nsafe (prog_r run segs rstage mo (in_argv inp)) mo ->
  tsafe nstep node_noerr (prog_r run segs rstage mo (in_argv inp)) mo.
Proof.
  intros segs pc ph lim [sp brk0 mbase drw] inp Hsegs Hlim Hve Hvi Htop mo Hsafe.
  (* the two launch facts QI_init takes (rc30 LB_Main l.157-164), read as GzM/MDriver's prog_g_model_ok reads them *)
  destruct (md_vie_launch inp Hvi) as [Hsv Hrdr].
  apply (proj1 (valid_entry_sv48 _ _ _ Hsv)) in Hve.
  destruct Hve as (_ & Hbrk & (Hmb & _) & _). destruct Hvi as (Hargv & _).
  unfold prog_r in *. cbn [en_brk en_mmap_base en_sp en_draw] in *.
  refine (mspecLS_program_noerr LBUDGET (QIg []) (prog_with_r run rstage (argv_Z (in_argv inp))) _ _ mo _ _ _ _ Hsafe).
  - apply prog_with_run_LS; [apply md_argv_Z_short| apply md_argv_Z_paths]; exact Hargv.
  - cbn [img_segments] in Hbrk. destruct Hsegs as (Hpos & Hc & Hlow).
    unfold QIg, gs_init. cbn [gs_p].
    (* rc30 LB_Main l.173-176: QI moves from init_model to with_vdso of it (the same maps, kernel and halt state;
       minv does not read the vDSO field) *)
    refine (QI_fds _ _ _ (init_model (segments_reserved segs) brk0 mbase sp lim inp) mo _ _ _ _ _);
      [| reflexivity| exact (minv_init (segments_reserved segs) brk0 mbase sp lim inp Hrdr)| reflexivity| reflexivity].
    apply (QI_init Pstat_g segs brk0 mbase sp lim inp); try assumption.
    + apply md_segs_ok_ceil. exact (conj Hpos (conj Hc Hlow)).
    + exact Pstat_g_nonneg.
    + pose proof PHI_Pstat_g. pose proof (Z.pow_nonneg 2 24 ltac:(lia)). unfold SUMMAX_G, IB, UNIT, MAX_INPUT in *. lia.
  - intros [] s' mo' _.
Qed.

End MainLS.

End WithCeiling.
