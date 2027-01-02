(** * MgH.MgHalts — minigzip_fuzzer's plain halts row at the forced-only configuration (       , 2026-11-03; TL 19:05Z
      item 1,         18:57Z item 1: the twin of GzInst/GzHalts, port-small's, moved to minigzip's image)

    [mg_halts_plain]: the issued row's type ([HaltsAllowed.halts_allowed_T_scfg_budgets] at [Run.forced_only_cfg], the
    shipped source budget and [AnyExit.codes], over minigzip_fuzzer's plain image), from three parts:
    - the machine side: MgH/ImplMg's [impl_mg_from_main] at             's MgP/MgProg [prog_mg] (minigzip's adapter
      over        's [mg_fuzz_one] at [gr_opsMg vsnprintf], line [emit_out_mg]), its main premise [MAINC];
    - the model side:             's MgP/MgModelTop [prog_mg_model_ok], over the filtered node relation [nstep_fo];
    - the forced-only node relation: GzH/GzioNodesFO's [nodes_sound_forced], through Lib/MustExitTreeFO's
      [tree_at_must_exit_in_cfg], which gives FO/FOCore's [halts_core] and so the release shell.
    It rests on four hypotheses, the work still open:
    - [MAINC]: MgH/ImplMg's [main_stmt_mm] at [prog_mg]'s main model, at every ceiling and run draw. MgH/ImplMgClosed
      gives it from        's MgDrvMain [main_gz_proof] with the kit's callee proofs and        's [rtarget_run_mg_stmt];
    - [HCALL] / [OUT]: MgModelTop's two (one harness call keeps [hinvM fsinv] and returns 0 or -1; the adapter's line
      keeps the ownership), at every ceiling;
    - [FSINV]: the model side's file-system premise [fsinv] from a valid input (gzio's NAME_OK).
    The generic lemmas are GzHalts', copied under [mg_] names. NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITreeFO RegsEquivFO MustExitTree MustExitTreeFO.
(*        m27 (#2049): launch clauses 2 and 3 in Lib/WalkSafe's form (         d1) *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpsMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MSafeFO MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs ImplMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgHrun MgModelTop.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** Every exit node exits with an allowed status and is not killed (GzHalts' [gz_nodes_exits_ok]). *)
Lemma mg_nodes_exits_ok : forall segs, @exits_ok node (at_node segs) nexit minv nsafe AnyExit.codes.
Proof.
  intros segs n ms mo code mo' _ Hh _ _ Hex.
  destruct n; cbn [nexit] in Hex; try contradiction.
  destruct Hex as [-> ->]. split; [apply any_exit_covers_masked_status| apply m_killed_with_halted].
Qed.

(** A node tree's three facts over the filtered relation give [must_exit_in_scfg] at [forced_only_cfg] (GzHalts'). *)
Theorem mg_must_exit_in_scfg_of_tree_fo : forall {R : Type} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp,
  launch_ok inp ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep_fo t (mo0 segs lim en inp) ->
  tsafe nstep_fo nsafe t (mo0 segs lim en inp) ->
  must_exit_in_scfg forced_only_cfg AnyExit.codes (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp Hrdr Himpl Hleaves Hsafe.
  (* mgz-w u18 (c0dd port, as gz-st PL m11's BUILT GzInst/GzHalts): the run reads the run's list
     [segs ++ vdso_segments ..] (TopLevel's init_config_run_eq); the tree is lifted to it by impl_lift *)
  destruct en as [sp brk mb rnd]. cbn [must_exit_in_scfg]. cbv zeta.
  pose proof (init_config_run_eq segs pc ph lim (mkEntry sp brk mb rnd) inp) as EC.
  cbn [en_sp en_brk en_mmap_base en_draw] in EC. rewrite EC.
  unfold run_segments.
  apply must_exit_in_at_cfg_init_ms.
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) sp mb) t Q (ms0 segs pc ph (mkEntry sp brk mb rnd) inp)
                (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_mmap_base en_draw] in Himpl'.
  exact (tree_at_must_exit_in_cfg forced_only_cfg node (segs ++ vdso_segments (in_kernel inp) sp mb)
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep_fo nexit minv nsafe
           (nodes_sound_forced (segs ++ vdso_segments (in_kernel inp) sp mb)) AnyExit.codes
           (mg_nodes_exits_ok (segs ++ vdso_segments (in_kernel inp) sp mb)) _ t _ _ _
           (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ Hrdr) Hsafe))))).
Qed.

(** The stack top the kernel places is the ceiling the run is taken with (GzHalts'). *)
Lemma mg_run_ceiling_eq : forall segs pc ph en inp,
  in_va_size inp = Sv48 ->
  valid_entry (mkImage segs pc ph) en inp ->
  bv_unsigned (en_sp en) - stack_max_size = @alloc_ceiling (ceiling_of_sp (bv_unsigned (en_sp en))).
Proof.
  intros segs pc ph en inp Hsv48 Hve. rewrite (valid_entry_sv48 _ _ _ Hsv48) in Hve.
  destruct en as [sp brk mb rnd]. destruct Hve as (Hsp & _ & _ & _). destruct Hsp as (H1 & H2 & H3).
  cbn [en_sp]. unfold sp_window_lo, sp_window_hi, stack_max_size in *.
  rewrite ceiling_of_sp_eq; [reflexivity| lia| exact H3].
Qed.

(** minigzip_fuzzer's segments satisfy the model side's layout facts. *)
Lemma mg_segs_ok : MDriver.segs_ok psegs.
Proof.
  unfold MDriver.segs_ok. split; [| split]; vm_compute; first [reflexivity | intro H; discriminate H].
Qed.

Section Halts.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
(** The model side's file-system premise on minigzip's names (MgModelTop's, abstract there). *)
Variable fsinv : Fs -> Prop.

(** The machine side's main: [prog_mg]'s main model meets Driver_iface's rmain_stmt, at every ceiling and draw. *)
Hypothesis MAINC : forall (CE__ : Ceiling) (RN__ : RunRnd),
  main_stmt_mm (main_model io_g drv_malloc_g drv_free_g pstage (fun _ => mret tt)
                  (run_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg) (mret 0)).
(** The model side's two (MgModelTop's [HCALL] / [OUT]), at every ceiling. *)
Hypothesis HCALL : forall (CE__ : Ceiling) Y d, Forall (fun b => 0 <= b < 256) d ->
  mspec_fo (hinvM fsinv Y) (mg_fuzz_one (gr_opsMg vsnprintf) gfuel gm_strerrorW d)
    (fun rc s mo => hinvM fsinv Y s mo /\ (rc = 0 \/ rc = -1)).
Hypothesis OUT : forall (CE__ : Ceiling) X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
  mspec_fo (own_k X F FS) (emit_out_mg l) (fun _ => own_k X F FS).
(** The file-system premise from a valid input. *)
Hypothesis FSINV : forall inp, valid_input inp -> fsinv (in_fs inp).
(**        m27 (#2049): launch clauses 3 (the working folder is not "/") and 2 (no starting link body has a proc or
    sys component) from a valid input: a premise of [mg_halts_core] only (                      rows LC-cwd,
    LC-procsys), discharged by the #2049 batch's Run.valid_image clauses and their read-back lemmas at #2049's final
    head; never an Axiom. *)
Hypothesis LAUNCH23 : forall inp, valid_input inp ->
  cwd_off_rootb (in_cwd inp) = true /\ links_off_proc_sysb (in_fs inp) = true.

Theorem mg_halts_core :
  halts_core forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage psegs Src_zlib_minigzip_fuzzer_repro.M.init_pc Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  intros en inp Hve Hvi.
  set (lim := ShippedBudgets.lim_source).
  set (mo := mo0 psegs lim en inp).
  (* the run's ceiling, where the model functions are taken *)
  pose (CE0 := ceiling_of_sp (bv_unsigned (en_sp en))).
  pose proof (impl_mg_from_main en inp mo (fun CE__ => @gr_opsMg CE__ vsnprintf) gfuel gm_strerrorW emit_out_mg
                (MAINC CE0) (gfd_ok_init psegs (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) Hve Hvi) as HIMPL.
  pose proof (valid_input_either_of_valid_input _ Hvi) as Hvie.
  pose proof (valid_input_va_size _ Hvi) as HSv.
  pose proof (@prog_mg_model_ok CE0 pstage vsnprintf gfuel gm_strerrorW emit_out_mg fsinv (HCALL CE0) (OUT CE0)
                psegs _ _ lim en inp mg_segs_ok Hve Hvie (FSINV inp Hvi)
                (proj1 (LAUNCH23 inp Hvi)) (proj2 (LAUNCH23 inp Hvi))
                (mg_run_ceiling_eq _ _ _ en inp HSv Hve)) as [HL HS].
  eapply mg_must_exit_in_scfg_of_tree_fo;
    [exact (valid_input_either_channel_reader _ Hvie) | exact HIMPL | exact HL | exact HS].
Qed.

(** The issued row (its gate: the minigzip_fuzzer halts-plain Checker's [SPEC_HALTS_ALLOWED_SCFG_BUDGETS]). *)
Theorem mg_halts_plain :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof. apply halts_allowed_T_scfg_budgets_of_core. exact mg_halts_core. Qed.

End Halts.
