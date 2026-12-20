(** * MgH.MgHaltsB — minigzip_fuzzer's plain halts row with the model side over the node relation LESS budget-refused
      alloc steps (       , 2026-11-03; TL 19:05Z item 3, HFILE route (a))

    MgH/MgHalts with the target's budget premise kept (FO/FOCoreB's [halts_core_b]), so the model side's tree facts
    are over GzH/GzioNodesFOB's [nstep_fo_b] (an alloc grant the budget does not refuse; the lps fact that such a
    grant succeeds is on the model side, which is where HFILE goes):
    - [mg_must_exit_in_scfg_of_tree_fo_b]: MgHalts' [mg_must_exit_in_scfg_of_tree_fo] over [nstep_fo_b], from
      [~ run_scfg_budget_refused] (Lib/MustExitTreeFOB's [tree_at_must_exit_in_cfg_b] at [nodes_sound_forced] and
      GzioNodesFOB's [nodes_refused_sound]; the premise moved from lps' initial machine state to [ms0] across
      RegsEquiv's [init_machine_state_eqv]);
    - [mg_halts_core_b] / [mg_halts_plain_b]: the issued row, from [MAINC] (MgHalts') and [HMODELB] (r2: exactly
                  's MgP/MgHcallB [prog_mg_model_ok_FB] conclusion, which rests on HFILE_b). NEW. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITreeFO RegsEquivFO MustExitTree MustExitTreeFO MustExitTreeFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore FOCoreB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpsMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MSafeFO MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs ImplMg MgHalts.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** A node tree's three facts over [nstep_fo_b], under the budget premise, give [must_exit_in_scfg] at forced_only. *)
Theorem mg_must_exit_in_scfg_of_tree_fo_b : forall {R : Type} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp,
  launch_ok inp ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep_fo_b t (mo0 segs lim en inp) ->
  tsafe nstep_fo_b nsafe t (mo0 segs lim en inp) ->
  ~ run_scfg_budget_refused forced_only_cfg (mkImage segs pc ph) lim en inp ->
  must_exit_in_scfg forced_only_cfg AnyExit.codes (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp Hrdr Himpl Hleaves Hsafe Hb.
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
  eapply (tree_at_must_exit_in_cfg_b forced_only_cfg node (segs ++ vdso_segments (in_kernel inp) sp mb)
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep_fo nexit minv nsafe
           (nodes_sound_forced (segs ++ vdso_segments (in_kernel inp) sp mb)) AnyExit.codes
           (mg_nodes_exits_ok (segs ++ vdso_segments (in_kernel inp) sp mb)) nrefused_fo
           (nodes_refused_sound (segs ++ vdso_segments (in_kernel inp) sp mb)) _ t _ _ _).
  - exact (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ Hrdr) Hsafe)))).
  - intros Hr. apply Hb. cbn [run_scfg_budget_refused]. cbv zeta.
    first [rewrite EC | (unfold run_segments in EC; rewrite EC)].
    try unfold run_segments.
    eapply reaches_budget_refused_cfg_eqv; [| exact Hr].
    split; [cbn [cfg_ms]; apply ms_eqv_sym, init_machine_state_eqv | reflexivity].
Qed.

Section HaltsB.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** MgHalts' [MAINC] (MgH/ImplMgClosed's [mainc_closed] gives it). *)
Hypothesis MAINC : forall (CE__ : Ceiling) (RN__ : RunRnd),
  main_stmt_mm (main_model io_g drv_malloc_g drv_free_g pstage (fun _ => mret tt)
                  (run_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg) (mret 0)).
(** The model side over [nstep_fo_b], at every ceiling:             's MgP/MgHcallB [prog_mg_model_ok_FB]'s
    conclusion, word for word (r2: no file-system premise; TL 19:58Z item 3). In a tree with             's S3 files it
    is [fun CE__ => @prog_mg_model_ok_FB CE__ vsnprintf gfuel gm_strerrorW SE FIN1 FIN2 OB R2 TD_gzread TD_gzwrite
    TD_gzclose_r TD_gzclose_w HFILE_b pstage emit_out_mg OUT], so HFILE_b is the one model premise left. *)
Hypothesis HMODELB : forall (CE__ : Ceiling) segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo (in_argv inp)) mo.

Theorem mg_halts_core_b :
  halts_core_b forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage psegs Src_zlib_minigzip_fuzzer_repro.M.init_pc Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  intros en inp Hve Hvi Hb.
  set (lim := ShippedBudgets.lim_source) in *.
  set (mo := mo0 psegs lim en inp).
  pose (CE0 := ceiling_of_sp (bv_unsigned (en_sp en))).
  pose proof (impl_mg_from_main en inp mo (fun CE__ => @gr_opsMg CE__ vsnprintf) gfuel gm_strerrorW emit_out_mg
                (MAINC CE0) (gfd_ok_init psegs (segments_reserved psegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) Hve Hvi) as HIMPL.
  pose proof (valid_input_either_of_valid_input _ Hvi) as Hvie.
  pose proof (valid_input_va_size _ Hvi) as HSv.
  pose proof (HMODELB CE0 psegs _ _ lim en inp mg_segs_ok Hve Hvie
                (mg_run_ceiling_eq _ _ _ en inp HSv Hve)) as [HL HS].
  eapply mg_must_exit_in_scfg_of_tree_fo_b;
    [exact (valid_input_either_channel_reader _ Hvie) | exact HIMPL | exact HL | exact HS | exact Hb].
Qed.

Theorem mg_halts_plain_b :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof. apply halts_allowed_T_scfg_budgets_of_core_b. exact mg_halts_core_b. Qed.

End HaltsB.
