(** * OkrHaltsP — minigzip_fuzzer's plain halts row with the exit set {0, 2}

    MgH/MgHaltsB, MgH/MgHaltsC and MgH/MgHaltsG line for line, with the node predicate [OkrExitsIn.nsafe_in okr_code]
    in place of [Nodes.nsafe] and the exit set [OkrExitsIn.okr_codes] in place of [HaltsAllowed.AnyExit.codes]:
    - [mg_must_exit_in_scfg_of_tree_fo_b_okr]: MgHaltsB's [mg_must_exit_in_scfg_of_tree_fo_b] under the stronger
      predicate ([OkrExitsIn.node_sound_cfg_in], [OkrExitsIn.exits_ok_okr], [OkrExitsIn.nrefused_sound_in]);
    - [mg_halts_core_b_okr] / [mg_halts_plain_b_okr]: MgHaltsB's [mg_halts_core_b] / [mg_halts_plain_b] with one
      more premise, [HEXITS]: every exit node of the program tree exits with 0 or 2 ([OkrExitsIn.texits_in]);
    - [mg_halts_plain_bc_okr]: MgHaltsC's [mg_halts_plain_bc] (MgH/ImplMgClosed's [mainc_closed]);
    - [mg_halts_plain_g_okr]: MgHaltsG's [mg_halts_plain_g] (MgP/MgHcallGC's [prog_mg_model_ok_GBC]). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Specs Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes RegsEquiv Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITreeFO RegsEquivFO MustExitTree MustExitTreeFO MustExitTreeFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe Stage.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore FOCoreB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Stdio Prog Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpsMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MSafeFO MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS5Call MgWClose MgS3J MgS3Fin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs ImplMg ImplMgClosed MgHalts MgHaltsB MgHaltsC MgOut MgHaltsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgHcallGC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts Require Import OkrExitsIn.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** MgHaltsB's [mg_must_exit_in_scfg_of_tree_fo_b] with the exit set {0, 2}. *)
Theorem mg_must_exit_in_scfg_of_tree_fo_b_okr : forall {R : Type} segs pc ph lim (t : itree node R)
    (Q : R -> machine_state -> Prop) en inp,
  launch_ok inp ->
  impl segs (at_node segs) t Q (ms0 segs pc ph en inp) ->
  leaves_unreachable_m nstep_fo_b t (mo0 segs lim en inp) ->
  tsafe nstep_fo_b (nsafe_in okr_code) t (mo0 segs lim en inp) ->
  ~ run_scfg_budget_refused forced_only_cfg (mkImage segs pc ph) lim en inp ->
  must_exit_in_scfg forced_only_cfg okr_codes (mkImage segs pc ph) lim en inp.
Proof.
  intros R segs pc ph lim t Q en inp Hrdr Himpl Hleaves Hsafe Hb.
  destruct en as [sp brk mb rnd]. cbn [must_exit_in_scfg]. cbv zeta.
  pose proof (init_config_run_eq segs pc ph lim (mkEntry sp brk mb rnd) inp) as EC.
  cbn [en_sp en_brk en_mmap_base en_draw] in EC. rewrite EC.
  unfold run_segments.
  apply must_exit_in_at_cfg_init_ms.
  pose proof (impl_lift segs (vdso_segments (in_kernel inp) sp mb) t Q (ms0 segs pc ph (mkEntry sp brk mb rnd) inp)
                (vdso_nonexec _ _ _) Himpl) as Himpl'.
  rewrite set_rom_ms0 in Himpl'. cbn [en_sp en_mmap_base en_draw] in Himpl'.
  eapply (tree_at_must_exit_in_cfg_b forced_only_cfg node (segs ++ vdso_segments (in_kernel inp) sp mb)
           (at_node (segs ++ vdso_segments (in_kernel inp) sp mb)) nstep_fo nexit minv (nsafe_in okr_code)
           (node_sound_cfg_in forced_only_cfg (segs ++ vdso_segments (in_kernel inp) sp mb) okr_code nstep_fo
              (nodes_sound_forced (segs ++ vdso_segments (in_kernel inp) sp mb))) okr_codes
           (exits_ok_okr (segs ++ vdso_segments (in_kernel inp) sp mb)) nrefused_fo
           (nrefused_sound_in okr_code (segs ++ vdso_segments (in_kernel inp) sp mb)) _ t _ _ _).
  - exact (conj Himpl' (conj Hleaves (conj (mo0_not_halted _ _ _ _) (conj (mo0_minv _ _ _ _ Hrdr) Hsafe)))).
  - intros Hr. apply Hb. cbn [run_scfg_budget_refused]. cbv zeta.
    first [rewrite EC | (unfold run_segments in EC; rewrite EC)].
    try unfold run_segments.
    eapply reaches_budget_refused_cfg_eqv; [| exact Hr].
    split; [cbn [cfg_ms]; apply ms_eqv_sym, init_machine_state_eqv | reflexivity].
Qed.

Section HaltsBOkr.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** MgHaltsB's [MAINC]. *)
Hypothesis MAINC : forall (CE__ : Ceiling) (RN__ : RunRnd),
  main_stmt_mm (main_model io_g drv_malloc_g drv_free_g pstage (fun _ => mret tt)
                  (run_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg) (mret 0)).
(** MgHaltsB's [HMODELB], word for word. *)
Hypothesis HMODELB : forall (CE__ : Ceiling) segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo (in_argv inp)) mo.
(** Every exit node of the program tree exits with 0 or 2. *)
Hypothesis HEXITS : forall (CE__ : Ceiling) segs mo argv,
  texits_in okr_code (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo argv).

Theorem mg_halts_core_b_okr :
  halts_core_b forced_only_cfg ShippedBudgets.lim_source okr_codes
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
  eapply mg_must_exit_in_scfg_of_tree_fo_b_okr;
    [exact (valid_input_either_channel_reader _ Hvie) | exact HIMPL | exact HL
    | exact (tsafe_in okr_code nstep_fo_b _ _ HS (HEXITS CE0 psegs _ _)) | exact Hb].
Qed.

Theorem mg_halts_plain_b_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof. apply halts_allowed_T_scfg_budgets_of_core_b. exact mg_halts_core_b_okr. Qed.

End HaltsBOkr.

Section COkr.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** MgHaltsC's [mg_halts_plain_bc] with [HEXITS]. *)
Theorem mg_halts_plain_bc_okr :
  (forall (CE__ : Ceiling) segs pc ph lim en inp,
     segs_ok segs ->
     valid_entry (mkImage segs pc ph) en inp ->
     valid_input_either inp ->
     bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
     let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
     leaves_unreachable_m nstep_fo_b (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo (in_argv inp)) mo
     /\ tsafe nstep_fo_b nsafe (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo (in_argv inp)) mo) ->
  (forall (CE__ : Ceiling) segs mo argv,
     texits_in okr_code (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo argv)) ->
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  intros HMODELB HEXITS.
  exact (mg_halts_plain_b_okr vsnprintf gfuel (mainc_closed vsnprintf gfuel) HMODELB HEXITS).
Qed.
End COkr.

Section GOkr.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis SE : forall e, zlen (gm_strerrorW e) < 2 ^ 62.
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis R2 : R2L.
Hypothesis LC : LC_MG.
Hypothesis HEXITS : forall (CE__ : Ceiling) segs mo argv,
  texits_in okr_code (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo argv).

(** MgHaltsG's [mg_halts_plain_g] with the exit set {0, 2}. *)
Theorem mg_halts_plain_g_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  apply (mg_halts_plain_bc_okr vsnprintf gfuel); [| exact HEXITS].
  intros CE__ segs pc ph lim en inp Hsegs Hve Hvi Htop.
  destruct (LC inp Hvi) as (Hc & Hp & Hd).
  exact (@prog_mg_model_ok_GBC CE__ (run_rnd_of inp (en_sp en) (en_mmap_base en) (en_draw en)) vsnprintf gfuel gm_strerrorW GFUEL SE FIN1
           FIN2 R2 pstage emit_out_mg (@mg_out_ok CE__) segs pc ph lim en inp Hsegs Hve Hvi Hc Hp Hd Htop).
Qed.
End GOkr.
