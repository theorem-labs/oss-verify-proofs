(** * OkrHaltsU — minigzip_fuzzer's UBSan halts row with the exit set {0, 2}

    MgU/MgH/MgHaltsU line for line, with the node predicate [OkrExitsIn.nsafe_in okr_code] and the exit set
    [OkrExitsIn.okr_codes] (OkrHaltsP's [mg_must_exit_in_scfg_of_tree_fo_b_okr]), and one more premise of the model
    side, [HEXITS]: every exit node of the program tree at the UBSan build's read stage exits with 0 or 2. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence MustExit HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Exec ITree Nodes RegsEquiv Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITreeFO RegsEquivFO MustExitTree MustExitTreeFO MustExitTreeFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import TopLevel.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.FO Require Import FOCore FOCoreB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Prelim Monad MSafe Prog Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOblMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MSafeFO MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS3J MgWClose MgS3Fin.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs MgOut MgHalts MgHaltsB MgHaltsG.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgHcallGC.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgUPrem ImplMg ImplMgClosed MgHaltsU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts Require Import OkrExitsIn OkrHaltsP.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Section HaltsBUOkr.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Hypothesis HU6 : MgU.MgH.MgUPrem.U6_PREM.
(** MgU/MgH/MgHaltsU's [HMODELBU], word for word. *)
Hypothesis HMODELBU : forall (CE__ : Ceiling) segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs ustage_mg mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs ustage_mg mo (in_argv inp)) mo.
(** Every exit node of the program tree at the UBSan build's read stage exits with 0 or 2. *)
Hypothesis HEXITS : forall (CE__ : Ceiling) segs mo argv,
  texits_in okr_code (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs ustage_mg mo argv).

Theorem mg_halts_core_bu_okr :
  halts_core_b forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage usegs Tgt_minigzip_fuzzer_ubsan.M.init_pc Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof.
  intros en inp Hve Hvi Hb.
  set (lim := ShippedBudgets.lim_source) in *.
  set (mo := mo0 usegs lim en inp).
  pose (CE0 := ceiling_of_sp (bv_unsigned (en_sp en))).
  pose proof (MgU.MgH.ImplMg.impl_mg_from_main en inp mo (fun CE__ => @gr_opsMg CE__ vsnprintf) gfuel gm_strerrorW
                emit_out_mg (MgU.MgH.ImplMgClosed.mainc_closed vsnprintf gfuel HU6 CE0)
                (gfd_ok_init usegs (segments_reserved usegs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) Hve Hvi) as HIMPL.
  pose proof (valid_input_either_of_valid_input _ Hvi) as Hvie.
  pose proof (valid_input_va_size _ Hvi) as HSv.
  pose proof (HMODELBU CE0 usegs _ _ lim en inp MgU.MgH.MgHaltsU.mg_usegs_ok Hve Hvie
                (mg_run_ceiling_eq _ _ _ en inp HSv Hve)) as [HL HS].
  eapply mg_must_exit_in_scfg_of_tree_fo_b_okr;
    [exact (valid_input_either_channel_reader _ Hvie) | exact HIMPL | exact HL
    | exact (tsafe_in okr_code nstep_fo_b _ _ HS (HEXITS CE0 usegs _ _)) | exact Hb].
Qed.

Theorem mg_halts_ubsan_b_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc
             Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof. apply halts_allowed_T_scfg_budgets_of_core_b. exact mg_halts_core_bu_okr. Qed.
End HaltsBUOkr.

Section GUOkr.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis HU6 : MgU.MgH.MgUPrem.U6_PREM.
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis SE : forall e, zlen (gm_strerrorW e) < 2 ^ 62.
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis R2 : R2L.
Hypothesis LC : LC_MG.
Hypothesis HEXITS : forall (CE__ : Ceiling) segs mo argv,
  texits_in okr_code (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs ustage_mg mo argv).

Theorem mg_halts_ubsan_g_okr :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source okr_codes
    (mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc
             Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof.
  apply (mg_halts_ubsan_b_okr vsnprintf gfuel HU6); [| exact HEXITS].
  intros CE__ segs pc ph lim en inp Hsegs Hve Hvi Htop.
  destruct (LC inp Hvi) as (Hc & Hp & Hd).
  exact (@prog_mg_model_ok_GBC CE__ (run_rnd_of inp (en_sp en) (en_mmap_base en) (en_draw en)) vsnprintf gfuel gm_strerrorW GFUEL SE FIN1
           FIN2 R2 ustage_mg emit_out_mg (@mg_out_ok CE__) segs pc ph lim en inp Hsegs Hve Hvi Hc Hp Hd Htop).
Qed.
End GUOkr.
