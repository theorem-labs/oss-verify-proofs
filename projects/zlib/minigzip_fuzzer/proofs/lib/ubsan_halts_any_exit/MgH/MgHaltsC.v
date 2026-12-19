(** * MgH.MgHaltsC — minigzip_fuzzer's plain halts row with the machine side CLOSED (       , 2026-11-03; TL 19:05Z
      item 1 / 19:58Z item 3)

    MgH/MgHalts' and MgH/MgHaltsB's [MAINC] is MgH/ImplMgClosed's [mainc_closed] (       's MgDrvMain over the sealed
    main model, MgDrvTarget's [rtarget_run_mg_ok], the kit's closed callees). So:
    - [mg_halts_plain_c]: the row from MgHalts' model premises (HCALL, OUT, FSINV) alone;
    - [mg_halts_plain_bc]: the row from MgHaltsB's HMODELB alone (            's [prog_mg_model_ok_FB]'s conclusion,
      which rests on HFILE_b). NEW. *)

From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence HaltsAllowed.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Run.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import ITree Nodes Image Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad MSafe Prog Driver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzOps.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzH Require Import GzioNodesFO GzioNodesFOB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzProg GzOpsMg GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzM Require Import MSafeFO MOwn MDriver.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgH Require Import MgHarness MgDrvDefs ImplMg ImplMgClosed MgHalts MgHaltsB.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgP Require Import MgProg MgHrun.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Src_zlib_minigzip_fuzzer_repro.
(*        m28 (#2049): launch clauses 2 and 3 in Lib/WalkSafe's form *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import WalkSafe.
Import ListNotations.
Open Scope Z_scope.

Section C.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

Theorem mg_halts_plain_c : forall (fsinv : Fs -> Prop),
  (forall (CE__ : Ceiling) Y d, Forall (fun b => 0 <= b < 256) d ->
     mspec_fo (hinvM fsinv Y) (mg_fuzz_one (gr_opsMg vsnprintf) gfuel gm_strerrorW d)
       (fun rc s mo => hinvM fsinv Y s mo /\ (rc = 0 \/ rc = -1))) ->
  (forall (CE__ : Ceiling) X F FS l, (l = [48; 10] \/ l = [45; 49; 10]) ->
     mspec_fo (own_k X F FS) (emit_out_mg l) (fun _ => own_k X F FS)) ->
  (forall inp, valid_input inp -> fsinv (in_fs inp)) ->
  (*        m28 (#2049): launch clauses 3 and 2 from a valid input (MgHalts m27's LAUNCH23), a premise until #2049's
     final head gives them from Run.valid_image *)
  (forall inp, valid_input inp -> cwd_off_rootb (in_cwd inp) = true /\ links_off_proc_sysb (in_fs inp) = true) ->
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  intros fsinv HCALL OUT FSINV LAUNCH23.
  exact (mg_halts_plain vsnprintf gfuel fsinv (mainc_closed vsnprintf gfuel) HCALL OUT FSINV LAUNCH23).
Qed.

Theorem mg_halts_plain_bc :
  (forall (CE__ : Ceiling) segs pc ph lim en inp,
     segs_ok segs ->
     valid_entry (mkImage segs pc ph) en inp ->
     valid_input_either inp ->
     bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
     let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
     leaves_unreachable_m nstep_fo_b (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo (in_argv inp)) mo
     /\ tsafe nstep_fo_b nsafe (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs pstage mo (in_argv inp)) mo) ->
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Src_zlib_minigzip_fuzzer_repro.M.loaded_segments Src_zlib_minigzip_fuzzer_repro.M.init_pc
             Src_zlib_minigzip_fuzzer_repro.M.phdrs).
Proof.
  intros HMODELB.
  exact (mg_halts_plain_b vsnprintf gfuel (mainc_closed vsnprintf gfuel) HMODELB).
Qed.
End C.
