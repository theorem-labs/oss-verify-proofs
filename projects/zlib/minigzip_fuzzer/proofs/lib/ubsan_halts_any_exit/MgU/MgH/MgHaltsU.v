(** * MgU.MgH.MgHaltsU — minigzip_fuzzer's UBSan HALTS row, statement-first (       , H-ubsan, 2026-11-04; TL 02:36Z
      item 1)

    The UBSan twin of        's plain row (MgH/MgHaltsB [mg_halts_plain_b], MgH/MgHaltsG [mg_halts_plain_g] /
    [mg_halts_plain_r2l], MgH/MgHaltsH, MgH/MgHaltsI [mg_halts_plain_row]), at the graded UBSan statement's type
    ([halts_allowed_T_scfg_budgets] at [forced_only_cfg] (= the statement's [HaltsCfgForcedOnly.cfg] by definition),
    [ShippedBudgets.lim_source], [AnyExit.codes], over [Tgt_minigzip_fuzzer_ubsan]):
    - the machine side: MgU/MgH/ImplMg's [impl_mg_from_main] at MU with MgU/MgH/ImplMgClosed's [mainc_closed], so the
      one machine premise is H-ubsan's [U6_PREM] (MgU/MgH/MgUPrem);
    - the model side: the plain row's own, which is generic in the image and the stage:             's MgP/MgHcallGC
      [prog_mg_model_ok_GBC] at [usegs] / [ustage_mg] (its [rstage] is a Variable), with the same plugs as MgHaltsG
      (GFUEL := [mg_gfuel], SE := [mg_se], FIN1 / FIN2 := [fin1T_ok] / [fin2T_ok], OUT := [mg_out_ok]);
    - the forced-only shell: MgHaltsB's [mg_must_exit_in_scfg_of_tree_fo_b] (generic in the image).
    [mg_halts_ubsan_r2l : forall vsnprintf, U6_PREM -> R2L -> <the row>].  R2L is the plain row's last model premise:
           's MgHaltsH / MgHaltsI close it in mgr4 as [conj r2j2_ok MgR2RT.r2rt] (pc-inflate's        ), image-free,
    so in a tree that holds those files the row is [U6_PREM -> <the row>].  No Axiom, no Admitted.  NEW. *)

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
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.MgH Require MgUPrem ImplMg ImplMgClosed.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.World Require Import Tgt_minigzip_fuzzer_ubsan.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(** MU's segments are well formed (MgHalts' [mg_segs_ok] at [usegs]). *)
Lemma mg_usegs_ok : MDriver.segs_ok usegs.
Proof.
  unfold MDriver.segs_ok. split; [| split]; vm_compute; first [reflexivity | intro H; discriminate H].
Qed.

Section HaltsBU.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.

(** The machine side: H-ubsan's U6 premise (MgU/MgH/MgUPrem). *)
Hypothesis HU6 : MgU.MgH.MgUPrem.U6_PREM.
(** The model side over [nstep_fo_b], at every ceiling: MgHaltsB's [HMODELB] at MU's stage [ustage_mg]. *)
Hypothesis HMODELBU : forall (CE__ : Ceiling) segs pc ph lim en inp,
  segs_ok segs ->
  valid_entry (mkImage segs pc ph) en inp ->
  valid_input_either inp ->
  bv_unsigned (en_sp en) - stack_max_size = alloc_ceiling ->
  let mo := with_vdso (Vdso.vdso_run_init (StackLayout.ed_vdso (en_draw en))) (init_model (segments_reserved segs) (en_brk en) (en_mmap_base en) (en_sp en) lim inp) in
  leaves_unreachable_m nstep_fo_b (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs ustage_mg mo (in_argv inp)) mo
  /\ tsafe nstep_fo_b nsafe (prog_mg (gr_opsMg vsnprintf) gfuel gm_strerrorW emit_out_mg segs ustage_mg mo (in_argv inp)) mo.

Theorem mg_halts_core_bu :
  halts_core_b forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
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
  pose proof (HMODELBU CE0 usegs _ _ lim en inp mg_usegs_ok Hve Hvie
                (mg_run_ceiling_eq _ _ _ en inp HSv Hve)) as [HL HS].
  eapply mg_must_exit_in_scfg_of_tree_fo_b;
    [exact (valid_input_either_channel_reader _ Hvie) | exact HIMPL | exact HL | exact HS | exact Hb].
Qed.

Theorem mg_halts_ubsan_b :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc
             Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof. apply halts_allowed_T_scfg_budgets_of_core_b. exact mg_halts_core_bu. Qed.
End HaltsBU.

Section GU.
Variable vsnprintf : list Z -> list gz_arg -> option (list Z).
Variable gfuel : nat.
Hypothesis HU6 : MgU.MgH.MgUPrem.U6_PREM.
(** MgHaltsG's model premises, word for word. *)
Hypothesis GFUEL : 2 ^ 62 + 4 <= Z.of_nat gfuel.
Hypothesis SE : forall e, zlen (gm_strerrorW e) < 2 ^ 62.
Hypothesis FIN1 : FIN1T.
Hypothesis FIN2 : FIN2T.
Hypothesis R2 : R2L.
(** MgH/MgHaltsG's three launch clauses of every input. *)
Hypothesis LC : LC_MG.

Theorem mg_halts_ubsan_g :
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc
             Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof.
  apply (mg_halts_ubsan_b vsnprintf gfuel HU6).
  intros CE__ segs pc ph lim en inp Hsegs Hve Hvi Htop.
  destruct (LC inp Hvi) as (Hc & Hp & Hd).
  exact (@prog_mg_model_ok_GBC CE__ (run_rnd_of inp (en_sp en) (en_mmap_base en) (en_draw en)) vsnprintf gfuel gm_strerrorW GFUEL SE FIN1
           FIN2 R2 ustage_mg emit_out_mg (@mg_out_ok CE__) segs pc ph lim en inp Hsegs Hve Hvi Hc Hp Hd Htop).
Qed.
End GU.

(** THE UBSAN HALTS ROW from H-ubsan's U6 premise and the plain row's R2L (closed in mgr4:        's MgHaltsH /
    MgHaltsI, [conj r2j2_ok MgR2RT.r2rt]).  The model's vsnprintf is never called by minigzip's harness. *)
Theorem mg_halts_ubsan_r2l : forall (vsnprintf : list Z -> list gz_arg -> option (list Z)),
  MgU.MgH.MgUPrem.U6_PREM -> R2L -> LC_MG ->
  HaltsAllowed.halts_allowed_T_scfg_budgets forced_only_cfg ShippedBudgets.lim_source AnyExit.codes
    (mkImage Tgt_minigzip_fuzzer_ubsan.M.loaded_segments Tgt_minigzip_fuzzer_ubsan.M.init_pc
             Tgt_minigzip_fuzzer_ubsan.M.phdrs).
Proof.
  intros vsnprintf HU6 R2 LC.
  exact (mg_halts_ubsan_g vsnprintf (Z.to_nat (2 ^ 62 + 4)) HU6 mg_gfuel mg_se fin1T_ok fin2T_ok R2 LC).
Qed.
