(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main.v, SHA-256
   4f9e95351a7d4e10beed40161194143daecde77fa384f60e71d8a85ec300a95d; loads name the new library's files; tactic settings
   that came from other files are Local lines; names the joined files without a walk for the modules that stand there
   now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main.v, SHA-256
   3fbc90ac24dd82f4470c522f4b8f318788c9a7a4df9fd19943be3ba7ad54dc2f; with the module paths of this target. *)
From Stdlib Require Import ZArith List Lia Bool Permutation Strings.String.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require SysStepAndMonadX
  ITree Nodes Decode Arr MemAnd3More InitMem.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  SysStepAndMonadX.MonadX MemAnd3More.Bytes InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More Printf_piecesAnd4More FmtFpAnd2More F_fmt_fp_lib.
Import SFW1_lemmasAnd2More.DrvAgree Printf_piecesAnd4More.Keeps FmtFpAnd2More.FmtFp F_fmt_fp_lib
  Printf_piecesAnd4More.Printf_fmts Printf_piecesAnd4More.Printf_pieces.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim STree
  StdioAnd5More AsanProgDepsAnd2More Prog AsanCtrl AsanEmbed.
Import Prelim STree StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver AsanProgDepsAnd2More.Adapter
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.ProgA AsanProgDepsAnd2More.AsanProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import CTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require RSimAnd8More
  CRSimAnd7More.
Import RSimAnd8More.CMonad RSimAnd8More.CMonadX CRSimAnd7More.ProgAC.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF Shadow.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface.
Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  Stdio_kitAndRtCells.
Import Stdio_kitAndRtCells.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_2.
Import C8_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  AProtoAnd2More.
Import AProtoAnd2More.AProto.
Import C8_Iface.AProto.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More.
Import BothRuntimeState_general2And3More.ABase_general.ABase BothStatementsAndWalkKit.AMalloc_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothRuntimeState_factsAnd2More.
Import BothRuntimeState_factsAnd2More.BothStatementsAndWalkKit_facts.AUri_kit BothStatementsAndWalkKit.AUri_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  AHarness_iface F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  StdioFiles.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit.
Import C8_2.Stdio_kit2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  Stdio_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndOutput.
Import BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require BothWalks.
Import BothWalks.C8_9.I_printf_formats.
Import C8_2.I_read.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothMemoryFunctionsAndOutput.
Import BothMemoryFunctionsAndOutput.I_memcpy.
Import C8_2.I_memcpy.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  F_tlsgaAnd5More AD_kit AD_ctx AD_diagAnd2More AD_main_B2 AD_main_B3 AD_main_B4 AD_main_CAndAD_main_D AD_target_run
  AMain_asm.
Import F_tlsgaAnd5More.ADriver_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_kit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_ctx
  AD_diagAnd2More.AD_diag AD_diagAnd2More.AD_main_A AD_diagAnd2More.AD_main_B1
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B3
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B4
  AD_main_CAndAD_main_D.AD_main_C AD_main_CAndAD_main_D.AD_main_D
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_target_run
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AMain_asm.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  CProtoAnd2More.
Import CProtoAnd2More.CProto CProtoAnd2More.CProtoX.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only Require Import
  BothMain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AsanHandoff_general.
Import AsanHandoff_general.AsanHandoff.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.Spec Require Import AsanHandoffBoth.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SFModel_generalAndF_memset_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  AD_main_B2_facts2.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_FastStepsAndStepDiet MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.

Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ZifyLit.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Import AD_main_B2_facts2.AD_main.
Section CANSEC1. Context {rc : runConstT}.
Local Lemma implMAC_liftA : forall {X} RNG (m : @StdioAnd5More.Monad.M APS X) s Q ms, implMA RNG m s Q ms -> implMAC RNG
  (clift m) s Q ms.
Proof. intros X RNG m s Q ms H. apply implMAC_lift. exact H. Qed.
Section Main.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Variables (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word) (L : alayout).
  Hypothesis RSTK_lo : r_lo RSTK <= ALO usp.
  Hypothesis RSTK_hi : usp + -128 <= r_hi RSTK.
  Hypothesis RSTK_rlo : ATOP <= r_rlo RSTK.
  Hypothesis USP16 : usp mod 16 = 0.
  Hypothesis USPLO : ATOP + 8388608 <= usp.
  Hypothesis USPHI : usp + 24 <= 2^47.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv CI.
  Hypothesis CI_WF : forall iv, In iv CI -> 0 <= fst iv.
  Hypothesis HT : 0 < TID < 4194304.
  Hypothesis SPG : usp = al_sp0 L.
  Hypothesis BOT : ATOP + 4096 <= ALO usp.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (argv : list (list byte)) (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region).
  Hypothesis VARGV : valid_argv argv.
  Notation argc := (Z.of_nat (length argv)).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; 0x8c6f0] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; 0x8c744] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; 0x8c768] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; 0x8c898] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; 0x8c9d0] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; 0x8ca64] (al_U L).
  Hypothesis UM0 : In [AMALLOC_PC] (al_U L).
  Hypothesis UF0 : In [AFREE_PC] (al_U L).

  Notation ioS := (ioA AAllocAsan).
  Notation AENTRY' := (AENTRY AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AP1' := (AP1 AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation POSTB' j8 := (POSTB AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 j8).
  Hypothesis HUL : HU L.

  Let TRUN : atarget_run_stmtA AI rng_fs :=
    atarget_run_proofA AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN.

  Lemma amain_from_P1 : argc = 2 -> forall RNG st ms, AP1' RNG st ms ->
    implMAC RNG (cmbind (clift (read_all ioS amalloc_M afree_M ASTAGE arg1))
                        (fun ra => match ra with RdExit => cmret 2 | RdDone buf content => main_rest buf content end)) st RQEXIT ms.
  Proof.
    intros E2 RNG st ms HP1.
    destruct HP1 as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc & mm & j8 & -> & BA & SOI & RK & AH & ARG & RG & U8 & FRM & SJ).
    eapply implMAC_lift_bindA with (Q1 := POSTB' j8).
    { eapply (amain_read_all AI rng_fs); eassumption. }
    cbv beta. intros ra s' RNG' ms' PB. destruct ra as [|buf content]; cbn [POSTB] in PB.
    - apply implMAC_ret. apply evtF_done. exact PB.
    - eapply (phaseC AI rng_fs); try eassumption.
      intros DATA A cap cw Lc cfg sc s1 RNG1 ms1 HC R0. rewrite HC.
      eapply (phaseDE AI rng_fs); eassumption.
  Qed.

  Theorem amain_proofA : forall RNG st ms, AENTRY' RNG st ms ->
    implMAC RNG (CRSimAnd7More.DriverC.main_model ioS amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runAC
      AAllocAsan) (alloc_countA AAllocAsan) (argv_Z argv)) st
           (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.
  Proof.
    intros RNG st ms AM.
    destruct (Z.eq_dec argc 2) as [E2|NE2].
    2: {
         unfold CRSimAnd7More.DriverC.main_model. unfold argv_Z at 1. rewrite length_map.
         replace (argc =? 2) with false by (symmetry; apply Z.eqb_neq; exact NE2). cbn [negb].
         apply implMAC_liftA. eapply (amain_usage AI rng_fs); eassumption. }
    rewrite (main_model_eq argv E2).
    eapply implMAC_mono with (Q := RQEXIT); [| intros code s' RNG' ms' H; exact H].
    eapply implMAC_evtF with (P := AP1' RNG st).
    { eapply (amain_to_P1 AI rng_fs); try eassumption. intros ms' H. apply evtF_done. exact H. }
    cbv beta. intros ms' H. exact (amain_from_P1 E2 RNG st ms' H).
  Qed.
End Main.


Definition apat_mainA (AI : AMallocIface) (rng_fs : alayout -> footprint -> Prop)
    (L : alayout) (RNG : footprint) (inp : ProcInput) (s : APS) (ms : machine_state) : Prop :=
  exists (usp TID : Z) (S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 : word) (RSTK : region) (canary : word)
         (P0 P1 : Z) (slack0 slack1 : list byte) (RA0 RA1 : region),
       r_lo RSTK <= ALO usp /\ usp + -128 <= r_hi RSTK /\ ATOP <= r_rlo RSTK
    /\ usp mod 16 = 0 /\ ATOP + 8388608 <= usp /\ usp + 24 <= 2^47
    /\ 0 < TID < 4194304 /\ usp = al_sp0 L /\ ATOP + 4096 <= ALO usp
    /\ In [AMALLOC_PC; 0x8c6f0] (al_U L) /\ In [AMALLOC_PC; 0x8c744] (al_U L) /\ In [AFREE_PC; 0x8c768] (al_U L)
    /\ In [AFREE_PC; 0x8c898] (al_U L) /\ In [AMALLOC_PC; 0x8c9d0] (al_U L) /\ In [AFREE_PC; 0x8ca64] (al_U L)
    /\ In [AMALLOC_PC] (al_U L) /\ In [AFREE_PC] (al_U L) /\ HU L
    /\ valid_argv (in_argv inp)
    /\ AENTRY AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L (in_argv inp) P0 P1 slack0 slack1 RA0 RA1 RNG s ms.

Section Packed.
  Variable AI : AMallocIface.
  Variable rng_fs : alayout -> footprint -> Prop.
  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv (aci AI).
  Hypothesis CI_WF : forall iv, In iv (aci AI) -> 0 <= fst iv.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis ASHENV : ashenv_law AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.

  Theorem amain_packed : forall L RNG inp s0 ms,
    apat_mainA AI rng_fs L RNG inp s0 ms ->
    implMAC RNG (CRSimAnd7More.DriverC.main_model (ioA AAllocAsan) amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan)
      (runAC AAllocAsan)
                                   (alloc_countA AAllocAsan) (argv_Z (in_argv inp))) s0
           (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.
  Proof.
    intros L RNG inp s0 ms HP.
    destruct HP as (usp & TID & S0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & RSTK & canary & P0 & P1 & slack0 & slack1 & RA0 & RA1
                    & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & HUL & VARGV & AM).
    eapply (amain_proofA AI rng_fs); eassumption.
  Qed.

  Corollary adrv_of_walks : forall (A0 : (nat -> Z) -> alw),
    (forall en inp w V m ms mo,
       valid_entry (mkImage bsegs b_init_pc b_phdrs) en inp -> valid_input_either inp -> bmain_open en inp w V m ms mo ->
       atop_of (en_sp en) = ATOP ->
       exists L, apat_mainA AI rng_fs L (AMain_asm.RNG0 A0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms) ->
    adrv_stmt A0.
  Proof. intros A0 APAT. exact (adrv_of_parts A0 (apat_mainA AI rng_fs) APAT amain_packed). Qed.
End Packed.
End CANSEC1.
