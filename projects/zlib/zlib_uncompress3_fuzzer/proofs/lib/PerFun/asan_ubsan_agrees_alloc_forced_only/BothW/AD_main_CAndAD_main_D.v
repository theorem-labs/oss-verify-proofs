(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main_B4.v, SHA-256
   77ce28f736e6dc4af5e39209690965d9312df6c1572e733fccc8721e52226e35 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main_C.v, SHA-256
   b5e94ee77f1bfa449a84d16e712cea6160fa16fec8bd73c54da74f50b83db4ce; 2 files joined in one, each a module with its old
   name; loads name the new library's files; tactic settings that came from other files are Local lines; names the
   joined files without a walk for the modules that stand there now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main_CAndAD_main_B4.v,
   SHA-256 124d196eb346f9899b41e881fe6ee9425d7cfe403c77e5e3816a0e7645b5489d and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main_D.v, SHA-256
   be43d5bae49c385eac466e7beee9f71b53829ed97aa2f8c510243afb8ad525dd; 2 modules of those files joined in this one;
   lemmas, definitions and tactics that nothing uses left out; loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AD_main_CAndAD_main_D.v,
   SHA-256 5cc5f7c66c66f6d2d4dfaa8b10880567d6b5d88c9b25a25506b4285484b26a49; with the module paths, addresses and sizes
   of this target. *)
(* 2 modules, each named after the file that it was; other files name them AD_main_CAndAD_main_D.<module>: AD_main_C,
   AD_main_D. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals SysStepAndMonadX ITree Nodes Decode Arr MemAnd3More InitMem CTree LiaTuning ZifyLit
  MachineSteps_FastStepsAndStepDiet.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More Printf_piecesAnd4More FmtFpAnd2More F_fmt_fp_lib STRW_memsetAndRunDraw SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim STree
  StdioAnd5More AsanProgDepsAnd2More Prog AsanCtrl AsanEmbed RSimAnd8More CRSimAnd7More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  ITreeA
  NodesAAndSysStepF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  ABase
  Stdio_kitAndRtCells AProtoAnd2More BothStatementsAndWalkKit BothRuntimeState_factsAnd2More AHarness_iface F_syscalls
  StdioFiles Stdio_iface BothStatementsAndOutput MonadF BothMemoryFunctionsAndOutput F_tlsgaAnd5More AD_kit AD_ctx
  AD_diagAnd2More AD_main_B2 AD_main_B3 AD_main_B4 CProtoAnd2More AD_main_B2_facts2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_2 BothWalks C8_2_facts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C8_Iface_general KitCore_general AsanStatementsAndWalkKit_general AD_main_C_generalAnd6More C78_general3And7More
  SFModel_generalAndF_memset_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module AD_main_C.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  SysStepAndMonadX.MonadX MemAnd3More.Bytes InitMem.
Import SFW1_lemmasAnd2More.DrvAgree Printf_piecesAnd4More.Keeps FmtFpAnd2More.FmtFp F_fmt_fp_lib
  Printf_piecesAnd4More.Printf_fmts Printf_piecesAnd4More.Printf_pieces.
Import Prelim STree StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver AsanProgDepsAnd2More.Adapter
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.ProgA AsanProgDepsAnd2More.AsanProgDeps.
Import CTree.
Import RSimAnd8More.CMonad RSimAnd8More.CMonadX CRSimAnd7More.ProgAC.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.
Import C8_Iface.AProto.
Import BothRuntimeState_general2And3More.ABase_general.ABase C8_Iface_general.ABase KitCore_general.ABase
  BothStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_general.AUri_kit BothRuntimeState_factsAnd2More.BothStatementsAndWalkKit_facts.AUri_kit
  BothStatementsAndWalkKit.AUri_kit.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AHarness_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles.
Import C8_2.StdioFiles.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit.
Import C8_2.Stdio_kit2.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface.
Import BothStatementsAndOutput.F_printf_iface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
Import AProtoAnd2More.Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats.
Import C8_2.I_read.
Import BothMemoryFunctionsAndOutput.I_memcpy.
Import C8_2.I_memcpy.
Import C8_2_facts.AF_atexit.
Import AD_main_C_generalAnd6More.AD_main_C_general.AD_main_A.
Import AD_main_C_generalAnd6More.AD_main_C_general.AD_main_B1.
Import F_tlsgaAnd5More.ADriver_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_kit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_ctx
  AD_diagAnd2More.AD_diag AD_diagAnd2More.AD_main_A AD_diagAnd2More.AD_main_B1
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B3
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B4.
Import CProtoAnd2More.CProto CProtoAnd2More.CProtoX.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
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

Import C78_general3And7More.AD_target_run_general.AD_target_run.
Notation gpv := (Z_to_bv 64 0x10800).
Notation tpv := (Z_to_bv 64 ATP).





Import AD_main_B2_facts2.AD_main AD_main_C_generalAnd6More.AD_main_C_general.AD_main_C.
Section CANSEC1. Context {rc : runConstT}.
Local Lemma implMAC_liftA : forall {X} RNG (m : @StdioAnd5More.Monad.M APS X) s Q ms, implMA RNG m s Q ms -> implMAC RNG
  (clift m) s Q ms.
Proof. intros X RNG m s Q ms H. apply implMAC_lift. exact H. Qed.

Lemma signed_byte : forall b : byte, bv_signed b = sx8 (bv_unsigned b).
Proof.
  intros b. pose proof (byte_range b) as R. unfold bv_signed, sx8. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  cbn -[bv_unsigned Z.modulo Z.add Z.sub Z.ltb Z.mul]. change (2 ^ 8 / 2) with 128. change (2 ^ 8) with 256.
  destruct (Z.ltb_spec (bv_unsigned b) 128).
  - rewrite Z.mod_small; lia.
  - replace (bv_unsigned b + 128) with ((bv_unsigned b - 128) + 1 * 256) by lia. rewrite Z_mod_plus_full. rewrite Z.mod_small; lia.
Qed.

Lemma list6 : forall (l : list byte), (6 <= length l)%nat -> exists d0 d1 d2 d3 d4 d5 r, l = d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: r.
Proof.
  intros l H. destruct l as [|d0 [|d1 [|d2 [|d3 [|d4 [|d5 r]]]]]]; cbn in H; try lia. do 7 eexists. reflexivity.
Qed.
Lemma skipn4 : forall (l : list byte) n, (n + 4 <= length l)%nat -> exists q0 q1 q2 q3 r, skipn n l = q0 :: q1 :: q2 :: q3 :: r.
Proof.
  intros l n H. pose proof (length_skipn n l) as L.
  destruct (skipn n l) as [|q0 [|q1 [|q2 [|q3 r]]]]; cbn in L; try lia. do 5 eexists. reflexivity.
Qed.
Lemma le16_cons : forall d0 d1 (r : list byte), le16 (map bv_unsigned (d0 :: d1 :: r)) = bv_unsigned d0 + bv_unsigned d1 * 256.
Proof. intros. reflexivity. Qed.
Lemma le32_cons : forall q0 q1 q2 q3 (r : list byte),
  le32 (map bv_unsigned (q0 :: q1 :: q2 :: q3 :: r)) = bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216.
Proof. intros. reflexivity. Qed.
Lemma znth2_cons : forall d0 d1 d2 (r : list byte), znth (map bv_unsigned (d0 :: d1 :: d2 :: r)) 2 = bv_unsigned d2.
Proof. intros. reflexivity. Qed.

Lemma cfg15_Z : forall u0 u1, 0 <= u0 < 256 -> 0 <= u1 < 256 ->
  Z.lor (Z.shiftr (Z.land (Z.shiftl ((sx8 u1) mod 2^64) 57) 18446744073709551615) 49) u0 = Z.land (u0 + u1 * 256) 32767.
Proof.
  intros u0 u1 H0 H1.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.shiftr_div_pow2 by lia.
  rewrite land15_mod.
  assert (E : (sx8 u1 mod 2 ^ 64 * 2 ^ 57) mod 2 ^ 64 / 2 ^ 49 = (u1 mod 128) * 2^8).
  { unfold sx8. destruct (Z.ltb_spec u1 128).
    - rewrite (Z.mod_small u1) by lia. rewrite (Z.mod_small u1) by lia.
      rewrite Z.mod_small by (split; [lia|]; change (2^64) with (2^7 * 2^57); apply Z.mul_lt_mono_pos_r; lia).
      change (2^57) with (2^49 * 2^8). rewrite Z.mul_assoc, (Z.mul_comm u1), <- Z.mul_assoc. rewrite Z.mul_comm.
      rewrite Z.div_mul by lia. lia.
    - replace ((u1 - 256) mod 2^64) with (2^64 - 256 + u1) by (Z.div_mod_to_equations; nia).
      replace ((2 ^ 64 - 256 + u1) * 2 ^ 57) with ((u1 - 128) * 2^57 + (2^57 - 1) * 2^64) by lia.
      rewrite Z.mod_add by lia. rewrite Z.mod_small by lia.
      replace (u1 mod 128) with (u1 - 128) by (Z.div_mod_to_equations; lia).
      change (2^57) with (2^8 * 2^49). rewrite Z.mul_assoc. rewrite Z.div_mul by lia. reflexivity. }
  rewrite E. rewrite lor_mul_add by lia. Z.div_mod_to_equations. lia.
Qed.

Section C.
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
  Variable J8 : list byte.
  Notation ABASE' := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK canary).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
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
  Notation BUF' := (BUF AI L).
  Notation RDONE' := (RDONE AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Hypothesis ARGC2 : argc = 2.

  Definition RQEXIT (code : Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop := aat_exit code s RNG ms.

  Definition main_tail2 (buf : AsanCtrl.aptr) (cw status : Z) : @StdioAnd5More.Monad.M APS Z :=
    status' <- (if Z.testbit cw 15 then
                  n <- alloc_countA AAllocAsan ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                else mret status) ;;
    afree_M buf ;;;
    mret status'.
  Definition main_tail (buf : AsanCtrl.aptr) (cw cfg : Z) (payload : list Z) : MC APS Z :=
    cmbind (runAC AAllocAsan cfg payload) (fun status =>
    cmbind (clift (if Z.testbit cw 15 then
                     n <- alloc_countA AAllocAsan ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                   else mret status)) (fun status' =>
    cmbind (clift (afree_M buf)) (fun _ =>
    cmret status'))).
  Lemma main_tail2_fold : forall buf cw status,
    cmbind (clift (if Z.testbit cw 15 then
                     n <- alloc_countA AAllocAsan ;; mret (if n <? COUNT_MAX then n else COUNT_MAX)
                   else mret status)) (fun status' =>
    cmbind (clift (afree_M buf)) (fun _ => cmret status')) = clift (main_tail2 buf cw status).
  Proof. intros. unfold main_tail2. clift_eq. Qed.

  Definition main_rest (buf : AsanCtrl.aptr) (content : list Z) : MC APS Z :=
    let len := zlength content in
    if len <? HDR_MIN then clift (io_diag ioS DShortHdr ;;; afree_M buf ;;; mret 2)
    else
      let cfg_word := le16 content in
      let config_len := Z.land cfg_word 0x7fff in
      if len <? HDR_MIN + config_len then clift (io_diag ioS DCfgOverrun ;;; afree_M buf ;;; mret 2)
      else
        let bitmap := le32 (skipn (Z.to_nat (2 + config_len)) content) in
        let payload := skipn (Z.to_nat (6 + config_len)) content in
        let cfg := if 0 <? config_len then znth content 2 else 0 in
        cmbind (clift (alloc_initA AAllocAsan bitmap)) (fun _ => main_tail buf cfg_word cfg payload).

  Lemma main_model_eq :
    CRSimAnd7More.DriverC.main_model ioS amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runAC AAllocAsan)
      (alloc_countA AAllocAsan) (argv_Z argv)
    = cmbind (clift (read_all ioS amalloc_M afree_M ASTAGE arg1))
             (fun ra => match ra with RdExit => cmret 2 | RdDone buf content => main_rest buf content end).
  Proof. unfold CRSimAnd7More.DriverC.main_model, argv_Z. rewrite length_map. rewrite ARGC2. cbn [Z.eqb Pos.eqb negb].
    fold (argv_Z argv). rewrite (nth_argv_Z argv 1). reflexivity. Qed.

  Definition HDR (A cap : Z) (DATA : list byte) (cw Lc cfg sc : Z) : Prop :=
    6 + Lc <= Z.of_nat (length DATA) /\ Z.of_nat (length DATA) <= cap /\ cap <= MAX_INPUT /\ ablock_range A cap
    /\ 0 <= cw < 65536 /\ Lc = Z.land cw 32767 /\ 0 <= Lc < 32768 /\ Lc <= cw /\ cw = le16 (map bv_unsigned DATA)
    /\ cfg = (if 0 <? Lc then znth (map bv_unsigned DATA) 2 else 0) /\ 0 <= cfg < 256
    /\ -128 <= sc < 128 /\ (Z.testbit cw 15 = (sc <? 0)).

  Notation GST8 pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).

  Definition RUN0 (bufp : AsanCtrl.aptr) (A cap : Z) (DATA : list byte) (cw Lc cfg sc : Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
    exists (x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 x23 : word) (F : bvmap 5 word) (fc : bv 32) (mm : amem) (junk : list byte),
      ms = GST8 0x8c7fc x1 t0 t1 t2 (Z_to_bv 64 (A + 2)) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7
               (Z_to_bv 64 Lc) (Z_to_bv 64 (A + 6 + Lc)) (Z_to_bv 64 (Z.of_nat (length DATA) - 6 - Lc)) (Z_to_bv 64 sc) (Z_to_bv 64 ASTAGE) x23 t3 t4 t5 t6 F fc mm
      /\ HDR A cap DATA cw Lc cfg sc
      /\ BUF' mm s RNG bufp A cap DATA junk
      /\ ABASE' stdout_init mm /\ AARGV' mm /\ RNGS' RNG /\ frm0 fc.

  Lemma diagC_exit : forall (d : diag_msg) (msg : list Z) (PA : Z) (s : APS) RNG (bufp : AsanCtrl.aptr) (A cap : Z) (DATA junk : list byte)
      x1 t0 t1 t2 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : amem),
    s_diag (St:=APS) d = stderr_fwrite msg -> ro_bytes_b bsegs PA (zb msg) = true -> zlength msg = 31 -> Forall (fun c => 0 <= c < 256) msg ->
    0x10000 + 64 <= PA -> PA + 31 + 64 <= 0x22740 ->
    BUF' mm s RNG bufp A cap DATA junk -> ABASE' stdout_init mm -> RNGS' RNG ->
    implMA RNG (s_diag d ;;; afree_M bufp ;;; mret 2) s RQEXIT
      (GST8 0x8c88c x1 t0 t1 t2 (Z_to_bv 64 2) (Z_to_bv 64 A) (Z_to_bv 64 PA) (Z_to_bv 64 31) (Z_to_bv 64 1) (Z_to_bv 64 RSTDERR) x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until mm. intros ED RO ML MRNG LOA HIA BU BA RG.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    destruct BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). pose proof BR as (BR1 & BR2 & BR3 & BR4).
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME in FR.
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (_ & _ & _ & GSSP).
    rewrite ED.
    apply implMA_from_evtF. zstep. apply evtF_done.
    eapply implMA_bind.
    { apply implMA_of_implAM.
      eapply (afwrite_diag_proof RNG) with (lo := LO) (s := msg) (A := PA); rewrite ?unsigned_lit by lia;
        first [ exact SE | reflexivity | exact ST | exact MI | exact ROD | exact RGimg | exact RRF | exact MRNG
              | split; [exact GSSP| exact GU] | exact (ASHENV _ _ _ _ _ P0h) | idtac ].
      all: first [ apply fmt_bytes_at; [exact MI| exact RO| lia| rewrite ML; lia]
                 | rewrite ML; lia
                 | rewrite ML; reflexivity
                 | lia
                 | unfold AFWRITE_DEPTH; lia | unfold KHIGH; lia
                 | eapply rng_sub'; [exact RGstk| lia] ]. }
    cbv beta. intros [] st' RNG' ms' [-> PO].
    destruct PO as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & m1 & -> & MU1 & WM1 & MI1 & ST1 & SEW & SSP1 & ->).
    rewrite ?unsigned_lit in MU1, ST1 by lia. fix_ret.
    assert (HW1 : Forall (WOK usp) [(LO, usp + -128); (RSTDERR, RSTDERR + 232)]) by (constructor; [left; cbn; lia| constructor; [right; right; left; cbn; split; reflexivity| constructor]]).
    assert (HP1 : AHEAP AI L RNG (aps_m s) [HB bufp A cap] m1).
    { eapply (AI_frame AI); [exact P0h| exact MU1| exact WM1|]. pose proof (AI_layout AI _ _ _ _ _ P0h) as (Y1 & Y2 & Y3 & Y4 & _). unfold ALO in *.
      constructor; [| constructor; [| constructor]]; cbn [fst snd].
      - left. left. lia.
      - left. right; left. exists (RSTDERR, RSTDERR + 232)%Z. split; [apply DRV_CI; unfold drv_img_ranges; cbn; tauto| cbn; lia]. }
    assert (BA1 : ABASE' stdout_init m1).
    { eapply (ABASE_munch usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK USP16 USPLO USPHI canary); [exact BA| exact HW1| exact MU1| exact WM1| exact MI1| exact ST1| exact SEW|].
      exists errv. eapply rw_cells_magree; [eapply magree_of_munch; [exact MU1| exact WM1]| exact ERR|]. intros a' Ha'. rewrite ?errno_addr_ATP in Ha'. cbn in Ha' |- *. lia. }
    pose proof BA1 as (ST1' & _ & FR1 & AS1 & SE1 & GU1 & TR1 & HI1 & ROD1 & RCS1 & RCB1 & RSG1 & [errv1 ERR1] & SOF1). unfold AMFRAME in FR1.
    clear MU1 WM1.
    apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (dfree_M AI DFREE L RNG) with (lo := LO) (p := bufp) (A := A) (n := cap); try reflexivity; rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact HP1 | left; reflexivity | exact MI1 | exact ST1 | exact BOT | unfold AFREE_STACK; lia | exact UF_ff0 | exact UF0 | exact RGtop | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | match goal with H : aps_ok _ _ |- aps_ok _ _ => exact H end | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AFREE_PC; lia. }
    cbv beta. intros [] s2 RNG2 ms3 [SOE3 PO].
    destruct PO as (LE2 & w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3 & HPR3 & HSP3 & HEAP3).
    rewrite ?(unsigned_lit (usp + -128)) in ST3, HPR3, HSP3 by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in HEAP3.
    pose proof (AI_hb_ids AI _ _ _ _ _ HP1) as ND.
    rewrite (lb_remove_headA bufp A cap [] ND) in HPR3, HEAP3.
    assert (BA3 : ABASE' stdout_init m3).
    { eapply (ABASE_after_dpost AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 RSTK RSTK_rlo USP16 USPLO USPHI DRV_CI canary);
        [exact HPR3| exact HSP3| exact HEAP3| exact MI3| exact ST3| exact BA1]. }
    pose proof BA3 as (_ & _ & FR3 & AS3 & SE3 & GU3 & TR3 & _).
    assert (RG2' : RNGS' RNG2) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE2| exact RG]).
    pose proof RG2' as (RGstk2 & _ & RGimg2 & RGimsh2 & _ & _ & _ & _ & RG02 & _).
    apply implMA_ret. unfold RQEXIT.
    eapply (amain_return AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 USP16 USPLO USPHI canary);
      first [exact FR3 | exact ST3 | exact AS3 | exact (atx_exit_of_cells1 _ (atx_cells1w_1 _ (proj1 (proj2 (proj2 TR3))))) | exact HEAP3 | exact MI3 | exact HT | exact RGimg2 | exact RGimsh2 | exact RG02 | exact GU3 | idtac].
    - rewrite (aps_so_of_rest _ _ SOE3). cbn [aps_so aset_m]. rewrite SO0. destruct BA3 as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & SOF3). exact SOF3.
    - apply stderr_wfile0_file. exact SE3.
    - eapply rng_sub'; [exact RGstk2| lia].
  Qed.

  Lemma phaseC : forall bufp content s RNG ms,
    RDONE' bufp content s RNG ms ->
    (forall DATA A cap cw Lc cfg sc s1 RNG1 ms1, content = map bv_unsigned DATA -> RUN0 bufp A cap DATA cw Lc cfg sc s1 RNG1 ms1 ->
       implMAC RNG1 (main_tail bufp cw cfg (skipn (Z.to_nat (6 + Lc)) content)) s1 RQEXIT ms1) ->
    implMAC RNG (main_rest bufp content) s RQEXIT ms.
  Proof.
    intros bufp content s RNG ms RD K.
    destruct RD as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & A & cap & fd & DATA & junk
                    & -> & HC & BU & BA & ARG & RG & FRM).
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME in FR.
    pose proof BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). unfold MAX_INPUT in CAPR.
    pose proof BR as (BR1 & BR2 & BR3 & BR4).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    assert (LENZ : zlength content = Z.of_nat (length DATA)) by (rewrite HC; unfold zlength; rewrite length_map; reflexivity).
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (GSE & PSE & _ & GSSP). unfold AGOT_STDERRP, ASTDERRP in GSE, PSE.
    unfold main_rest. rewrite LENZ. unfold HDR_MIN.
    remember (length DATA) as nD eqn:HnD.
    apply implMAC_from_evtF. zstep. zstep. if_cases K0; zify_cond K0.
    {
      replace (Z.of_nat nD <? 6) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
      apply implMAC_liftA.
      cbn [io_diag ioA io_S].
      eapply (diagC_exit DShortHdr s_short AS_SHORT); [reflexivity| apply s_short_ro| reflexivity| unfold s_short; apply Forall_app; split; [apply str_range| constructor; [lia| constructor]]
        | unfold AS_SHORT; lia| unfold AS_SHORT; lia| exact BU| exact BA| exact RG]. }
    replace (Z.of_nat nD <? 6) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    destruct (list6 DATA ltac:(lia)) as (d0 & d1 & d2 & d3 & d4 & d5 & rest & ED). subst DATA. subst content.
    pose proof (byte_range d0) as Rd0. pose proof (byte_range d1) as Rd1. pose proof (byte_range d2) as Rd2.
    rewrite le16_cons.
    remember (bv_unsigned d0 + bv_unsigned d1 * 256) as cw eqn:Ecw.
    assert (RL : 0 <= Z.land cw 32767 <= cw) by (rewrite land15_mod; Z.div_mod_to_equations; lia).
    pose proof (u8ro_read bsegs mm _ _ 1 d1 (wa (A + 1)) BLKB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read bsegs mm _ _ 0 d0 (wa (A + 0)) BLKB eq_refl ltac:(lia) eq_refl) as R0.
    zstep. clear R0. cbv beta.
    zstep. zstep. zstep.
    replace (bv_unsigned (sxb d1)) with ((sx8 (bv_unsigned d1)) mod 2^64) by (unfold sxb; rewrite Z_to_bv_unsigned, signed_byte; reflexivity).
    rewrite (cfg15_Z _ _ Rd0 Rd1). rewrite <- Ecw.
    remember (Z.land cw 32767) as Lc eqn:EL.
    zstep. zstep. if_cases K1; zify_cond K1.
    {
      replace (Z.of_nat nD <? 6 + Lc) with true by (symmetry; apply Z.ltb_lt; lia). cbv iota.
      zstep. zstep. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
      apply implMAC_liftA.
      cbn [io_diag ioA io_S].
      eapply (diagC_exit DCfgOverrun s_over AS_OVER); [reflexivity| apply s_over_ro| reflexivity| unfold s_over; apply Forall_app; split; [apply str_range| constructor; [lia| constructor]]
        | unfold AS_OVER; lia| unfold AS_OVER; lia| first [exact BU | rewrite <- HnD; exact BU | rewrite HnD in BU; exact BU]| exact BA| exact RG]. }
    replace (Z.of_nat nD <? 6 + Lc) with false by (symmetry; apply Z.ltb_ge; lia). cbv iota.
    zstep. zstep.
    destruct (skipn4 (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) (Z.to_nat (2 + Lc)) ltac:(cbn [length] in *; lia)) as (q0 & q1 & q2 & q3 & rest' & EQ4).
    pose proof (byte_range q0) as Rq0. pose proof (byte_range q1) as Rq1. pose proof (byte_range q2) as Rq2. pose proof (byte_range q3) as Rq3.
    assert (QB : bytes_at bsegs mm (A + 2 + Lc) (q0 :: q1 :: q2 :: q3 :: rest')).
    { rewrite <- EQ4. rewrite <- (firstn_skipn (Z.to_nat (2 + Lc)) (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) in BLKB.
      apply bytes_at_app in BLKB. destruct BLKB as [_ X]. rewrite length_firstn in X.
      replace (A + Z.of_nat (Nat.min (Z.to_nat (2 + Lc)) (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)))) with (A + 2 + Lc) in X by (cbn [length] in *; lia). exact X. }
    rewrite skipn_map, EQ4, le32_cons.
    remember (bv_unsigned q0 + bv_unsigned q1 * 256 + bv_unsigned q2 * 65536 + bv_unsigned q3 * 16777216) as BM eqn:EBM.
    assert (SH1 : 0 <= Z.shiftl (bv_unsigned q1) 8 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH2 : 0 <= Z.shiftl (bv_unsigned q2) 16 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    assert (SH3 : 0 <= Z.shiftl (bv_unsigned q3) 24 < 2^64) by (rewrite Z.shiftl_mul_pow2 by lia; lia).
    pose proof (u8ro_read bsegs mm _ _ 1 q1 (wa (A + 2 + Lc + 1)) QB eq_refl ltac:(lia) eq_refl) as R1.
    zstep. clear R1. cbv beta.
    pose proof (u8ro_read bsegs mm _ _ 0 q0 (wa (A + 2 + Lc)) QB eq_refl ltac:(lia) ltac:(unfold wa; f_equal; lia)) as R0.
    zstep. clear R0. cbv beta.
    pose proof (u8ro_read bsegs mm _ _ 2 q2 (wa (A + 2 + Lc + 2)) QB eq_refl ltac:(lia) eq_refl) as R2.
    zstep. clear R2. cbv beta.
    pose proof (u8ro_read bsegs mm _ _ 3 q3 (wa (A + 2 + Lc + 3)) QB eq_refl ltac:(lia) eq_refl) as R3.
    zstep. clear R3. cbv beta.
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep.
    zstep. apply evtF_done.
    eapply implMAC_lift_bindA. { apply atarget_alloc_init_spec. }
    cbv beta. intros [] s' RNG' ms' (-> & -> & ->).
    fix_ret.
    replace (Z_to_bv 64 (A + 2 + Lc + 4)) with (Z_to_bv 64 (A + 6 + Lc)) by (f_equal; lia).
    replace (Z_to_bv 64 (Z.of_nat nD + - Lc + -6)) with (Z_to_bv 64 (Z.of_nat (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) - 6 - Lc)) by (f_equal; lia).
    replace (Z_to_bv 64 (Z.of_nat nD - Lc + -6)) with (Z_to_bv 64 (Z.of_nat (length (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest)) - 6 - Lc)) by (f_equal; lia).
    replace (sxb d1) with (Z_to_bv 64 (sx8 (bv_unsigned d1))) by (unfold sxb; rewrite signed_byte; reflexivity).
    eapply (K (d0 :: d1 :: d2 :: d3 :: d4 :: d5 :: rest) A cap cw Lc _ (sx8 (bv_unsigned d1))); [reflexivity|].
    unfold RUN0. do 21 eexists. split; [reflexivity|].
    split.
    { unfold HDR. cbn [length] in *. rewrite le16_cons, znth2_cons. unfold MAX_INPUT.
      split; [lia|]. split; [lia|]. split; [lia|]. split; [exact BR|]. split; [lia|]. split; [exact EL|].
      split; [rewrite EL, land15_mod; Z.div_mod_to_equations; lia|]. split; [lia|]. split; [exact Ecw|]. split; [reflexivity|].
      split; [destruct (0 <? Lc); lia|].
      split; [unfold sx8; destruct (Z.ltb_spec (bv_unsigned d1) 128); lia|].
      rewrite Ecw, (testbit15 _ _ Rd0 Rd1). unfold sx8.
      destruct (Z.ltb_spec (bv_unsigned d1) 128); [rewrite (proj2 (Z.leb_gt _ _)) by lia; symmetry; apply Z.ltb_ge; lia | rewrite (proj2 (Z.leb_le _ _)) by lia; symmetry; apply Z.ltb_lt; lia]. }
    split; [first [exact BU | rewrite <- HnD; exact BU | rewrite HnD in BU; exact BU]|]. split; [exact BA|]. split; [exact ARG|]. split; [exact RG| exact FRM].
  Qed.
End C.
End CANSEC1.
End AD_main_C.

Module AD_main_D.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image.
Import MachineStepsAndNumberGoals.ZBridge.
Import SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
  SysStepAndMonadX.MonadX MemAnd3More.Bytes InitMem.
Import SFW1_lemmasAnd2More.DrvAgree Printf_piecesAnd4More.Keeps FmtFpAnd2More.FmtFp F_fmt_fp_lib
  Printf_piecesAnd4More.Printf_fmts Printf_piecesAnd4More.Printf_pieces.
Import Prelim STree StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver AsanProgDepsAnd2More.Adapter
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.Prog
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec.AsanCtrl AsanEmbed
  AsanProgDepsAnd2More.ProgA AsanProgDepsAnd2More.AsanProgDeps.
Import CTree.
Import RSimAnd8More.CMonad RSimAnd8More.CMonadX CRSimAnd7More.ProgAC.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.ABase.
Import C8_Iface.ABase.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.AProto.
Import C8_Iface.AProto.
Import BothRuntimeState_general2And3More.ABase_general.ABase C8_Iface_general.ABase KitCore_general.ABase
  BothStatementsAndWalkKit.AMalloc_iface.
Import AsanStatementsAndWalkKit_general.AUri_kit BothRuntimeState_factsAnd2More.BothStatementsAndWalkKit_facts.AUri_kit
  BothStatementsAndWalkKit.AUri_kit.
Import AsanStatementsAndWalkKit_general.AHarness_iface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AHarness_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import C8_2.F_syscalls.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles.
Import C8_2.StdioFiles.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit.
Import C8_2.Stdio_kit2.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_iface.
Import BothStatementsAndOutput.F_printf_iface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import C8_2.MonadF.
Import AProtoAnd2More.Strnlen_iface.
Import BothWalks.C8_9.I_printf_formats.
Import C8_2.I_read.
Import BothMemoryFunctionsAndOutput.I_memcpy.
Import C8_2.I_memcpy.
Import AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.
Import C78_general3And7More.AD_kit_general.AD_kit.
Import AD_main_B2_facts2.AD_main_B3.
Import F_tlsgaAnd5More.ADriver_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_kit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_ctx
  AD_diagAnd2More.AD_diag AD_diagAnd2More.AD_main_A AD_diagAnd2More.AD_main_B1
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B2
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B3
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.AD_main_B4
  AD_main_CAndAD_main_D.AD_main_C.
Import CProtoAnd2More.CProto CProtoAnd2More.CProtoX.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
(* the settings that this module had from the files that it loads *)
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= ZArithSel.gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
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

Import C78_general3And7More.AD_target_run_general.AD_target_run.
Notation gpv := (Z_to_bv 64 0x10800).
Notation tpv := (Z_to_bv 64 ATP).

Section CANSEC1. Context {rc : runConstT}.
Local Lemma implMAC_liftA : forall {X} RNG (m : @StdioAnd5More.Monad.M APS X) s Q ms, implMA RNG m s Q ms -> implMAC RNG
  (clift m) s Q ms.
Proof. intros X RNG m s Q ms H. apply implMAC_lift. exact H. Qed.
Lemma implMA_retb : forall {X Y} RNG (a : X) (f : X -> @StdioAnd5More.Monad.M APS Y) (s : APS) Q ms,
  implMA RNG (f a) s Q ms -> implMA RNG (StdioAnd5More.Monad.mbind (StdioAnd5More.Monad.mret a) f) s Q ms.
Proof. intros X Y RNG a f s Q ms H. exact H. Qed.

Section D.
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
  Variable J8 : list byte.
  Notation AMFRAME' := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 J8).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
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

  Notation RUN0' := (RUN0 AI rng_fs usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L argv P0 P1 slack0 slack1 RA0 RA1 J8).
  Hypothesis HUL : HU L.
  Hypothesis TRUN : atarget_run_stmtA AI rng_fs.

  Notation GST8 pc x1 t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm :=
    (MS (mkR x1 (Z_to_bv 64 (usp + -128)) gpv tpv t0 t1 t2 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 S8 S9 S10 S11 t3 t4 t5 t6)
        F (Z_to_bv 64 pc) fc None mm (seg_rom bsegs)).

  Definition ABASE2 (mm : amem) : Prop :=
    stk bsegs mm LO (usp + -128) /\ mem_inv bsegs mm /\ AMFRAME' mm /\ ASTAT TID mm /\ stderr_wfile0 mm
    /\ rw_cells bsegs mm ssp_guard [C8 canary].

  Lemma dpost_adrv : forall LB SP m m', aheap_pres CI LB SP m m' -> astk_shadow_pres SP m m' -> adrv_pres AI LB SP m m'.
  Proof.
    intros LB SP m m' HP HS a Ha Hc _. exact (magree_of_dpost _ _ _ _ _ HP HS a Ha Hc).
  Qed.

  Lemma adrv_magree : forall LB SP m m', adrv_pres AI LB SP m m' ->
    magree bsegs (fun a => dcli CI LB SP a /\ ~ rin_ivs atrun_ivs a) m m'.
  Proof. intros LB SP m m' H a Ha [Hc Hn]. exact (H a Ha Hc Hn). Qed.

  Local Ltac not_ivs := unfold atrun_ivs, rin_ivs, AINIT_FLAG, AATX, AATX_N; cbn [fst snd]; lia.

  Lemma ABASE2_after_adrv : forall LB m m',
    adrv_pres AI LB (usp + -128) m m' -> stk bsegs m' LO (usp + -128) -> mem_inv bsegs m' ->
    AMFRAME' m -> ASTAT TID m -> stderr_wfile0 m -> rw_cells bsegs m ssp_guard [C8 canary] ->
    ABASE2 m'.
  Proof.
    intros LB m m' HPR ST' MI' FR AS SE GU.
    pose proof (adrv_magree _ _ _ _ HPR) as AG.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). pose proof RSTK_rlo as RSC. atop_facts. unfold KHIGH in G3.
    split; [exact ST'|]. split; [exact MI'|].
    split. { unfold AMFRAME in *. eapply rw_cells_magree; [exact AG| exact FR|]. intros a Ha. cbn in Ha.
             split; [apply (stack_dcli AI usp); lia| not_ivs]. }
    split. { eapply ASTAT_agree; [exact AG| | exact AS]. intros a [Ha|Ha].
             - unfold astat_app in Ha. split; [| not_ivs]. left. right; left.
               Ltac tryr2 lo hi := lazymatch goal with Hx : (lo <= _ < _) |- _ => idtac end;
                 exists (lo, hi); split; [apply DRV_CI; unfold drv_img_ranges; cbn; tauto | cbn; lia].
               repeat match type of Ha with _ \/ _ => destruct Ha as [Ha|Ha] end;
                 first [ tryr2 0x65cfd0 0x65cfd8 | tryr2 0x67d2e8 0x67d2f0 | tryr2 0x67d308 0x67d318 
                       | tryr2 0x16bd60 0x16bd61 | tryr2 0xd6850 0xd6851 | tryr2 0xd33f8 0xd3400
                       | tryr2 0x67d768 0x67dbc0 | tryr2 0xd5fa8 0xd5fb0 | tryr2 0xd5ec0 0xd5f50 | tryr2 0xd5eb8 0xd5ec0 | tryr2 0xd5dc8 0xd5dd0
                       | tryr2 0xd76d0 0xd76d4 | tryr2 0xd5fe0 0xd6808 | tryr2 0xd7770 0xd7778 ].
             - unfold astat_sh in Ha. split; [| rewrite ?shad_div in Ha; unfold ASHOFF in Ha; not_ivs]. destruct Ha as [Ha|[Ha|[Ha|[Ha|[Ha|[Ha|Ha]]]]]].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22760 0x22780); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22840 0x25300); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x22da0 0x246a0); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x246e0 0x24860); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x25340 0x25400); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0x60c540 0x65c540); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity].
               + apply (ci_drv_sh' AI usp DRV_CI LB 0xd5fe0 0xd6808); [unfold drv_img_ranges; cbn; tauto | rewrite !shad_div; unfold ASHOFF; lia | reflexivity]. }
    split. { destruct SE as (flags & mode & e & wend & tail & Hc & HR). exists flags, mode, e, wend, tail. split; [| exact HR].
             eapply rw_cells_magree; [exact AG| exact Hc|]. intros a Ha. cbn in Ha.
             split; [apply (ci_drv AI usp DRV_CI LB RSTDERR (RSTDERR + 232)); [unfold drv_img_ranges; cbn; tauto| lia] | not_ivs]. }
    eapply rw_cells_magree; [exact AG| exact GU|]. intros a Ha. unfold ssp_guard in Ha. cbn in Ha.
    split; [apply (ci_drv AI usp DRV_CI LB 0x67d0b8 0x67d0c0); [unfold drv_img_ranges; cbn; tauto| unfold ssp_guard; lia] | not_ivs].
  Qed.

  Lemma free_return : forall (code : Z) (s : APS) RNG (bufp : AsanCtrl.aptr) (A cap : Z)
      x1 t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 (F : bvmap 5 word) (fc : bv 32) (mm : amem),
    0 <= code <= COUNT_MAX ->
    AHEAP AI L RNG (aps_m s) [HB bufp A cap] mm ->
    atx_cellsR mm ->
    ABASE2 mm -> stdout_file mm (aps_so s) -> RNGS' RNG -> aps_ok L s ->
    implMA RNG (afree_M bufp ;;; mret code) s RQEXIT
      (GST8 0x8c890 x1 t0 t1 t2 (Z_to_bv 64 code) (Z_to_bv 64 A) a0 a1 a2 a3 a4 a5 a6 a7 x18 x19 x20 x21 x22 x23 t3 t4 t5 t6 F fc mm).
  Proof.
    intros until mm. intros CR HP1 ATXR B2 SOF RG RK.
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH, COUNT_MAX in *.
    pose proof B2 as (ST1 & MI1 & FR1 & AS1 & SE1 & GU1).
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    apply implMA_from_evtF. zstep. zstep. apply evtF_done.
    eapply implMA_bind.
    { eapply (dfree_M AI DFREE L RNG) with (lo := LO) (p := bufp) (A := A) (n := cap); try reflexivity; rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact HP1 | left; reflexivity | exact MI1 | exact ST1 | exact BOT | unfold AFREE_STACK; lia | exact UF_ff0 | exact UF0 | exact RGtop | match goal with Hr : rng ?R ?l _ |- rng ?R ?l _ => eapply (rng_sub _ _ _ _ _ Hr); lia end | exact RK | idtac ].
      all: rewrite ?unsigned_lit by lia; unfold AFREE_PC; lia. }
    cbv beta. intros [] s2 RNG2 ms3 [SOE3 PO].
    destruct PO as (LE2 & w0 & w1 & w2 & rb0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & w3 & w4 & w5 & w6 & m3 & -> & MI3 & ST3 & HPR3 & HSP3 & HEAP3).
    rewrite ?(unsigned_lit (usp + -128)) in ST3, HPR3, HSP3 by lia.
    fix_ret. cbn [aps_m aset_m fst snd] in HEAP3.
    pose proof (AI_hb_ids AI _ _ _ _ _ HP1) as ND.
    rewrite (lb_remove_headA bufp A cap [] ND) in HPR3, HEAP3.
    assert (ATX3 : atx_cellsR m3).
    { eapply atx_cellsR_agree; [eapply magree_of_dpost; [exact HPR3| exact HSP3]| | exact ATXR]. intros a Ha. unfold atx_addr, AATX, AATX_N, AAEF_INCB in Ha.
      destruct Ha as [Ha|Ha]; [apply (ci_drv AI usp DRV_CI _ 0x67d0c8 0x67d2e8); [unfold drv_img_ranges; cbn; tauto| exact Ha] | apply (ci_drv AI usp DRV_CI _ 0x60c510 0x60c530); [unfold drv_img_ranges; cbn; tauto| lia]]. }
    assert (BA3 : ABASE2 m3).
    { eapply (ABASE2_after_adrv []); [apply dpost_adrv; [exact HPR3| exact HSP3]| exact ST3| exact MI3| exact FR1| exact AS1| exact SE1| exact GU1]. }
    pose proof BA3 as (_ & _ & FR3 & AS3 & SE3 & GU3).
    assert (RG2' : RNGS' RNG2) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE2| exact RG]).
    pose proof RG2' as (RGstk2 & _ & RGimg2 & RGimsh2 & _ & _ & _ & _ & RG02 & _).
    apply implMA_ret. unfold RQEXIT.
    eapply (amain_return AI usp TID S0 S1 S2 S3 S4 S5 S6 S7 J8 USP16 USPLO USPHI canary);
      first [exact FR3 | exact ST3 | exact AS3 | exact (atx_exit_of_cellsR _ ATX3) | exact HEAP3 | exact MI3 | exact HT | exact RGimg2 | exact RGimsh2 | exact RG02 | exact GU3 | idtac].
    - rewrite (aps_so_of_rest _ _ SOE3). eapply stdout_file_magree; [eapply magree_of_dpost; [exact HPR3| exact HSP3]| | exact SOF].
      intros a [Ha|Ha].
      + apply (ci_drv AI usp DRV_CI _ RSTDOUT (RSTDOUT + 232)); [unfold drv_img_ranges; cbn; tauto| exact Ha].
      + apply (ci_drv AI usp DRV_CI _ 0x67d768 0x67dbc0); [unfold drv_img_ranges; cbn; tauto| cbn in Ha |- *; lia].
    - apply stderr_wfile0_file. exact SE3.
    - eapply rng_sub'; [exact RGstk2| lia].
  Qed.

  Lemma phaseDE : forall bufp A cap DATA cw Lc cfg sc s RNG ms,
    RUN0' bufp A cap DATA cw Lc cfg sc s RNG ms ->
    implMAC RNG (main_tail bufp cw cfg (skipn (Z.to_nat (6 + Lc)) (map bv_unsigned DATA))) s RQEXIT ms.
  Proof.
    intros bufp A cap DATA cw Lc cfg sc s RNG ms R0.
    destruct R0 as (x1 & t0 & t1 & t2 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & x23 & F & fc & mm & junk
                    & -> & HD & BU & BA & ARG & RG & FRM).
    pose proof geoA' as (G1 & G2 & G3 & G4 & G5). unfold KHIGH in *.
    pose proof BA as (ST & MI & FR & AS & SE & GU & TR & HI & ROD & RCS & RCB & RSG & [errv ERR] & SOF). unfold AMFRAME in FR.
    pose proof BU as (P0h & SO0 & RK & HA & BLK & [CAPR CAPK] & LENR & BR & RGA & RGAS). unfold MAX_INPUT in CAPR.
    pose proof RG as (RGstk & RGtop & RGimg & RGimsh & RGfs & RRS & RRF & RRB & RG0 & _).
    destruct HD as (LEN6 & LENC & CAPM & _ & CW & EL & LR & LCW & ECW & ECFG & CFGR & SCR & TB). unfold MAX_INPUT in CAPM.
    pose proof BLK as BLKB. apply (proj1 (rw_cells_app _ _ _ [CB (length DATA) DATA] _)) in BLKB. destruct BLKB as [BLKB _].
    apply rw_cells_bytes_at in BLKB. cbn [cells_bytes cbytes app] in BLKB. rewrite app_nil_r in BLKB.
    destruct (drv_got_of_aheap AI _ _ _ _ _ P0h) as (_ & _ & _ & GSSP).
    unfold main_tail. rewrite ECFG.
    apply implMAC_from_evtF. zstep. zstep. zstep. zstep. zstep. apply evtF_done.
    eapply implMAC_bind.
    { eapply (TRUN L RNG RSTK) with (lo := LO) (p := bufp) (cap := cap) (LB := [HB bufp A cap]) (canary := canary);
        rewrite ?(unsigned_lit (usp + -128)) by lia;
        first [ exact P0h | left; reflexivity | exact TR | exact HI | exact ST | exact BOT | exact MI | exact FRM | exact RCS | exact ROD | exact RCB
              | exact HUL | exact UM_14c | exact UF_1a0 | exact UM0 | exact UF0 | exact RGtop | exact RGimg | exact RGimsh | exact RGfs
              | exact RRS | exact RRF | exact RRB | reflexivity | idtac ].
      all: try (unfold zlength; rewrite ?length_map; unfold ATARGET_RUN_STACK, AHARNESS_STACK; lia).
      all: first [ intros b [<-|[]]; do 3 eexists; reflexivity
                 | rewrite zbytes_map_unsigned'; exact BLKB
                 | apply map_unsigned_range
                 | rewrite SO0; exact SOF
                 | split; [exact GSSP| exact GU]
                 | clear -G5; Z.div_mod_to_equations; lia
                 | unfold zlength; rewrite length_map; f_equal; lia
                 | eapply rng_sub'; [exact RGstk| lia]
                 | exact RK
                 | atop_facts; lia ]. }
    cbv beta. intros r s1 RNG1 ms1 [LE1 PO].
    destruct PO as (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F1 & fc1 & m1
                    & -> & RR & MI1 & FRM1 & ST1 & DP & HP1 & SOF1 & SSP1 & RK1 & ATXR1).
    rewrite ?(unsigned_lit (usp + -128)) in ST1, DP by lia.
    fix_ret.
    assert (BA2 : ABASE2 m1).
    { eapply (ABASE2_after_adrv [HB bufp A cap]); [exact DP| exact ST1| exact MI1| unfold AMFRAME; exact FR| exact AS| exact SE| exact GU]. }
    assert (RG1' : RNGS' RNG1) by (eapply (RNGS_mono rng_fs rng_fs_mono); [exact LE1| exact RG]).
    clear DP.
    rewrite main_tail2_fold. apply implMAC_liftA. unfold main_tail2.
    rewrite TB.
    destruct (Z.lt_ge_cases sc 0) as [SNEG|SPOS].
    -
      replace (sc <? 0) with true by (symmetry; apply Z.ltb_lt; lia).
      replace (Z_to_bv 64 sc) with (Z_to_bv 64 (sc + 2^64)) by (apply Z_to_bv_eqm; rewrite <- (Z.mod_add sc 1) by lia; f_equal; lia).
      apply implMA_from_evtF. zstep. if_cases K; zify_cond K; [| exfalso; rewrite ?unsigned_lit in K by lia; lia].
      zstep. apply evtF_done.
      apply implMA_bind_assoc. eapply implMA_bind; [apply atarget_alloc_count_spec|].
      cbv beta. intros n s2 RNG2 ms2 (-> & -> & -> & ->). apply implMA_retb.
      fix_ret.
      unfold COUNT_MAX. change (if 0 <? 251 then 0 else 251) with 0.
      apply implMA_from_evtF. zstep. zstep. zstep. if_cases K2; zify_cond K2; [| exfalso; rewrite ?unsigned_lit in K2 by lia; lia].
      apply evtF_done.
      eapply free_return; [unfold COUNT_MAX; lia| exact HP1| exact ATXR1| exact BA2| exact SOF1| exact RG1'| exact RK1].
    -
      replace (sc <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
      apply implMA_retb.
      apply implMA_from_evtF. zstep. if_cases K; zify_cond K; [exfalso; rewrite ?unsigned_lit in K by lia; lia|].
      zstep. zstep. apply evtF_done.
      eapply free_return; [unfold COUNT_MAX; lia| exact HP1| exact ATXR1| exact BA2| exact SOF1| exact RG1'| exact RK1].
  Qed.
End D.
End CANSEC1.
End AD_main_D.
