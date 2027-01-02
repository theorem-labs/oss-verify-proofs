(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_main.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: AsanW/AMain_asm ->
   ck/AMain_asm; AsanMain -> ck/AsanMain; Spec/AsanHandoff -> ck/PAAsanStart (a Require sentence that then names two
   folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules
   it replaces loaded it: it sets Keyed Unification for every file that loads it (Global Set); the rest word for word;
   lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia
   likewise; Proof using lines that clear unused section variables on 4 section lemmas. Addresses of this build written
   as names of its symbol module, Symbols.Asan, with offsets. This change also deletes three notations that no proof
   uses; its tactics fix_ret and rpc are Local; 1 Local redefinition that sets the tactic hook addr_diff back to its
   release body, copied (renamed with _default) in the Defaults_ modules of ck/C7_1.v; a Require of ck/C7.v, in place of
   the release text's Requires of AD_ctx, AD_diag, AD_kit, AD_main_A, AD_main_B1, AD_main_B2, AD_main_B3, AD_main_B4,
   AD_main_C, AD_main_D, AD_target_run, I_memcpy, I_printf_formats, I_read and Stdio_kit2, which are modules of the
   merged ck/ files; 7 Import sentences of modules of the merged ck/ files (for example Import C7_1.ABase), with 1
   Require sentence of the release text split into parts around them. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AD_handoff.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: Spec/AsanHandoff ->
   ck/PAAsanStart; AsanMain -> ck/AsanMain; AsanW/AD_main -> ck/PAD_main; AsanW/AMain_asm -> ck/AMain_asm;
   AsanW/AD_handoff0 -> ck/PAD_handoff0 (a Require sentence that then names two folders is split by folder);
   Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules it replaces loaded it: it
   sets Keyed Unification for every file that loads it (Global Set); the rest word for word; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 4 section lemmas. Addresses of this build written as names of its symbol module,
   Symbols.Asan, with offsets; the Require of F_module_dtor removed, as another of its Requires already loads it (the
   Import of F_module_dtor kept); 1 Local redefinition that sets the tactic hook addr_diff back to its release body,
   copied (renamed with _default) in the Defaults_ modules of ck/C7_1.v; 1 other Local redefinition, of acc_facts, with
   the body that a release file gives it, but with names in it written with a longer module path in front (for example
   BND_ok as C7_2.I_read.BND_ok); a Require of ck/C7.v, in place of the release text's Requires of AD_ctx, AD_kit,
   AD_main_A, AD_main_B4, AD_main_C and ARepInit_kit, which are modules of the merged ck/ files; 7 Import sentences of
   modules of the merged ck/ files (for example Import C7_1.ABase), with 1 Require sentence of the release text split
   into parts around them; 1 Import sentence by full module path, of Strnlen_iface, AExit, F_module_dtor and
   ADriver_iface. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: three div/mod goals are proved with only the hypotheses that they need. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMain_closed.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: Spec/AsanHandoff ->
   ck/PAAsanStart; AsanMain -> ck/AsanMain; AsanW/AResv -> ck/PAResv; AsanW/ARepInit_A -> ck/PARepInit_A; AsanW/ARepInit
   -> ck/PARepInit; AsanW/ARepInit_S -> ck/PARepInit_S; AsanW/ARepInit_glue -> ck/PARepInit_glue; AsanW/AMain_asm ->
   ck/AMain_asm; AsanW/AD_handoff -> ck/PAD_handoff; AsanW/ATsafeMain -> the module PTsafeMain of ck/C7.v (a Require
   sentence that then names two folders is split by folder); Spec/MallocCtrl required (not imported) after the first ck
   Require line, as the modules it replaces loaded it: it sets Keyed Unification for every file that loads it (Global
   Set); the qualified names ATsafeMain.x made C7.PTsafeMain.x (7 places: A0, A0_ashc, A0_init); its lines 65-72
   (model_ok) left out: the module AsanModelOK of ck/C7.v holds it; the rest word for word; lia's entry points first run
   ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 6 section lemmas; 1 other Local redefinition, of acc_facts, with the body that a
   release file gives it, but with names in it written with a longer module path in front (for example BND_ok as
   C7_2.I_read.BND_ok); a Require of ck/C7.v, in place of the release text's Requires of ADepot_init, AHarness_closed,
   AInstance, AQConst, ASec, CkA_closed, F_adepot, F_amalloc_arep and Strnlen_proof, which are modules of the merged ck/
   files; 10 Import sentences of modules of the merged ck/ files (for example Import C7_1.ABase), 8 of them between the
   parts of 1 Require sentence of the release text, which is split around them; in 1 sentence besides those 7 places and
   the Local redefinitions, a name written with the merged ck/ file and module that hold it in front
   (CkA_closed.ck_fuzz_A as C7.CkA_closed.ck_fuzz_A). *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: copied from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AMain_closedI.v at
   theorem-labs/oss-verify-proofs@07c9dc0b0c67, with these modules of its Require lines re-pointed: AsanMain ->
   ck/AsanMain; AsanW/ATsafeMain -> the module PTsafeMain of ck/C7.v; AsanW/AMain_asm -> ck/AMain_asm;
   AsanW/AMain_closed -> ck/PAMain_closed (a Require sentence that then names two folders is split by folder);
   Spec/MallocCtrl required (not imported) after the first ck Require line, as the modules it replaces loaded it: it
   sets Keyed Unification for every file that loads it (Global Set); the qualified name ATsafeMain.x made
   C7.PTsafeMain.x (1 place: A0); its lines 19-26 (asan_impl_closed) left out: W5 comes from asan_walk_of_adrv of the
   module AsanModelOK of ck/C7.v; the rest word for word; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 1
   section lemma; 1 other Local redefinition, of acc_facts, with the body that a release file gives it, but with names
   in it written with a longer module path in front (for example BND_ok as C7_2.I_read.BND_ok); a Require of ck/C7.v, in
   place of the release text's Requires of AInstance, AInstanceF and AInstanceM, which are modules of the merged ck/
   files; 3 Import sentences of modules of the merged ck/ files (for example Import C7_1.ABase), with 1 Require sentence
   of the release text split into parts around them. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; lines that got too
   long are broken; 2 comments are reworded in the modules PAD_handoff (1), PAMain_closed (1); 3 comments are removed in
   the modules PAD_main (1), PAD_handoff (2); a new comment says what the modules hold; the proofs are the sources' own;
   the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAD_main.v,
   sha256 b489c1815bbfdfb2e2ac8549bf961409b185a1e92d080f26de870c7e8496fae0;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAD_handoff.v,
   sha256 ac793134b0f7002d6cca923c739e3051d850b3797c23145d7c5e06e3a1baa43c;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAMain_closed.v,
   sha256 a7bd6ae5cfc6eb8d13dd6b46059bf49cce29d8013d075c623dab3843202e2fca;
   projects/zlib/checksum_fuzzer/proofs/lib/ck/PAMain_closedI.v,
   sha256 027d813db7348f6b97012d4eb10535fe37810b7201ee2d2f1c489a9ba87b7324. *)
(* 4 modules, each named after the file that it was; other files name them AsanHandoff_Main.<module>. What they hold:
   - the hand-over from the start-up to main in the ASan build, and the run from there: PAD_main, PAD_handoff,
     PAMain_closed, PAMain_closedI. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation Strings.String NArith.NArith.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.StackLayout EquivalenceDefinition.Equivalence.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image
  MachineStepsAndNumberGoals SysStep ITree Nodes Decode Arr FP MonadX Bytes InitMem Mem Cells Frame
  MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require DrvAgree Keeps FmtFp
  F_fmt_fp_lib Printf_fmts Printf_pieces RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Monad Stdio
  Driver ProgramModel Prog AsanCtrl AsanEmbed ProgA AsanProgDeps MallocCtrl.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require ExecF ITreeA SysStepF Shadow
  StepF AsanMachineSteps_MmapAnswers.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require AImg ABase RtCells AProto
  AsanStatementsAndWalkKit F_syscalls StdioFiles Stdio_kit Stdio_iface AsanStatementsAndOutput MonadF Strnlen_iface
  AsanOutputAndExit ABytes AExit AsanRuntimeState.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.ck Require C7 AMain_asm AsanMain PAAsanStart PAD_handoff0
  AsanHandoff_Allocator.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AS Require AsanMainEntry MainFactsAsan
  MainEntry.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only Require TopLevel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.CkA Require
  AsanChecksumImageAndStatements.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require PImg.

Module PAD_main.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation
  Stdlib.Strings.String.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem.
Import DrvAgree Keeps FmtFp F_fmt_fp_lib Printf_fmts Printf_pieces.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import ExecF ITreeA SysStepF Shadow.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABase.
Import C7_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.RtCells.
Import C7_2.RtCells.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface AsanStatementsAndWalkKit.AUri_kit AsanStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.F_syscalls.
Import C7_2.F_syscalls.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Stdio_kit.
Import C7_2.Stdio_kit C7_2.Stdio_kit2.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Stdio_iface
  AsanStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.MonadF.
Import C7_2.MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Strnlen_iface.
Import C7_9.I_printf_formats C7_2.I_read C7_2.I_memcpy.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.ADriver_iface C7_2.AF_atexit C7_2.AD_kit C7_2.AD_ctx C7_9.AD_diag C7_9.AD_main_A C7_10.AD_main_B1
  C7_10.AD_main_B2 C7_10.AD_main_B3 C7_10.AD_main_B4 C7_10.AD_main_C C7_10.AD_main_D C7_9.AD_target_run.
Import AMain_asm.
Import AsanMain.
Import PAAsanStart.
Import StepF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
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

Local Ltac rpc := apply ret_pc_even; [lia| reflexivity].
Local Ltac fix_ret := match goal with |- context [ret_pc (Z_to_bv 64 ?n)] =>
  lazymatch n with Zpos _ => idtac end; replace (ret_pc (Z_to_bv 64 n)) with (Z_to_bv 64 n) by (symmetry; rpc) end.
Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Notation wz := (Z_to_bv 64).

Section CANSEC1. Context {rc : runConstT}.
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
  Notation arg0 := (map bv_unsigned (nth 0 argv [])).
  Notation arg1 := (map bv_unsigned (nth 1 argv [])).
  Notation ABASE' j8 := (ABASE usp TID S0 S1 S2 S3 S4 S5 S6 S7 j8 RSTK canary).
  Notation AMFRAME' j8 := (AMFRAME usp S0 S1 S2 S3 S4 S5 S6 S7 j8).
  Notation LO := (ALO usp).
  Notation RNGS' := (RNGS rng_fs usp RSTK L argv P0 P1 slack0 slack1 RA0 RA1).
  Notation AARGV' := (AARGV usp argv P0 P1 slack0 slack1 RA0 RA1).
  Let WOKo := WOK_outside usp USP16 USPLO USPHI.
  Let geoA' := geoA usp USP16 USPLO USPHI.
  Hypothesis UM_e48 : In [AMALLOC_PC; Symbols.Asan.s_main_p54] (al_U L).
  Hypothesis UM_e9c : In [AMALLOC_PC; Symbols.Asan.s_main_pa8] (al_U L).
  Hypothesis UF_ec0 : In [AFREE_PC; Symbols.Asan.s_main_pcc] (al_U L).
  Hypothesis UF_ff0 : In [AFREE_PC; Symbols.Asan.s_main_p1fc] (al_U L).
  Hypothesis UM_14c : In [AMALLOC_PC; Symbols.Asan.s_target_run_p64] (al_U L).
  Hypothesis UF_1a0 : In [AFREE_PC; Symbols.Asan.s_target_run_pf8] (al_U L).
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
    implMA RNG (ra <- read_all ioS amalloc_M afree_M ASTAGE arg1 ;;
                match ra with RdExit => mret 2 | RdDone buf content => main_rest buf content end) st RQEXIT ms.
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI CI_WF HT SPG BOT DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN argv P0 P1 slack0 slack1
    RA0 RA1 VARGV UM_e48 UM_e9c UF_ec0 UF_ff0 UM_14c UF_1a0 UM0 UF0 HUL. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs;
    @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L;
    @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI; @DRV_CI; @CI_WF; @HT; @SPG; @BOT; @DMALLOC; @DFREE; @DFREEN;
    @ASHENV; @FUZZ; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @VARGV; @UM_e48; @UM_e9c; @UF_ec0; @UF_ff0;
    @UM_14c; @UF_1a0; @UM0; @UF0; @HUL]).
    intros E2 RNG st ms HP1.
    destruct HP1 as (t0 & t1 & t2 & a2 & a3 & a4 & a5 & a6 & a7 & t3 & t4 & t5 & t6 & fc & mm & j8 & -> & BA & SOI & RK & AH & ARG & RG & U8 & FRM & SJ).
    eapply implMA_bind with (Q1 := POSTB' j8).
    { eapply (amain_read_all AI rng_fs); eassumption. }
    cbv beta. intros ra s' RNG' ms' PB. destruct ra as [|buf content]; cbn [POSTB] in PB.
    - apply implMA_ret. apply evtF_done. exact PB.
    - eapply (phaseC AI rng_fs); try eassumption.
      intros DATA A cap cw Lc cfg sc s1 RNG1 ms1 HC R0. rewrite HC.
      eapply (phaseDE AI rng_fs); eassumption.
  Qed.

  Theorem amain_proofA : forall RNG st ms, AENTRY' RNG st ms ->
    implMA RNG (main_model ioS amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan) (alloc_countA AAllocAsan) (argv_Z argv)) st
           (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.
  Proof using rc AI rng_fs rng_fs_mono usp TID S0 S1 S2 S3 S4 S5 S6 S7 S8 S9 S10 S11 RSTK canary L RSTK_lo RSTK_hi
    RSTK_rlo USP16 USPLO USPHI DRV_CI CI_WF HT SPG BOT DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN argv P0 P1 slack0 slack1
    RA0 RA1 VARGV UM_e48 UM_e9c UF_ec0 UF_ff0 UM_14c UF_1a0 UM0 UF0 HUL. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs;
    @rng_fs_mono; @usp; @TID; @S0; @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @L;
    @RSTK_lo; @RSTK_hi; @RSTK_rlo; @USP16; @USPLO; @USPHI; @DRV_CI; @CI_WF; @HT; @SPG; @BOT; @DMALLOC; @DFREE; @DFREEN;
    @ASHENV; @FUZZ; @HSTRN; @argv; @P0; @P1; @slack0; @slack1; @RA0; @RA1; @VARGV; @UM_e48; @UM_e9c; @UF_ec0; @UF_ff0;
    @UM_14c; @UF_1a0; @UM0; @UF0; @HUL]).
    intros RNG st ms AM.
    destruct (Z.eq_dec argc 2) as [E2|NE2].
    2: { eapply (amain_usage AI rng_fs); eassumption. }
    rewrite (main_model_eq argv E2).
    eapply implMA_mono with (Q := RQEXIT); [| intros code s' RNG' ms' H; exact H].
    eapply implMA_evtF with (P := AP1' RNG st).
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
    /\ In [AMALLOC_PC; Symbols.Asan.s_main_p54] (al_U L) /\ In [AMALLOC_PC; Symbols.Asan.s_main_pa8] (al_U L) /\ In
      [AFREE_PC; Symbols.Asan.s_main_pcc] (al_U L)
    /\ In [AFREE_PC; Symbols.Asan.s_main_p1fc] (al_U L) /\ In [AMALLOC_PC; Symbols.Asan.s_target_run_p64] (al_U L) /\ In
      [AFREE_PC; Symbols.Asan.s_target_run_pf8] (al_U L)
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
    implMA RNG (main_model (ioA AAllocAsan) amalloc_M afree_M ASTAGE (alloc_initA AAllocAsan) (runA AAllocAsan)
                           (alloc_countA AAllocAsan) (argv_Z (in_argv inp))) s0
           (fun code s' RNG' ms' => aat_exit code s' RNG' ms') ms.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN. ltac2:(PinC.pin_clear [@rc;
    @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @CI_WF; @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN; @L; @usp; @TID; @S0;
    @S1; @S2; @S3; @S4; @S5; @S6; @S7; @S8; @S9; @S10; @S11; @RSTK; @canary; @P0; @P1; @slack0; @slack1; @RA0; @RA1;
    @HUL; @VARGV]).
    intros L RNG inp s0 ms HP.
    destruct HP as (usp & TID & S0 & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8 & S9 & S10 & S11 & RSTK & canary & P0 & P1 & slack0 & slack1 & RA0 & RA1
                    & H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & U1 & U2 & U3 & U4 & U5 & U6 & U7 & U8 & HUL & VARGV & AM).
    eapply (amain_proofA AI rng_fs); eassumption.
  Qed.

  Corollary adrv_of_walks : forall (A0 : (nat -> Z) -> alw),
    (forall en inp w V m ms mo,
       valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp -> amain_open en inp w V m ms mo ->
       atop_of (en_sp en) = ATOP ->
       exists L, apat_mainA AI rng_fs L (RNG0 A0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms) ->
    adrv_stmt A0.
  Proof using rc AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN ASHENV FUZZ HSTRN. ltac2:(PinC.pin_clear [@rc;
    @AI; @rng_fs; @rng_fs_mono; @DRV_CI; @CI_WF; @DMALLOC; @DFREE; @DFREEN; @ASHENV; @FUZZ; @HSTRN]). intros A0 APAT.
    exact (adrv_of_parts A0 (apat_mainA AI rng_fs) APAT amain_packed). Qed.
End Packed.
End CANSEC1.
End PAD_main.

Module PAD_handoff.
(* Over ck/PAD_handoff0.v; the stack floor is ALO = usp - 6144512. *)
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  Stdlib.Sorting.Permutation Stdlib.Strings.String.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX Bytes InitMem Mem
  Cells OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame.
Import DrvAgree.
Import Prelim STree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver
  ProgramModel.Adapter Prog AsanCtrl AsanEmbed ProgA AsanProgDeps.
Import PAAsanStart.
Import ExecF ITreeA SysStepF Shadow AsanMachineSteps_MmapAnswers.ModelX.
Import AsanMainEntry.MainExport MainFactsAsan MainEntry.
Import TopLevel.
Import AsanMain.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABase.
Import C7_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABytes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.RtCells.
Import C7_2.RtCells.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AProto
  AsanStatementsAndWalkKit.AMalloc_iface AsanStatementsAndWalkKit.AUri_kit AsanStatementsAndWalkKit.AHarness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.F_syscalls.
Import C7_2.F_syscalls.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Stdio_kit.
Import C7_2.Stdio_kit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Stdio_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.MonadF.
Import C7_2.MonadF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Strnlen_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AExit
  AsanOutputAndExit.F_module_dtor
  AsanOutputAndExit.ADriver_iface.
Import C7_2.ADriver_iface C7_2.AF_atexit C7_2.AD_kit C7_2.AD_ctx C7_9.AD_main_A C7_10.AD_main_B4 C7_10.AD_main_C.
Import PAD_main AMain_asm.
Import AsanRuntimeState.ALayout.
Import C7_5.ARepInit_kit.
Import PAD_handoff0.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac div8_goal := repeat match goal with |- context [?x / 8] =>
    lazymatch goal with _ : 8 * (x / 8) <= x |- _ => fail | _ => idtac end;
    pose proof (Z.mul_div_le x 8 ltac:(lia)); pose proof (Z.mul_succ_div_gt x 8 ltac:(lia)) end.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts Bf ::= pose
  proof C7_2.I_read.BND_ok as Bf; unfold C7_2.I_read.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in Bf.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C7_1.Defaults_Step.addr_diff_default E A.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Definition UDRV : list (list Z) :=
  [[AMALLOC_PC; Symbols.Asan.s_main_p54]; [AMALLOC_PC; Symbols.Asan.s_main_pa8]; [AFREE_PC; Symbols.Asan.s_main_pcc];
    [AFREE_PC; Symbols.Asan.s_main_p1fc];
   [AMALLOC_PC; Symbols.Asan.s_target_run_p64]; [AFREE_PC; Symbols.Asan.s_target_run_pf8]; [AMALLOC_PC]; [AFREE_PC]]%Z.

Definition LDRV (V : nat -> Z) (w : bool) : alayout := mkALayout (LV V) w UDRV.

Lemma HU_LDRV : forall V w, HU (LDRV V w).
Proof using . ltac2:(PinC.pin_clear []). intros V w. unfold HU, LDRV, UDRV. cbn [al_U]. repeat split; cbn; tauto. Qed.

Definition RSTK0 (usp : Z) : region := mkRegion (ALO usp) (usp + -112) (ALO usp - usp mod 64) (usp - usp mod 64).

Section Handoff.
  Variable AI : AMallocIface.
  Variable rng_fs : alayout -> footprint -> Prop.
  Variable A0 : (nat -> Z) -> alw.
  Hypothesis A0I : A0_init_stmt A0.

  Definition aheap_init_stmt : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp -> amain_open en inp w V m ms mo ->
      atop_of (en_sp en) = ATOP ->
      AHEAP AI (LDRV V w) (RNG0 A0 V mo) (aps_m (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP)) [] m.
  Hypothesis AHEAP_INIT : aheap_init_stmt.

  Definition aresv_init_stmt : Prop :=
    forall en inp w V m ms mo,
      valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp -> amain_open en inp w V m ms mo ->
      aresv_ok (LDRV V w) (resv_of V).
  Hypothesis ARESV_INIT : aresv_init_stmt.

  Definition rng_fs_init_stmt : Prop :=
    forall V w mo, Forall (pfact_ok V) asan_pure_facts -> 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP ->
      rng_fs (LDRV V w) (RNG0 A0 V mo).
  Hypothesis RNGFS_INIT : rng_fs_init_stmt.

  Lemma A0I' : forall V (p : word), bv_unsigned p mod 4096 = 0 -> aallowed (allow_of 2147450880 V asan_vis) p -> A0 V p.
  Proof using A0 A0I. ltac2:(PinC.pin_clear [@A0; @A0I]). intros V p H1 H2. apply A0I; assumption. Qed.

  Theorem apat_main_extract : forall en inp w V m ms mo,
    valid_entry (mkImage asegs a_init_pc a_phdrs) en inp -> valid_input_either inp -> amain_open en inp w V m ms mo ->
    atop_of (en_sp en) = ATOP ->
    exists L, apat_mainA AI rng_fs L (RNG0 A0 V mo) inp (aps_init (a_space_beg0 V) (a_ptr_array0 V) (resv_of V) ATOP) ms.
  Proof using rc AI rng_fs A0 A0I AHEAP_INIT ARESV_INIT RNGFS_INIT. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @A0; @A0I;
    @AHEAP_INIT; @ARESV_INIT; @RNGFS_INIT]).
    intros en inp w V m ms mo VE VI AM HA. exists (LDRV V w).
    pose proof (AHEAP_INIT en inp w V m ms mo VE VI AM HA) as AH. pose proof (ARESV_INIT en inp w V m ms mo VE VI AM) as ARK.
    destruct en as [sp brk0 mbase rdraw]. rewrite (valid_entry_either _ _ _ _ _ _ _ _ VI) in VE. destruct VE as (VSP & _ & _ & FITS & LOK). cbn [en_sp en_draw en_mmap_base] in *.
    (* the launch conjunct gives the block's geometry, the stack VMA's end (page aligned,
       at most 2^47) and the image's no-wrap bound *)
    pose proof (geom_of_launch Sv48 inp sp brk0 mbase rdraw LOK) as GEOM.
    pose proof (top_of_launch inp sp brk0 mbase rdraw LOK) as THI. change sp_window_hi with (2^47) in THI.
    assert (T8 : bv_unsigned (ed_top rdraw) mod 8 = 0).
    { pose proof LOK as LOK0. cbn [entry_launch_ok_va] in LOK0. destruct LOK0 as ((TM & _ & _) & _ & _).
      unfold page_size in TM. clear -TM. Z.div_mod_to_equations. lia. }
    pose proof (entry_stack_image_no_wrap Sv48 inp mbase a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc)) sp brk0 rdraw LOK) as NW.
    destruct VSP as (SPLO & SPHI & SP16). unfold sp_window_lo in SPLO. unfold sp_window_hi in SPHI. unfold entry_stack_fits, sp_window_hi in FITS.
    pose proof VI as (VARGV & VENVP & _).
    destruct AM as (Hms & HVR & PIN & HMF & HPF & HAF & MI & ST & HID & SH0 & AMOD). cbn [en_sp en_brk en_draw] in *.
    apply Forall_app in HMF as [HM HMW]. apply Forall_app in HPF as [HP HPW].
    destruct PIN as (PV0 & PV6 & PV10 & USP & PV1 & PV2 & PV3 & PV7 & PV4 & PV5 & PV8 & PV9 & PV11).
    unfold atop_of in HA.
    set (usp := bv_unsigned sp) in *.
    set (argv := in_argv inp) in *. set (envp := in_envp inp) in *.
    set (RNG := RNG0 A0 V mo).
    assert (HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP) by (rewrite USP; exact HA).
    assert (USP3 : 32768 * V 0%nat + (16 * V 6%nat + 4096 * V 10%nat) = usp) by (clear - USP; lia).
    pose proof (A0I' V) as AL. change (A0 V) with (A0 V) in AL.
    assert (RNGE : RNG = fp_ok (m_vm_lazy (MX mo [])) (A0 V)) by reflexivity.
    pose proof (tid_range V HP) as TID.
    pose proof (argc_pos := proj1 VARGV). cbv beta in argc_pos.
    assert (SPAN24 : usp + 24 <= 2^47).
    { (* usp + 24 <= str_base <= the stack VMA's end <= 2^47 *)
      pose proof (sb_ge inp mbase a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc)) sp rdraw GEOM) as SG. unfold str_base in SG. pose proof (lsb_eq (in_argv inp) (in_envp inp) (in_execfn inp)).
      pose proof (total_arg_bytes_nonneg (in_argv inp)). pose proof (total_arg_bytes_nonneg (in_envp inp)). subst usp argv envp. lia. }
    assert (USPLO : ATOP + 8388608 <= usp) by (subst usp; lia).
    assert (GEO : ATOP <= ALO usp /\ ALO usp + 6144512 = usp /\ KHIGH <= ALO usp) by (unfold ALO, KHIGH in *; lia).
    destruct GEO as (G1 & G2 & G3).
    assert (SPG : usp = al_sp0 (LDRV V w)) by (unfold LDRV; rewrite LV_sp0; lia).
    assert (TOPR : usp - 160 <= al_top (LDRV V w) <= 2^47).
    { unfold al_top. rewrite <- SPG. unfold page_round_up_Z, page_size. clear -SPAN24. Z.div_mod_to_equations. lia. }
    assert (TOPR' : al_top (LDRV V w) <= usp + 3935) by (unfold al_top; rewrite <- SPG; unfold page_round_up_Z, page_size; Z.div_mod_to_equations; lia).
    assert (BOT : ATOP + 4096 <= ALO usp) by (unfold ALO; lia).
    assert (M64 : 0 <= usp mod 64 < 64 /\ (usp - usp mod 64) mod 64 = 0 /\ (ALO usp - usp mod 64) mod 64 = 0).
    { unfold ALO. clear. Z.div_mod_to_equations. lia. }
    destruct M64 as (M64a & M64b & M64c).
    assert (IMGHI : usp + Z.of_nat (length (entry_stack_image inp mbase a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc)) sp rdraw)) <= 2^64) by (subst usp; lia).
    (* amain_at's hidden range reaches the whole strings block *)
    assert (HID' : forall z, str_base (ed_top rdraw) argv envp (in_execfn inp) <= z < str_base (ed_top rdraw) argv envp (in_execfn inp) + Z.of_nat (length (SBLK inp)) ->
                     m (wa z) = wrap_mem inp mbase a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc)) sp rdraw (wa z)).
    { intros z Hz. apply HID. unfold hidden_arg. cbn [en_sp en_draw]. right.
      rewrite SBLK_end in Hz. unfold Wpad. cbn [en_sp en_draw].
      pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL. unfold str_base, head_len in *. subst argv envp usp. lia. }
    (* str_base in amain_at's variables (V 4 = the pad, V 11 = the parity, 27 + 2 r auxv pairs) *)
    assert (SBV : str_base (ed_top rdraw) argv envp (in_execfn inp) = 32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat))))) + (472 + 32 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp)))).
    { pose proof (pad_len_eq _ _ _ _ _ _ GEOM) as PL. pose proof (head_len_eq (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp)) as HL.
      assert (AXC : Z.of_nat (auxv_count (kb_rseq (in_kernel inp))) = 27 + 2 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp)))
        by (unfold auxv_count, AsanPlanCore.APC.rseq_z; destruct (kb_rseq (in_kernel inp)); reflexivity).
      unfold Wpad in PV4. cbn [en_sp en_draw] in PV4. unfold gap_len in HL. unfold argc, envc in HL.
      unfold str_base. subst argv envp usp. rewrite PV1, PV2, PV4, PV11. lia. }
    assert (A0S : exists s0, nth_error argv 0 = Some s0 /\ nth 0 argv [] = s0).
    { subst argv. destruct (in_argv inp) as [|a l]; [cbn in argc_pos; lia|]. exists a. split; reflexivity. }
    destruct A0S as (s0 & Hn0 & En0).
    destruct (arg_pack V inp mbase a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc)) sp rdraw m HM HP GEOM IMGHI T8 THI USPLO HAT HID' 0 s0 Hn0)
      as (off0 & slack0 & RA0 & Hp0 & Ho0 & BY0 & SL0 & P024 & SC0 & LT0 & IR0 & RLO0 & RLO0' & RHI0 & END0).
    fold argv envp in Hp0, BY0, SL0, P024, IR0, END0.   (* arg_pack states its block over in_argv inp *)
    assert (Eoff0 : off0 = 0).
    { subst argv. destruct (in_argv inp) as [|a l]; [discriminate|]. cbn in Hp0. injection Hp0. lia. }
    assert (A1S : exists P1 (slack1 : list byte) (RA1 : region),
              2 <= Z.of_nat (length argv) ->
              P1 = str_base (ed_top rdraw) argv envp (in_execfn inp) + Z.of_nat (length s0) + 1
              /\ bytes_at asegs m P1 (nth 1 argv [] ++ Z_to_bv 8 0 :: slack1)
              /\ (- (P1 + Z.of_nat (length (nth 1 argv [])) + 1)) mod 8 <= zlength slack1
              /\ usp + 24 <= P1
              /\ shclean m (r_lo RA1) (r_hi RA1) (r_rlo RA1) (r_rhi RA1) /\ r_lo RA1 < r_hi RA1
              /\ inreg RA1 P1 (Z.of_nat (length (nth 1 argv [])) + 1 + zlength slack1)
              /\ usp + -112 <= r_rlo RA1 /\ ATOP <= r_rlo RA1 /\ r_rhi RA1 <= 2^47
              /\ P1 + Z.of_nat (length (nth 1 argv [])) + 1 + zlength slack1 <= 2^47).
    { destruct (nth_error argv 1) as [s1|] eqn:Hn1.
      - destruct (arg_pack V inp mbase a_phdrs (Z_to_bv 64 (Z.of_N a_init_pc)) sp rdraw m HM HP GEOM IMGHI T8 THI USPLO HAT HID' 1 s1 Hn1)
          as (off1 & slack1 & RA1 & Hp1 & Ho1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1).
        assert (En1 : nth 1 argv [] = s1) by (apply nth_error_nth; exact Hn1).
        assert (Eoff1 : off1 = Z.of_nat (length s0) + 1).
        { clear - Hp1 Hn0 Hn1. subst argv. destruct (in_argv inp) as [|a [|b l]]; try discriminate. cbn in Hn0, Hp1. injection Hn0 as ->. injection Hp1. lia. }
        exists (str_base (ed_top rdraw) argv envp (in_execfn inp) + off1), slack1, RA1. intros _. rewrite En1. subst off1.
        repeat match goal with |- _ /\ _ => split end; try assumption. all: lia.
      - exists 0, [], RA0. intros H2. exfalso. apply nth_error_None in Hn1. lia. }
    destruct A1S as (P1 & slack1 & RA1 & A1F).
    unfold apat_mainA.
    exists usp, (V 44%nat), (Z_to_bv 64 (usp + 8)), (Z_to_bv 64 (Z.of_nat (length argv))), (Z_to_bv 64 AMAIN), (Z_to_bv 64 (usp + 8 * Z.of_nat (length argv) + 16)),
           (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0).
    exists (RSTK0 usp), (Z_to_bv 64 (V 45%nat)), (str_base (ed_top rdraw) argv envp (in_execfn inp)), P1, slack0, slack1, RA0, RA1.
    unfold RSTK0. cbn [r_lo r_hi r_rlo r_rhi].
    split; [lia|]. split; [lia|]. split; [lia|]. split; [exact SP16|]. split; [exact USPLO|]. split; [exact SPAN24|].
    split; [lia|]. split; [exact SPG|]. split; [exact BOT|].
    do 8 (split; [unfold LDRV, UDRV; cbn; tauto|]). split; [apply HU_LDRV|].
    split; [subst argv; exact VARGV|].
    unfold AENTRY. subst ms.
    exists (Z_to_bv 64 (V 712%nat)), (Z_to_bv 64 (V 713%nat)), (Z_to_bv 64 (V 714%nat)),
           (Z_to_bv 64 (usp + 8 * Z.of_nat (length argv) + 16)), (Z_to_bv 64 0x6000000000000000),
           (Z_to_bv 64 (V 715%nat)), (Z_to_bv 64 (V 716%nat)), (Z_to_bv 64 (V 717%nat)), (Z_to_bv 64 (V 718%nat)),
           (Z_to_bv 64 (V 719%nat)), (Z_to_bv 64 (V 720%nat)), (Z_to_bv 64 (V 721%nat)), (Z_to_bv 64 (V 722%nat)), m.
    split. { unfold ASTAGE2_RET, AMAIN_PC, AMAIN, ATP, MainEntry.ARA, MainEntry.AGP, MainEntry.ATP, MainEntry.AMAIN. subst argv. replace (usp + -48) with (usp - 48) by lia. reflexivity. }
    split. { destruct (stk_split _ _ (usp - ASTK) (ALO usp) usp ST ltac:(unfold ALO, ASTK; lia)) as [_ ST2]. exact ST2. }
    split; [exact MI|].
    pose proof (astat_cells V m HM) as AC. pose proof (gdesc_init V m HM) as (GD0 & GD1 & GD2 & GD3 & GD4 & GD5 & GD6 & GD7 & GD8 & GD9 & GD10 & GD11).
    pose proof (astat_shg0 V m HM) as GS0. pose proof (astat_shg1 V m HM) as GS1. pose proof (astat_shg2 V m HM) as GS2. pose proof (astat_shg3 V m HM) as GS3. pose proof (astat_shg4 V m HM) as GS4. pose proof (astat_shg5 V m HM) as GS5. pose proof (astat_shg6 V m HM) as GS6. pose proof (astat_shg7 V m HM) as GS7. pose proof (astat_shg8 V m HM) as GS8. pose proof (astat_shg9 V m HM) as GS9. pose proof (astat_shg10 V m HM) as GS10. pose proof (astat_shg11 V m HM) as GS11.
    pose proof (astat_shd V m HM) as GS12.
    decompose [and] AC.
    split. { unfold ASTAT. repeat match goal with |- _ /\ _ => split end; try assumption. }
    split; [exact (stderr_wfile0_init V m HM)|].
    split; [exact (ssp_guard_init V m HM)|].
    split; [split; [exact (atrun_cells0_init' V m HM)| split; [exact (aincb_init V m HM)| split; [exact (atx_cells1w_init V m HM)| exact (alibc_init V m HM)]]]|].
    split; [exact (harness_sh_init V m HM)|].
    split; [exact (rodata_sh0_init' V m HM)|].
    split. { unfold rclean. cbn [r_lo r_hi r_rlo r_rhi]. split; [| lia]. apply (stack_shclean_init V m HM HP HAT); unfold ALO, Shadow.KEND in *; lia. }
    split; [exact (rclean_stdout_buf_init V m HM)|].
    split; [exact (rclean_stage_init V m HM)|].
    split. { exists (Z_to_bv 64 0). rewrite errno_addr_ATP. exact (errno_init V m HM). }
    split; [exact (stdout_file_init V m HM)|].
    split; [reflexivity|].
    split. { split; [exact ARK| reflexivity]. }
    split; [exact AH|].
    pose proof (argv_ptrs_init V m _ HAF) as [AP0 AP1].
    split. { unfold AARGV. split; [| split].
      - rewrite USP3 in AP0. cbn [u64s]. rewrite app_nil_r.
        rewrite SBV. exact AP0.
      - unfold astring. fold argv. rewrite En0. rewrite Eoff0, Z.add_0_r in *.
        repeat match goal with |- _ /\ _ => split end; try assumption.
        + unfold F_fmt_fp_lib.zb. rewrite (zbytes_map_unsigned' s0). exact BY0.
        + destruct (arg_facts 0 argv VARGV 0) as [F _]. rewrite En0 in F. exact F.
        + unfold zlength in *. rewrite length_map. exact SL0.
        + destruct (arg_facts 0 argv VARGV 0) as [_ F]. rewrite En0 in F. exact F.
        + unfold rclean. split; [exact SC0| exact LT0].
        + unfold zlength in *. rewrite length_map. exact IR0.
        + clear - RLO0. lia.
      - intros HARGC2. fold argv. destruct (A1F HARGC2) as (EP1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1). split.
        + rewrite USP3 in AP1. cbn [u64s]. rewrite app_nil_r.
          replace P1 with (Z.b2z ((1 mod two64) <? (V 1%nat mod two64)) * (32768 * V 0%nat + (8 * V 1%nat + (8 * V 2%nat + (V 3%nat + (V 4%nat + (16 * V 6%nat + (4096 * V 10%nat + 8 * V 11%nat)))))) + (473 + 32 * AsanPlanCore.APC.rseq_z (kb_rseq (in_kernel inp))))); [exact AP1|].
          rewrite EP1, SBV.
          assert (L0 : Z.of_nat (length s0) = V 3%nat) by (rewrite PV3, <- En0; reflexivity).
          rewrite L0.
          assert (B1 : (1 mod two64) <? (V 1%nat mod two64) = true).
          { unfold two64. rewrite (Z.mod_small 1) by lia. rewrite (Z.mod_small (V 1%nat)) by (rewrite PV1; subst argv; lia).
            apply Z.ltb_lt. rewrite PV1. subst argv. lia. }
          rewrite B1. cbn [Z.b2z]. lia.
        + unfold astring.
          repeat match goal with |- _ /\ _ => split end; try assumption.
          * unfold F_fmt_fp_lib.zb. rewrite (zbytes_map_unsigned' (nth 1 argv [])). exact BY1.
          * destruct (arg_facts 0 argv VARGV 1) as [F _]. exact F.
          * unfold zlength in *. rewrite length_map. exact SL1.
          * destruct (arg_facts 0 argv VARGV 1) as [_ F]. exact F.
          * unfold rclean. split; [exact SC1| exact LT1].
          * unfold zlength in *. rewrite length_map. exact IR1.
          * clear - RLO1. lia. }
    split. { unfold RNGS. subst RNG. unfold RNG0, rrng, RFMT, RBstdout. cbn [r_rlo r_rhi].
      pose proof (rng_stackside (m_vm_lazy (MX mo [])) (A0 V) V AL HP HAT) as RS. pose proof (rng_stackside_sh (m_vm_lazy (MX mo [])) (A0 V) V AL HP HAT) as RSS.
      pose proof (rng_image (m_vm_lazy (MX mo [])) (A0 V) V AL) as RI. pose proof (rng_image_sh (m_vm_lazy (MX mo [])) (A0 V) V AL) as RIS.
      unfold MainEntry.ACEIL in *. fold argv. rewrite En0. rewrite Eoff0, Z.add_0_r in *.
      repeat match goal with |- _ /\ _ => split end.
      - apply RS; lia.
      - apply RS; lia.
      - apply RI; lia.
      - apply RIS; lia.
      - apply RNGFS_INIT; [exact HP| exact HAT].
      - apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia.
      - replace (shad 0x10000) with 2147459072 by reflexivity. replace (shad
        Symbols.Asan.s__ZN6__lsanL16kStdSuppressionsE_p5) with 2147467672 by reflexivity. apply RIS; lia.
      - replace (shad Symbols.Asan.s_ofl_lock) with 2148231696 by reflexivity. replace (shad 0x5f54c0) with 2148231832
        by reflexivity. apply RIS; lia.
      - intros b Hb. apply rng_empty. exact Hb.
      - apply RS; unfold zlength in *; rewrite ?length_map; lia.
      - destruct SC0 as (_ & HL0 & _). unfold hull64, Shadow.KEND in HL0.
        apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia.
      - intros HARGC2. destruct (A1F HARGC2) as (EP1 & BY1 & SL1 & P124 & SC1 & LT1 & IR1 & RLO1 & RLO1' & RHI1 & END1).
        unfold MainEntry.ACEIL in RLO1'. split.
        + apply RS; unfold zlength in *; rewrite ?length_map; lia.
        + destruct SC1 as (_ & HL1 & _). unfold hull64, Shadow.KEND in HL1.
          apply RSS; rewrite !shad_div; unfold AsanEmbed.ASHOFF; div8_goal; lia. }
    split. { pose proof (stage2_word_init V m HM) as S2W. rewrite USP3 in S2W. exact S2W. }
    exact (astg_init V m HM).
  Qed.

  Hypothesis rng_fs_mono : forall L R R', fp_le R R' -> rng_fs L R -> rng_fs L R'.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv (aci AI).
  Hypothesis CI_WF : forall iv, In iv (aci AI) -> 0 <= fst iv.
  Hypothesis DMALLOC : dmalloc_stmt AI.
  Hypothesis DFREE : dfree_stmt AI.
  Hypothesis DFREEN : dfree_null_stmt AI.
  Hypothesis FUZZ : fuzz_oneA_stmt AI rng_fs.
  Hypothesis HSTRN : strnlen_a_stmt.

  Theorem adrv_closed : adrv_stmt A0.
  Proof using rc AI rng_fs A0 A0I AHEAP_INIT ARESV_INIT RNGFS_INIT rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN FUZZ
    HSTRN. ltac2:(PinC.pin_clear [@rc; @AI; @rng_fs; @A0; @A0I; @AHEAP_INIT; @ARESV_INIT; @RNGFS_INIT; @rng_fs_mono;
    @DRV_CI; @CI_WF; @DMALLOC; @DFREE; @DFREEN; @FUZZ; @HSTRN]).
    exact (adrv_of_walks AI rng_fs rng_fs_mono DRV_CI CI_WF DMALLOC DFREE DFREEN (ashenv_law_holds AI) FUZZ HSTRN A0 apat_main_extract).
  Qed.
End Handoff.

End CANSEC1.
End PAD_handoff.

Module PAMain_closed.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Cells
  MachineStepsAndNumberGoals.Step OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Frame
  Arr InitMem ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes.
Import ExecF ITreeA AsanMachineSteps_MmapAnswers.ModelX.
Import STree AsanCtrl AsanEmbed AsanProgDeps ProgA.
Import PAAsanStart.
Import AsanMainEntry.MainExport MainFactsAsan MainEntry.
Import AsanMain.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABase.
Import C7_1.ABase.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ABytes AsanRuntimeState.ALayout
  AsanRuntimeState.ARep.
Import C7_1.ARep.
Import AsanRuntimeState.AHeapP.
Import C7_1.AHeapP C7_1.AQConst.
Import AsanRuntimeState.ARepQ.
Import C7_1.ARepQ.
Import AsanRuntimeState.ADepot_iface AsanRuntimeState.ADepot.
Import C7_1.ADepot C7_5.ADepot_init C7_1.F_adepot C7_5.F_amalloc_arep.
Import AsanStatementsAndWalkKit.AMalloc_iface AsanStatementsAndWalkKit.AHarness_iface AsanOutputAndExit.ADriver_iface.
Import C7_2.ADriver_iface C7_2.AF_atexit.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.Strnlen_iface.
Import C7_6.Strnlen_proof.
Import AsanHandoff_Allocator.PAResv.
Import C7_11.ASec C7_11.AInstance.
Import AsanHandoff_Allocator.PARepInit_A AsanHandoff_Allocator.PARepInit AsanHandoff_Allocator.PARepInit_S
  AsanHandoff_Allocator.PARepInit_glue AMain_asm PAD_handoff.
Import C7_3.AHarness_closed.
Import C7.PTsafeMain.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts Bf ::= pose
  proof C7_2.I_read.BND_ok as Bf; unfold C7_2.I_read.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in Bf.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Definition rng_fs0 : alayout -> footprint -> Prop := fun _ _ => True.

Section CANSEC1. Context {rc : runConstT}.
Section Closed.
  Let H : aholes := AH adepot_iface AQUAR ASEC_of AFK0.
  Let HL : ahole_laws H := AH_laws.
  Variable AI : AMallocIface.
  Hypothesis E : AHEAP AI = AHEAP_P H.
  Hypothesis CI_OK : forall iv, In iv (aci AI) -> 0 <= fst iv /\ snd iv <= AIMG_HI.
  Hypothesis DRV_CI : forall iv, In iv drv_img_ranges -> In iv (aci AI).

  Lemma UDRV_len : (length UDRV <= 4096)%nat.
  Proof using . ltac2:(PinC.pin_clear []). cbn. lia. Qed.
  Lemma UDRV_traces : Forall (fun u => (length u <= 254)%nat) UDRV.
  Proof using . ltac2:(PinC.pin_clear []). unfold UDRV. repeat constructor. Qed.

  Lemma aheap_init : aheap_init_stmt AI C7.PTsafeMain.A0.
  Proof using rc AI E. ltac2:(PinC.pin_clear [@rc; @AI; @E; @H]).
    intros en inp w V m ms mo HV HI HM HA. rewrite E. unfold H, AH, LDRV.
    apply (aheapP_at_main C7.PTsafeMain.A0 C7.PTsafeMain.A0_init C7.PTsafeMain.A0_ashc UDRV UDRV_len UDRV_traces ASEC_of
      en inp w V m ms mo HV HI HM HA).
    (* amain_open has amain_at's argv-facts conjunct (AS/MainEntry) *)
    pose proof HM as (_ & _ & PIN & HMF & HPF & _ & _ & _ & _ & SH0 & _). apply Forall_app in HMF as [HMF _]. apply Forall_app in HPF as [HPF _].
    assert (HAT : 32768 * V 0%nat + 4096 * V 10%nat + 16 * V 6%nat - 8388608 = ATOP).
    { destruct PIN as (_ & _ & _ & USP & _). rewrite USP. exact HA. }
    apply (ASEC_of_init V w UDRV m HMF HPF); first [exact HAT | exact SH0 | unfold AUMAX; cbn; lia].
  Qed.

  Lemma aresv_init : aresv_init_stmt.
  Proof using . ltac2:(PinC.pin_clear []).
    intros en inp w V m ms mo _ _ HM. pose proof HM as (_ & _ & _ & _ & HPF & _). apply Forall_app in HPF as [HPF _].
    apply aresv_ok_handoff. exact HPF.
  Qed.

  Lemma fuzz_oneA : fuzz_oneA_stmt AI rng_fs0.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]). exact (fuzz_oneA_of_ck C7.CkA_closed.ck_fuzz_A AI rng_fs0). Qed.

  Lemma adrv : adrv_stmt C7.PTsafeMain.A0.
  Proof using rc AI E CI_OK DRV_CI. ltac2:(PinC.pin_clear [@rc; @AI; @E; @CI_OK; @DRV_CI]).
    exact (adrv_closed AI rng_fs0 C7.PTsafeMain.A0 C7.PTsafeMain.A0_init aheap_init aresv_init (fun _ _ _ _ _ => I)
             (fun _ _ _ _ _ => I) DRV_CI (fun iv Hiv => proj1 (CI_OK iv Hiv))
             (dmalloc_of_AI AI) (dfree_of_AI AI) (dfree_null_of_AI AI) fuzz_oneA strnlen_a_proof).
  Qed.
End Closed.
End CANSEC1.
End PAMain_closed.

Module PAMain_closedI.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List.
Import LinuxProcessSemantics.EquivalenceDefinition.Equivalence.
Import LinuxProcessSemantics.LinuxProcessSem.MemImageType.
Import AsanMain.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.AImg
  AsanStatementsAndWalkKit.AMalloc_iface.
Import C7_1.ABase.
Import AsanOutputAndExit.ADriver_iface.
Import C7_2.ADriver_iface C7_2.AF_atexit C7_11.AInstance C7_13.AInstanceM C7_13.AInstanceF.
Import C7.PTsafeMain.
Import AMain_asm PAMain_closed.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Import ZArithSel.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW.ShadowTac.acc_facts Bf ::= pose
  proof C7_2.I_read.BND_ok as Bf; unfold C7_2.I_read.BND,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in Bf.
Local Ltac Lia.lia ::= gdisp ltac:(LiaTuning.lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(LiaTier0U.lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(LiaTier0U.tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Theorem adrv_closedI : adrv_stmt C7.PTsafeMain.A0.
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  exact (adrv (AI_of AHI_free) (AI_of_E AHI_free) (AI_of_CI_OK AHI_free) (AI_of_DRV_CI AHI_free)).
Qed.
End CANSEC1.
End PAMain_closedI.
