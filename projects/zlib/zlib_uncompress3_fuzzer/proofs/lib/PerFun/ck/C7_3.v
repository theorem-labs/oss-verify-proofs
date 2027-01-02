(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core_common.v (release lines
   73-98, 100-101, 105-127, 129-161, 164-165, 167-173, 175-193, 195-239, 241-252, 254-283, 285-286, 288-297, 301-334,
   337-346, 348-349, 351-365, 375-427, 429-449, 451-456, 458-466, 468-479, 540-542, 544, 546, 548-568, 570-574, 576-586,
   588-589, 591-594, 596-602, 632-635, 648-659, 661-681, 683-712, 714-721, 723-747, 749-756, 758-765, 771-772, 780-797,
   814-833, 835-860, 923-964, 966-1003, 1005-1011, 1013-1050, 1052-1085, 1087-1093, 1131-1144, 1146-1164, 1166-1183,
   1185-1202, 1204-1221, 1223-1240, 1242-1261, 1263-1277, 1279-1298, 1301-1314, 1316-1333, 1335-1361, 1363-1366,
   1368-1392, 1394-1396, 1398-1411, 1439-1449, 1451-1461, 1463-1473, 1475-1485, 1487-1497, 1499-1510, 1512-1538,
   1540-1565, 1567-1587, 1589-1614, 1616-1640, 1642-1670, 1672-1694, 1696-1715, 1717-1742, 1744-1777, 1779-1805,
   1807-1813, 1815-1827, 1829-1841, 1843-1860);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: CkATables.v (release lines 19-21, 23-27,
   32-44, 46-52, 56-60, 62-81, 83-87, 96-101, 103-117, 119-124, 134-141, 143-144, 146-147), CkAShadow.v (release lines
   20-23, 25, 31-36, 41-45, 47-49, 51-59, 62-63, 65-69, 76-77, 79-87, 89-101, 109-111, 115-122, 124-135, 137-140,
   144-154, 158-159, 162-165, 174-177, 179-189, 191-204, 206, 208-215, 217-223, 225-229, 236-240, 249-254; addresses
   written as Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/:
   AHarness_closed.v (release lines 22-23, 25-70);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: AdlA_wrap.v (release lines 20-28,
   30-37), CrcAMirror.v (release lines 139-140, 180-183, 236-243), CrcA_comb.v (release lines 18-44, 46-60, 78-79,
   81-82, 91-95, 98-101, 104-373; addresses written as Symbols names), CrcA_cop.v (release lines 151-161, with a new
   proof at 152-161: exact of the walk in zshared/P7.v), CrcA_gen.v (release lines 19-46, 48-49, 77-80, 83-84, 86-265;
   addresses written as Symbols names); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AS/:
   PrimaryShadow0.v (release lines 14-36, 39, 41-86);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: AKit2.v (release lines 17-21),
   F_adrain.v (release lines 25-37, 39-113; 1 name not in the release), F_aenqueue.v (release lines 24-25, 28-44,
   46-161, 163-174, 176-224; 1 name not in the release), F_aenqueueR.v (release lines 24-25, 28-39, 41-91, 93-109,
   111-221; 1 name not in the release; addresses written as Symbols names), F_afree_s.v (release lines 19-46; addresses
   written as Symbols names), F_aintal.v (release lines 134-144, 146-254; internal_allocator_spec proved from the walk
   of internal_allocator in zshared/P1.v, with the walk of internal_memset there for its call; the section IMemset,
   imemset_spec and imemset_post removed; addresses written as Symbols names), F_afree_iseg.v (release lines 20-37,
   39-110, 112-139), F_amalloc_iseg.v (release lines 19-32, 34-77, 79-89, 91-110, 112-144), F_aput.v (release lines
   21-31, 33-66; addresses written as Symbols names), F_aqchunk.v (release lines 28-38, 40-127; addresses written as
   Symbols names), F_aalloc2.v (release lines 17-25, 73); in the 21 modules made from release files, these sentences
   that the release texts do not have: 52 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that
   first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 19 of the 21 modules); 3 Local
   redefinitions that set lia, zify_internal_to_euclidean_division_equations and zify_pre_hook to bodies that the
   standard library gives them; 99 Local redefinitions that set the tactic hooks is_concrete_map, map_cbv_get,
   map_cbv_set, mem_after_store, mem_after_store_opt, step_core, transport_after_call, transport_chunks, zs_idioms,
   zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_
   modules of ck/C7_1.v; 36 other Local redefinitions, of acc_facts, solve_load, transport_chunks,
   zify_convert_to_euclidean_division_equations_flag, zify_pre_extra and zstep, each with the body that a release file
   gives that tactic (21 of them with names in the body written with a longer module path in front, for example BND_ok
   as C7_2.I_fwrite.BND_ok); Proof using lines on 131 lemmas, 123 of them followed by ltac2:(PinC.pin_clear [...]),
   which clears from the proof's context the section variables that its list does not name, but not one that the goal
   depends on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, names written
   with a longer module path in front (F_pop_arg.pop_arg_lo as C7_2.F_pop_arg.pop_arg_lo and F_pop_arg.pop_arg_hi as
   C7_2.F_pop_arg.pop_arg_hi); in those modules, besides the Requires of ZArithSel, 117 Require, Import and Export
   sentences that the release texts do not have (41 Import sentences of modules of the merged ck/ files (for example
   Import C7_2.Stdio_kit C7_2.Stdio_kitI); 57 release sentences with some of their names only; 4 Requires of
   lib/Symbols.v; 1 Import by full module path (Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 14
   others (for example From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.CkA Require Import
   CkATables)), in place of 45 of theirs; in the 21 modules made from release files, against the release texts, leaving
   out changes only of white space or of these kinds (Require, Import and Export sentences; numbers written as Symbols
   names; names written with a longer module path; Proof using lines; pin_clear steps; Local redefinitions of tactics;
   and Section CANSEC, Context and End CANSEC lines): 24 new or changed proofs, in the modules AdlA_wrap, CrcA_cop,
   F_adrain, F_aenqueue, F_aenqueueR, F_afree_s, F_aintal, F_aput and F_aqchunk; 12 new or changed lemma statements, in
   the modules F_adrain, F_aenqueue, F_aenqueueR, F_afree_s, F_aintal, F_aput and F_aqchunk; 6 other new or changed
   sentences, in the modules F_adrain, F_aenqueue and F_aenqueueR; besides the cited lines, the modules with cited lines
   copy word for word these lines of the same release files (each release line counted once): 157 lines of Require and
   Import sentences; 93 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 19 lines of Unset
   sentences; 22 lines of Open Scope sentences; 354 lines of Ltac definitions, Ltac redefinitions and Tactic Notations;
   and 5 lines of Notations; outside the cited lines, the modules with cited lines hold 14 release lines whose only
   change is white space (line breaks or indentation), and 2 whose only change, apart from white space, is that numbers
   are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of addr_diff (in the module AKit2) made
   Local; a name for the body it gives addr_diff; 39 Local redefinitions of tactics from Stdlib's
   Zify, PreOmega and Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v,
   Lib/ZifyLit.v and LibA/StepF.v, so its proofs run the same tactic bodies as before; 18 of them
   are in the modules made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   5 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_3.v, SHA-256
   b8db700b1bdbb4da1356111cc840fa1a9acbae84a2a6e6a571a2ce0c38a532c6; without the parts that belong to the first target's
   harness; without the facts about crc32's tables and adler32_combine; the bytes of printf's jump table are this
   target's; addresses, sizes and names are this target's; without its lists of instruction words, which have a file of
   their own; one more argument where a lemma over the image's end is used; modules that other files load for their
   statements stand in ck/C7_IfaceHeap.v now; names the joined files without a walk for the modules that stand there
   now; a lemma that used the place of a file structure in the image stands in another file, stated for every place
   outside the shadow; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; items that other files
   hold now left out; loads and names of other files brought up to date; tactics called by another name; comments
   reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C7_3.v, SHA-256
   f494eeae108fb89df5cc06f9ae660263aacee6b0bb50c1c697912bca3037069b; with the module paths, addresses and data of this
   target. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_Iface C7_2.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Strnlen_iface
  Printf_zfacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothChecksumStatementsAndImage_general C7_3_general C7_5_general C7_9_general C8_1_general C8_Iface_general
  StwPShared_generalAndF_printf_iface_general KitCore_general PrintfCoreKit_general Printf_zfacts_data
  SFModel_generalAndF_memset_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_3_facts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require RetWord.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr
  SysStepAndMonadX
  RegsEquivAnd2More MemAnd3More ITree Nodes Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.
Import Prelim StdioAnd5More.Monad.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  FmtFpAnd2More.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  Stdio_kitAndRtCells.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C7_Iface.Stdio_kit C7_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  F_stdio_writeAnd3More.
Import F_stdio_writeAnd3More.F_syscalls.
Import C7_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  MonadFAndAProto.
Import F_stdio_writeAnd3More.StdioFiles MonadFAndAProto.MonadF.
Import C7_2.MonadF C7_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C7_Iface.RtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AsanStatementsAndOutput.
Import AsanStatementsAndOutput.F_pop_arg.
Import C7_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model
  Printf_piecesAnd4More.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Printf_zfacts.
Import Printf_zfacts_data.Printf_zfacts
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.Printf_zfacts
  StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
    AsanStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Tactic Notation "callw" tactic3(tac) :=
  lazymatch goal with
  | |- evtF ?segs _ _ (MS _ _ _ _ _ ?m _) => eapply evtF_cut; [ tac | post_call segs m ]
  end.
Import PrintfCoreKit_general.PCore.
Tactic Notation "callx" tactic3(tac) := callw tac; try fix_stk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C7_2.I_fwrite.BND_ok as B; unfold C7_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Ltac ienter := C7_9_general.F_vfprintf_stdout.ienter_with (@implAM) (@implAM_from_evt).
Ltac ileave := C7_9_general.F_vfprintf_stdout.ileave_with (@implAM).
Import C7_3_general.F_printf_core_common.
Section CANSEC2.
Context {rc : runConstT}.
Lemma rw_CB_length : forall m A n (bs : list byte), rw_cells asegs m A [CB n bs] -> length bs = n.
Proof using . ltac2:(PinC.pin_clear [@A; @ra; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). intros m A n
  bs [[[H _] _] _]. exact H. Qed.
End CANSEC2.
Import C7_9_general.F_printf_core PrintfCoreKit_general.PCore_3.
Section CANSEC3.
Context {rc : runConstT}.
Section PrintfCore.
  Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
  Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.
  Local Ltac acc_enrich ::= PrintfCoreKit_general.PCore_3.acc_enrich_of_PCore_3.
  Context {St : Type}.
  Variables (Fp B BS : Z) (RB : region) (SINK : (word -> option byte) -> St -> Prop) (TOPOK : Z -> Prop)
            (OUT : list Z -> M St unit) (OUTFP : Z -> Z -> Z -> Z -> Z -> M St Z).
  Hypothesis SFR : sink_frame_stmt Fp B BS SINK.
  Hypothesis SFL : sink_flags_stmt Fp SINK.
  Hypothesis TOK : topok_stmt TOPOK.
  Hypothesis HOUT : out_stmt Fp B BS RB SINK TOPOK OUT.
  Hypothesis HSTRN : strnlen_a_stmt.
  Variables (RNG : footprint) (rstk rfmt : region).
  Variables (ra : word) (q : Z) (gp tp : word) (s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e : word)
            (F : bvmap 5 word) (fc0 : bv 32) (m0 : word -> option byte)
            (lo : Z) (canary : word) (A : Z) (fmt : list Z) (AP VA : Z) (slots : list word) (nla nlt : word).
  Hypothesis HF : Forall (fun c => 0 <= c < 256)%Z fmt.
  Hypothesis LO : (lo <= q - PC_DEPTH)%Z.
  Hypothesis GLO : (GLOBALS_TOP <= lo)%Z.
  Hypothesis QHI : (q < 2^47)%Z.
  Hypothesis TQ : TOPOK q.
  Hypothesis FRM0 : frm0 fc0.
  Hypothesis HA : (A + zlength fmt <= 835584)%Z.
  Hypothesis SEP_F : ((860240 <= Fp /\ Fp + 232 <= 887160) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((6798208 <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt 68781 9.
  Hypothesis RBI : inreg RB B BS.
  Hypothesis RG_stk : rng RNG lo (q - lo).
  Hypothesis RG_img : rng_aimg RNG.
  Hypothesis RG_ap : rng RNG AP 8.
  Hypothesis RG_va : rng RNG VA (8 * zlength slots).
  Hypothesis RG_F : rng RNG Fp 232.
  Hypothesis RG_B : rng RNG B BS.
  Hypothesis RG_fmt : rng RNG A (zlength fmt).
  Hypothesis RR_stk : rrng RNG rstk.
  Hypothesis RR_fmt : rrng RNG rfmt.
  Hypothesis RR_B : rrng RNG RB.
  Hypothesis ENV0 : ashenv m0.
  Hypothesis RC_stk : rclean m0 rstk.
  Hypothesis RC_fmt : rclean m0 rfmt.
  Hypothesis RC_B : rclean m0 RB.
  Notation sfx := (sfx fmt).
  Local Abbreviation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e
  s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Abbreviation W := (C7_3_general.F_printf_core_common.W Fp B BS q lo AP).
  Notation SPv := (Z_to_bv 64 (q + -544)).
  Lemma lo_q : (lo <= q)%Z.
  Proof using q lo LO. clear - LO. unfold PC_DEPTH in LO. lia. Qed.
  Lemma SEP_Fapp : (Fp + 232 <= KLOW \/ KHIGH <= Fp)%Z.
  Proof using Fp q lo AP VA LO SEP_F HAP KH.
    pose proof lo_q as LQ. clear - LQ SEP_F HAP KH. unfold KLOW, KHIGH in *. lia.
  Qed.
  Local Abbreviation appW_W := (C7_3_facts.F_printf_core_common.appW_W Fp B BS RB m0 RBI RC_B q lo AP lo_q
    SEP_Fapp HAP KH).
  Lemma ashsafe_W : ashsafe W.
  Proof using Fp B BS q lo AP VA LO GLO SEP_F SEP_B HAP KH. clear SFR SFL TOK HOUT HSTRN HF QHI TQ FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    clear - LO GLO SEP_F SEP_B HAP KH. unfold W, PC_DEPTH, GLOBALS_TOP in *.
    unfold ashsafe; cbn [disjoint_from]; unfold KHIGH in *. repeat split; lia.
  Qed.
  Lemma env_now : forall m, munch W m0 m -> wmono asegs m0 m -> ashenv m.
  Proof using Fp B BS q m0 lo AP VA LO GLO SEP_F SEP_B HAP KH ENV0. clear SFR SFL TOK HOUT HSTRN HF QHI TQ FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B RC_stk RC_fmt RC_B. intros m MU WM. exact (ashenv_transport _ _ _ ENV0 MU WM ashsafe_W). Qed.
  Lemma rc_now : forall r m, rclean m0 r -> munch W m0 m -> wmono asegs m0 m -> rclean m r.
  Proof using Fp B BS RB q m0 lo AP VA LO SEP_F HAP KH RBI RC_B. clear SFR SFL TOK HOUT HSTRN HF GLO QHI TQ FRM0 HA SEP_B HVA A0 VAHI BS0 RSK RFM RPF RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt. intros r m RC MU WM. exact (rclean_transport _ _ _ _ RC MU WM appW_W). Qed.
  Notation FPv := (Z_to_bv 64 Fp).
  Definition Fokd (F1 F2 : bvmap 5 word) : Prop := forall k : reg, bv_unsigned k <> 10%Z -> reg_get F2 k = reg_get F1 k.
  Local Abbreviation Fok := (C7_3_general.F_printf_core_common.Fok F).
  Definition POST : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft : bvmap 5 word) (fc' : bv 32) (apv : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               Ft (ret_pc ra) fc' None m' (seg_rom asegs)
      /\ munch W m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
      /\ frm0 fc' /\ Fok Ft
      /\ stk asegs m' lo q
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ rw_cells asegs m' AP [C8 apv]
      /\ (0 <= r <= INT_MAX)%Z.
  Local Abbreviation hi_cells := (C7_3_general.F_printf_core_common.hi_cells ra s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
  s10e s11e canary).
  Definition lo_cells (pfx s2s za pl plp l10n alo ahi : word) (j128 : list byte) : list cell :=
    [C8 pfx; C8 s2s; C8 za; C8 pl; C8 plp; C8 (Z_to_bv 64 18446744072850558157); C8 (Z_to_bv 64 18446744073709486079);
     C8 nla; C8 nlt; C8 (Z_to_bv 64 AP); C8 (Z_to_bv 64 75913); C8 l10n; C8 (Z_to_bv 64 ssp_guard); C8 (Z_to_bv 64 214748364);
     C8 alo; C8 ahi; CB 24 j128].
  Definition finv (m : word -> option byte) : Prop :=
    mem_inv asegs m /\ munch W m0 m /\ wmono asegs m0 m
    /\ rw_cells asegs m (q + -112) hi_cells
    /\ stk asegs m lo (q + -544)
    /\ bytes_at asegs m A (zb fmt)
    /\ va_area m VA slots
    /\ rw_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells asegs m ssp_guard [C8 canary].
  Lemma states0_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 0x28228 (zb STATES0).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Definition PFXSTR : list Z := [45; 43; 32; 32; 32; 48; 88; 48; 120]%Z.
  Lemma pfx_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 68781 (zb PFXSTR).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma xdigits_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 164856 (zb XDIGITS).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Definition JT1 : list Z := [28; 179; 9; 0; 156; 179; 9; 0; 188; 180; 9; 0; 156; 179; 9; 0; 28; 179; 9; 0; 28; 179; 9; 0; 28; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 128; 181; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 28; 181; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 28; 179; 9; 0; 156; 179; 9; 0; 220; 180; 9; 0; 108; 179; 9; 0; 28; 179; 9; 0; 28; 179; 9; 0; 28; 179; 9; 0; 156; 179; 9; 0; 108; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 200; 179; 9; 0; 104; 180; 9; 0; 20; 180; 9; 0; 8; 181; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 180; 179; 9; 0; 156; 179; 9; 0; 164; 180; 9; 0; 156; 179; 9; 0; 156; 179; 9; 0; 28; 181; 9; 0]%Z.
  Lemma jt1_bytes : forall m, mem_inv asegs m -> bytes_at asegs m 164064 (zb JT1).
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m MI. apply ro_bytes_at. { exact MI. } { lia. } { cbn. lia. }
    apply ro_bytes_b_sound. vm_compute. reflexivity.
  Qed.
  Lemma jt1_read_lit : forall m (t : Z) bs, mem_inv asegs m -> (65 <= t <= 120)%Z ->
    firstn 4 (skipn (Z.to_nat (4 * (t - 65))) (zb JT1)) = bs ->
    ov_read_bytes asegs m (wa (164064 + 4 * (t - 65))) 4 = Some bs.
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m t bs MI Ht <-.
    pose proof (bytes_at_ov_read asegs m 164064 (zb JT1) (Z.to_nat (4 * (t - 65))) 4 (jt1_bytes m MI)) as R.
    rewrite Z2Nat.id in R by lia. apply R.
    rewrite zb_length. cbn [length JT1]. lia.
  Qed.
  Lemma jt1_read_s : forall m t, mem_inv asegs m -> t = 115%Z -> ov_read_bytes asegs m (wa (164064 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 180; Z_to_bv 8 179; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear.
    intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_d : forall m t, mem_inv asegs m -> (t = 100 \/ t = 105)%Z -> ov_read_bytes asegs m (wa (164064 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 108; Z_to_bv 8 179; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear.
    intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma jt1_read_u : forall m t, mem_inv asegs m -> t = 117%Z -> ov_read_bytes asegs m (wa (164064 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 164; Z_to_bv 8 180; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear.
    intros m t MI ->. apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]. Qed.
  Lemma jt1_read_x : forall m t, mem_inv asegs m -> (t = 120 \/ t = 88)%Z -> ov_read_bytes asegs m (wa (164064 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 28; Z_to_bv 8 181; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]). clear.
    intros m t MI [-> | ->]; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]). Qed.
  Lemma jt1_read_fp : forall m t, mem_inv asegs m -> conv_type t = Some T_DBL -> ov_read_bytes asegs m (wa (164064 + 4 * (t - 65))) 4 = Some [Z_to_bv 8 28; Z_to_bv 8 179; Z_to_bv 8 9; Z_to_bv 8 0].
  Proof using . ltac2:(PinC.pin_clear [@ra; @A; @LO; @GLO; @fmt; @slots; @SINK; @lo; @m0; @rfmt; @q; @AP]).
    clear. intros m t MI CT. unfold conv_type, T_PTR, T_INT, T_UINT, T_DBL in CT.
    repeat match type of CT with (if ?c then _ else _) = _ => destruct c eqn:?; [try discriminate CT|] end; try discriminate CT.
    repeat match goal with E : (_ || _) = true |- _ => apply orb_true_iff in E; destruct E as [E|E] | E : (_ =? _) = true |- _ => apply Z.eqb_eq in E end;
      subst; (apply jt1_read_lit; [exact MI | lia | vm_compute; reflexivity]).
  Qed.
  Tactic Notation "jump" tactic3(tac) := eapply evtF_eq; [ | tac ]; [ mseq | .. ].
  Local Abbreviation implAM_eq_ms := (C7_3_facts.F_printf_core_common.implAM_eq_ms (St:=St) RNG).
  Tactic Notation "jumpM" tactic3(tac) :=
    (lazymatch goal with |- evtF _ _ _ _ => apply evtF_done | _ => idtac end);
    eapply implAM_eq_ms; [ | tac ]; [ mseq | .. ].
  Tactic Notation "stmt" constr(H) "as" ident(NX) := pose proof H as NX; let T := type of NX in let T' := eval red in T in change T' in NX.
  Lemma sink_store : forall m st a (bs : list byte),
    SINK m st -> (0 <= a)%Z -> (a + Z.of_nat (length bs) <= 2^64)%Z ->
    (a + Z.of_nat (length bs) <= Fp \/ Fp + 232 <= a)%Z -> (a + Z.of_nat (length bs) <= B \/ B + BS <= a)%Z ->
    SINK (write_to_mem m (wa a) bs) st.
  Proof using Fp B BS SINK SFR. clear SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    intros m st a bs HS Ha Hb D1 D2.
    apply (SFR [(a, a + Z.of_nat (length bs))]%Z m _ st HS).
    - apply munch_write; [apply munch_refl | lia | lia | cbn; lia].
    - apply wmono_write. apply wmono_refl.
    - constructor; [cbn; lia | constructor].
    - constructor; [cbn; lia | constructor].
  Qed.
  Lemma sink_call : forall Wc m m' st,
    SINK m st -> munch Wc m m' -> wmono asegs m m' ->
    Forall (fun iv => snd iv <= Fp \/ Fp + 232 <= fst iv)%Z Wc ->
    Forall (fun iv => snd iv <= B \/ B + BS <= fst iv)%Z Wc ->
    SINK m' st.
  Proof using Fp B BS SINK SFR. clear SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B. intros Wc m m' st HS MU WM D1 D2. exact (SFR Wc m m' st HS MU WM D1 D2). Qed.
  Lemma arg_ok_s_W : forall m m' w s, arg_ok Fp B BS RNG m lo q AP w (PA_s s) -> munch W m m' ->
    exists slack : list byte,
        bytes_at asegs m' (bv_unsigned w) (zb s ++ Z_to_bv 8 0 :: slack)
        /\ Forall (fun c => 0 < c < 256)%Z s
        /\ ((- (bv_unsigned w + zlength s + 1)) mod 8 <= zlength slack)%Z
        /\ (0 < bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= lo \/ q <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= B \/ B + BS <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 + zlength slack <= AP \/ AP + 8 <= bv_unsigned w)%Z
        /\ (bv_unsigned w + zlength s + 1 <= 2^47)%Z
        /\ rng RNG (bv_unsigned w) (zlength s + 1 + zlength slack)
        /\ exists r : region, rclean m r /\ inreg r (bv_unsigned w) (zlength s + 1 + zlength slack) /\ rrng RNG r.
  Proof using Fp B BS RNG q lo fmt AP slots. clear SFR SFL TOK HOUT HSTRN HF LO GLO QHI TQ FRM0 HA SEP_F SEP_B HAP HVA A0 VAHI BS0 KH RSK RFM RPF RBI RG_stk RG_img RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    intros m m' w s H MU. cbn in H.
    destruct H as (slack & BYs & Hs & PAD & NZ & D1 & D2 & D3 & D4 & D5 & RGs & RR). exists slack.
    split; [|repeat (split; [assumption|]); exact RR].
    eapply bytes_at_transport; [exact BYs | exact MU |].
    unfold W. cbn [disjoint_from]. rewrite length_app, zb_length. cbn [length]. unfold zlength in *. lia.
  Qed.
  Ltac transport_chunks segs m a bs ::= C7_3_general.F_printf_core_common.transport_chunks_of_F_printf_core_common St Fp
  B BS SINK SFR sink_store segs m a bs.
  Ltac transport_after_call segs m m' MU WM ::=
  C7_3_general.F_printf_core_common.transport_after_call_of_F_printf_core_common St Fp B BS SINK SFR sink_call segs m
  m' MU WM.
  Lemma pop_arg_callq : forall ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (a0v k ty : Z) (slot x y : word),
    a0v = (q + -544 + 112)%Z ->
    rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] ->
    va_area m VA slots -> nth_error slots (Z.to_nat k) = Some slot -> (0 <= k)%Z ->
    rw_cells asegs m (q + -544 + 112) [C8 x; C8 y] ->
    stk asegs m lo (q + -544) ->
    mem_inv asegs m ->
    (ty = T_PTR \/ ty = T_INT \/ ty = T_UINT \/ ty = T_DBL)%Z ->
    evtF asegs RNG (fun ms' => exists t0' t1' t2' a0' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' Ft' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 a0' a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft' (ret_pc ra') fc None m' (seg_rom asegs)
                 /\ munch [(q + -544 - 16, q + -544); (AP, AP + 8); (q + -544 + 112, q + -544 + 112 + 16)]%Z m m'
                 /\ wmono asegs m m' /\ mem_inv asegs m'
                 /\ stk asegs m' lo (q + -544)
                 /\ rw_cells asegs m' AP [C8 (Z_to_bv 64 (VA + 8 * (k + 1)))]
                 /\ rw_cells asegs m' (q + -544 + 112) [C8 (C7_2.F_pop_arg.pop_arg_lo ty slot); C8
                   (C7_2.F_pop_arg.pop_arg_hi ty slot y)]
                 /\ Fokd Ft Ft')
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 a0v) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xc3ce4) fc None m (seg_rom asegs)).
  Proof using RNG q gp tp lo fmt AP VA slots LO GLO QHI HAP HVA RG_stk RG_img RG_ap RG_va.
    clear SFR SFL TOK HOUT HSTRN HF TQ FRM0 HA SEP_F SEP_B A0 VAHI BS0 KH RSK RFM RPF RBI RG_F RG_B RG_fmt RR_stk RR_fmt RR_B ENV0 RC_stk RC_fmt RC_B.
    intros until y. intros -> APC VAA NTH Hk ARGC ST MI TY. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (va_area_bound _ _ _ VAA) as VB. unfold zlength in *.
    destruct (stk_split _ _ _ (q + -544 - 16) _ ST ltac:(lia)) as [ST1 ST2].
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Ea : bv_unsigned (Z_to_bv 64 (q + -544 + 112)) = (q + -544 + 112)%Z) by (apply unsigned_lit; lia).
    assert (Ep : bv_unsigned (Z_to_bv 64 AP) = AP) by (apply unsigned_lit; lia).
    assert (IL : (Z.to_nat k < length slots)%nat) by (apply nth_error_Some; rewrite NTH; discriminate).
    eapply evtF_mono.
    { eapply (pop_arg_spec RNG ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (q + -544 + 112)) (Z_to_bv 64 ty) (Z_to_bv 64 AP) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m VA slots k ty slot x y);
        rewrite ?Eq, ?Ea, ?Ep.
      all: first [exact ST2 | exact APC | exact VAA | exact NTH | exact ARGC | exact MI | exact TY | reflexivity | exact RG_img | exact RG_ap | exact RG_va | lia
                 | eapply rng_sub'; [exact RG_stk | lia] ]. }
    cbv beta. intros ms' P. unfold pop_arg_post in P. rewrite !Eq, !Ea, !Ep in P.
    destruct P as (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & Ft' & m' & -> & MU & WM & MI' & ST' & APC' & ARGC' & VAA' & HF).
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [exact MI'|].
    split.
    { eapply stk_merge; [ eapply stk_transport_disjoint; [exact ST1 | exact MU | exact WM | cbn [disjoint_from]; lia] | exact ST' | lia ]. }
    split; [exact APC'|]. split; [exact ARGC'|]. exact HF.
  Qed.
  Lemma strnlen_callq : forall ra' t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (P n : Z) (buf : list byte) (r : region),
    stk asegs m lo (q + -544) ->
    bytes_at asegs m P buf ->
    memchr_ok P 0 n buf ->
    mem_inv asegs m ->
    (P + Z.of_nat (length buf) <= lo \/ q <= P)%Z -> (0 < P < 2^64)%Z -> (0 <= n < 2^64)%Z ->
    munch W m0 m -> wmono asegs m0 m ->
    rclean m0 r -> inreg r P (strnlen_rl n buf) -> (strnlen_rl n buf <= 2^40)%Z ->
    rng RNG P (Z.of_nat (length buf)) -> rrng RNG r ->
    evtF asegs RNG (fun ms' => exists t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m',
                 ms' = MS (mkR ra' SPv gp tp t0' t1' t2' s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1' a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6')
                          Ft (ret_pc ra') fc None m' (seg_rom asegs)
                 /\ munch [(lo, q + -544)]%Z m m'
                 /\ wmono asegs m m' /\ mem_inv asegs m'
                 /\ stk asegs m' lo (q + -544)
                 /\ bytes_at asegs m' P buf)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0x4d9a0) fc None m (seg_rom asegs)).
  Proof using Fp B BS RB HSTRN RNG q gp tp m0 lo AP VA LO GLO QHI SEP_F SEP_B HAP KH RBI RG_stk RG_img ENV0 RC_B.
    clear SFR SFL TOK HOUT HF TQ FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RG_ap RG_va RG_F RG_B RG_fmt RR_stk RR_fmt RR_B RC_stk RC_fmt.
    intros until r. intros ST BUF OK MI SEP P0 Hn MU0 WM0 RC IR R40 RP RR. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (bytes_at_bound _ _ _ _ BUF) as BB.
    pose proof (env_now _ MU0 WM0) as ENV. pose proof (rc_now _ _ RC MU0 WM0) as RCm.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    pose proof (munch_refl [(lo, q + -544)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
    step.
    eapply evtF_mono.
    { eapply (HSTRN RNG r ra' SPv gp tp _ _ _ s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) _ _ _ _ _ _ s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 _ _ _ _ Ft fc m P n buf lo);
        rewrite ?Eq; unfold STRNLEN_I_DEPTH.
      all: first [reflexivity | exact BUF | exact OK | exact MI | exact ST | exact KH | exact ENV | exact RCm | exact IR | exact R40
                 | exact RG_img | exact RP | exact RR | lia | eapply rng_sub'; [exact RG_stk | lia] ]. }
    cbv beta. intros ms' PS. unfold strnlen_a_post in PS. rewrite !Eq in PS. unfold STRNLEN_I_DEPTH in PS.
    destruct PS as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MU' & WM' & MI' & ST' & BUF').
    repeat (lazymatch goal with |- ex _ => eexists end).
    split; [reflexivity|]. split; [| split; [exact WM'| split; [exact MI'| split; [exact ST'| exact BUF']]]].
    eapply munch_weaken; [| exact MU']. unfold sub_fp; cbn [outside]; intros; lia.
  Qed.
  Definition out_postq (ra' : word) (Ft : bvmap 5 word) (fc : bv 32) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (S : Z) (bs : list Z) (m : word -> option byte) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft (ret_pc ra') fc None m' (seg_rom asegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary
      /\ bytes_at asegs m' S (zb bs).
  Lemma out_callq : forall (rs : region) ra' t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (S L : Z) (bs : list Z),
    SINK m st -> bytes_at asegs m S (zb bs) -> Forall (fun c => 0 <= c < 256)%Z bs -> L = zlength bs ->
    stk asegs m lo (q + -544) -> ssp_cells m canary -> mem_inv asegs m ->
    (0 <= S)%Z -> (S < 2^64)%Z ->
    (S + zlength bs <= lo \/ q + -544 <= S)%Z -> (S + zlength bs <= Fp \/ Fp + 232 <= S)%Z -> (S + zlength bs <= B \/ B + BS <= S)%Z ->
    (zlength bs < 2^31)%Z ->
    (S + zlength bs <= 2^47)%Z ->
    munch W m0 m -> wmono asegs m0 m -> rclean m0 rs -> inreg rs S (zlength bs) -> rng RNG S (zlength bs) -> rrng RNG rs ->
    implAM RNG (OUT bs) st (out_postq ra' Ft fc s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 S bs m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 L) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xc2998) fc None m (seg_rom asegs)).
  Proof using Fp B BS RB SINK TOPOK OUT TOK HOUT RNG q gp tp m0 lo canary fmt AP VA slots LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B.
    clear SFR SFL HSTRN HF FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RG_ap RG_va RG_fmt RR_stk RR_fmt RC_stk RC_fmt.
    intros until bs. intros HS SRC RNGb -> ST SSP MI HS0 HS1 D1 D2 D3 LB S47 MU0 WM0 RCS IRS RS RRS. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (bytes_at_bound _ _ _ _ SRC) as SB. rewrite zb_length in SB. unfold zlength in *.
    pose proof (env_now _ MU0 WM0) as ENV. pose proof (rc_now _ _ RCS MU0 WM0) as RCSm. pose proof (rc_now _ _ RC_B MU0 WM0) as RCBm.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    assert (Es : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
    pose proof HOUT as HO. unfold out_stmt in HO.
    specialize (HO RNG rs ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 S) (Z_to_bv 64 (Z.of_nat (length bs))) FPv a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m st bs lo canary).
    rewrite !Eq, !Es in HO.
    eapply implAM_mono.
    { apply HO; try assumption; try reflexivity; unfold OUT_DEPTH, zlength; try lia.
      - eapply TOK; [|exact TQ]. lia.
      - eapply rng_sub'; [exact RG_stk | lia]. }
    cbv beta. intros [] st' ms' P. unfold out_post, SR in P. rewrite !Eq in P. exact P.
  Qed.
  Definition fp_postq (ra' : word) (Ft : bvmap 5 word) (s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (m : word -> option byte) : Z -> St -> machine_state -> Prop :=
    fun r st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (Ft' : bvmap 5 word) (fc' : bv 32) (m' : word -> option byte),
      ms' = MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               Ft' (ret_pc ra') fc' None m' (seg_rom asegs)
      /\ munch [(lo, q + -544); (Fp, Fp + 232); (B, B + BS)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ frm0 fc' /\ Fokd Ft Ft'
      /\ stk asegs m' lo (q + -544)
      /\ SINK m' st'
      /\ ssp_cells m' canary.
  Lemma fp_callq : forall ra' t0 t1 t2 s0 s1 (a1 a2 a7 : word) s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (Ft : bvmap 5 word) fc (m : word -> option byte) (st : St) (y w p fl t : Z),
    fpcall_stmt Fp B BS RB SINK TOPOK OUTFP (y, w, p, fl, t) ->
    SINK m st -> y = (bv_unsigned a1 + 2^64 * bv_unsigned a2)%Z -> bv_unsigned a7 <> 5%Z ->
    (-2^31 <= w <= 1)%Z -> (-2^31 <= p < 2^20)%Z -> (0 <= fl < 2^32)%Z -> (0 <= t < 256)%Z -> Z.lor t 32 <> 97%Z ->
    stk asegs m lo (q + -544) -> ssp_cells m canary -> mem_inv asegs m -> frm0 fc ->
    munch W m0 m -> wmono asegs m0 m ->
    implAM RNG (OUTFP y w p fl t) st (fp_postq ra' Ft s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 m)
      (MS (mkR ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          Ft (Z_to_bv 64 0xc3eec) fc None m (seg_rom asegs)).
  Proof using Fp B BS RB SINK TOPOK OUTFP TOK RNG q gp tp m0 lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B.
    clear SFR SFL HOUT HSTRN HF FRM0 HA HVA A0 VAHI BS0 RSK RFM RPF RG_ap RG_va RG_fmt RR_stk RR_fmt RC_stk RC_fmt.
    intros until t. intros FPC HS Hy H7 Hw Hp Hfl Ht Hta ST SSP MI FRM MU0 WM0. unfold PC_DEPTH, GLOBALS_TOP in *.
    pose proof (env_now _ MU0 WM0) as ENV. pose proof (rc_now _ _ RC_B MU0 WM0) as RCBm.
    assert (Eq : bv_unsigned SPv = (q + -544)%Z) by (apply unsigned_lit; lia).
    cbn [fpcall_stmt] in FPC.
    specialize (FPC RNG ra' SPv gp tp t0 t1 t2 s0 s1 FPv a1 a2 (Z_to_bv 64 w) (Z_to_bv 64 p) (Z_to_bv 64 fl) (Z_to_bv 64 t) a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 Ft fc m st lo canary).
    rewrite !Eq in FPC.
    eapply implAM_mono.
    { apply FPC; try assumption; try reflexivity; unfold FMT_FP_DEPTH; try lia.
      - eapply TOK; [|exact TQ]. lia.
      - eapply rng_sub'; [exact RG_stk | lia]. }
    cbv beta. intros r st' ms' P. unfold fpcall_post, SR in P. rewrite !Eq in P. exact P.
  Qed.
  Ltac out_call_with r :=
    ileave; eapply implAM_bind;
    [ eapply (out_callq r);
      [ match goal with H : SINK _ _ |- _ => exact H end
      | | |
      | match goal with H : stk _ _ _ _ |- _ => exact H end
      | unfold ssp_cells, got_ssp, ssp_guard; split;
        [ match goal with H : rw_cells _ _ 855648 _ |- _ => exact H end
        | match goal with H : rw_cells _ _ 6798200 _ |- _ => exact H end ]
      | match goal with H : mem_inv _ _ |- _ => exact H end
      | | | | | |
      | match goal with H : munch _ m0 _ |- _ => exact H end
      | match goal with H : wmono _ m0 _ |- _ => exact H end
      | first [ assumption | idtac ]
      | first [ inreg_side | idtac ]
      | first [ rng_side | idtac ]
      | first [ assumption | idtac ] ]
    | cbv beta ].
  Tactic Notation "out_call" constr(r) := out_call_with r.
  Tactic Notation "out_call" := out_call_with rfmt.
  Definition S_EXIT : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evtF asegs RNG (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3c90) fc None m (seg_rom asegs)).
  Definition S_SCAN : Prop :=
    forall (x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (i n cnt' : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      finv m ->
      (0 <= i)%Z -> (0 <= n)%Z -> (i + n < zlength fmt)%Z ->
      (forall j, 0 <= j < n -> znth fmt (i + j) <> 0 /\ znth fmt (i + j) <> 37)%Z ->
      (znth fmt (i + n) = 0 \/ (znth fmt (i + n) = 37 /\ i + n + 1 < zlength fmt /\ znth fmt (i + n + 1) <> 37))%Z ->
      (0 < n \/ znth fmt i = 37)%Z ->
      (0 <= cnt' <= INT_MAX)%Z -> (n <= INT_MAX - cnt')%Z ->
      (forall a1 a2 : word,
         evtF asegs RNG Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (A + i + n)) a1 a2 x13 x14 x15 x16 x17
                    (Z_to_bv 64 (2147483647 - cnt')) (Z_to_bv 64 cnt') x20 (Z_to_bv 64 (A + i + n)) (Z_to_bv 64 n) (Z_to_bv 64 (A + i)) x24 x25 (Z_to_bv 64 n) x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc2fdc) fc None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (znth fmt i)) x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt') x20 x21 x22 (Z_to_bv 64 (A + i)) x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc2f80) fc None m (seg_rom asegs)).
  Definition S_FLAGS : Prop :=
    forall (x1 x6 x7 x10 x11 x12 x15 x18 x19 x20 x21 x22 x23 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (p k fl b : Z) (w3 : word) (FL : Z) (s1 : list Z),
      let _ := ctx_all in
      finv m -> (0 <= p)%Z -> (1 <= k)%Z -> (p + k <= zlength fmt)%Z ->
      bv_unsigned w3 = b -> (0 <= fl < 131072)%Z -> (0 <= b < 131072)%Z ->
      parse_flags (sfx (p + k)) (Z.lor fl b) = (FL, s1) -> s1 <> [] ->
      (forall (k' c' : Z) (a3 a4 a5 : word),
         (p + k <= k' < zlength fmt)%Z -> s1 = sfx k' -> c' = znth fmt k' -> flag_bit c' = None -> (0 <= FL < 131072)%Z ->
         evtF asegs RNG Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 c') (Z_to_bv 64 (A + k')) a3 a4 a5 (Z_to_bv 64 1) (Z_to_bv 64 32)
                    x18 x19 x20 x21 x22 x23 (Z_to_bv 64 FL) x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc3094) fc None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 75913) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 w3 (Z_to_bv 64 (A + p + k)) x15 (Z_to_bv 64 1) (Z_to_bv 64 32)
                 x18 x19 x20 x21 x22 x23 (Z_to_bv 64 fl) x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3070) fc None m (seg_rom asegs)).
  Definition S_WLOOP : Prop :=
    forall (x1 x5 x6 x7 x10 x12 x14 x15 x16 x17 x18 x19 x20 x21 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (pos < k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evtF asegs RNG Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc31c4) fc None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) x12 (Z_to_bv 64 (A + pos)) x14 x15 x16 x17
                 x18 x19 x20 x21 (Z_to_bv 64 acc) x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3128) fc None m (seg_rom asegs)).
  Definition S_WIDTH : Prop :=
    forall (x1 x5 x6 x7 x10 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k1 w : Z) (s2 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k1 < zlength fmt)%Z ->
      getint (sfx k1) 0 = Some (w, s2) -> s2 <> [] ->
      (forall (k2 : Z) (t0 t1 a1 a3 a4 a5 a6 a7 : word),
         (k1 <= k2 < zlength fmt)%Z -> s2 = sfx k2 -> is_digit (znth fmt k2) = false -> (0 <= w <= INT_MAX)%Z ->
         evtF asegs RNG Q
           (MS (mkR x1 SPv gp tp t0 t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k2)) a3 a4 a5 a6 a7
                    x18 x19 x20 x21 (Z_to_bv 64 w) x23 x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc31c4) fc None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt k1)) (Z_to_bv 64 (A + k1)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc30dc) fc None m (seg_rom asegs)).
  Definition S_PLOOP : Prop :=
    forall (x1 x6 x7 x10 x13 x14 x15 x18 x19 x20 x21 x22 x23 x24 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (pos acc p : Z) (s3 : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= pos < zlength fmt)%Z -> (0 <= acc)%Z ->
      is_digit (znth fmt pos) = true -> getint (sfx pos) acc = Some (p, s3) -> s3 <> [] ->
      (forall (k3 : Z) (a1 a3 a4 : word),
         (pos < k3 < zlength fmt)%Z -> s3 = sfx k3 -> is_digit (znth fmt k3) = false -> (0 <= p <= INT_MAX)%Z ->
         evtF asegs RNG Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc32fc) fc None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 1) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 (Z_to_bv 64 (znth fmt pos + -48)) (Z_to_bv 64 (A + pos)) x13 x14 x15 (Z_to_bv 64 10) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 acc) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3288) fc None m (seg_rom asegs)).
  Definition S_PREC : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k2 k3 p : Z) (xp : bool) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= k2 < zlength fmt)%Z ->
      ( (znth fmt k2 <> 46 /\ p = -1 /\ xp = false /\ k3 = k2)
        \/ (znth fmt k2 = 46 /\ xp = true /\ k2 + 1 < zlength fmt /\ znth fmt (k2 + 1) <> 42
            /\ getint (sfx (k2 + 1)) 0 = Some (p, sfx k3) /\ k2 + 1 <= k3 < zlength fmt) )%Z ->
      (forall (a1 a3 a4 : word),
         (-1 <= p <= INT_MAX)%Z ->
         evtF asegs RNG Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 a1 (Z_to_bv 64 (A + k3)) a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 x21 x22 x23 x24 (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc32fc) fc None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 (Z_to_bv 64 (A + k2)) x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc31c4) fc None m (seg_rom asegs)).
  Definition S_STATE : Prop :=
    forall (x1 x5 x6 x7 x11 x13 x14 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (k3 ty : Z),
      let _ := ctx_all in
      finv m -> (0 <= k3 < zlength fmt)%Z -> conv_type (znth fmt k3) = Some ty ->
      (forall (a2 a3 : word),
         evtF asegs RNG Q
           (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) (Z_to_bv 64 ty) a2 a3 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k3 + 1)) x22 x23 x24 x25 x26 (Z_to_bv 64 0) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc337c) fc None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) (Z_to_bv 64 (-1)) x11 (Z_to_bv 64 (A + k3)) x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc32fc) fc None m (seg_rom asegs)).
  Definition S_DIR : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (Q : machine_state -> Prop)
           (i : Z) (d : dir) (rest : list Z) (pfx s2s za pl plp alo ahi : word) (j128 : list byte),
      let _ := ctx_all in
      finv m -> rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      (0 <= i)%Z -> (i + 1 <= zlength fmt)%Z ->
      parse_dir (sfx (i + 1)) = Some (d, rest) ->
      (forall (k4 : Z) (a2 a3 a4 t1 : word),
         (i + 1 < k4 <= zlength fmt)%Z -> rest = sfx k4 -> znth fmt (k4 - 1) = d_t d ->
         (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
         evtF asegs RNG Q
           (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) t1 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                    (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) a2 a3 a4 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                    x18 x19 x20 (Z_to_bv 64 (A + k4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc337c) fc None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 x19 x20 (Z_to_bv 64 (A + i)) x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3000) fc None m (seg_rom asegs)).
  Definition S_END : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte) (apv : word),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 apv] ->
      frm0 fc -> Fok Ft -> (0 <= r <= INT_MAX)%Z ->
      evtF asegs RNG (POST r st)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) FPv x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3b38) fc None m (seg_rom asegs)).
  Definition S_HEAD (fuel : nat) : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i cnt l k : Z) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i)%Z -> (0 <= cnt)%Z -> (0 <= l)%Z -> (cnt + l <= INT_MAX)%Z ->
      implAM RNG (printf_loop OUT OUTFP fuel (sfx i) args (cnt + l)) st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 cnt) FPv (Z_to_bv 64 (A + i)) x22 x23 x24 x25 (Z_to_bv 64 l) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc2f64) fc None m (seg_rom asegs)).
  Definition S_CONV : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x12 x13 x14 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (d : dir) (a : parg) (args : list parg)
           (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) (a :: args) ->
      match a with PA_g dd =>
        fpcall_stmt Fp B BS RB SINK TOPOK OUTFP
          (f128_of_d dd, d_w d, d_p d, (if Z.land (d_fl d) LEFT_ADJ =? 0 then d_fl d else Z.land (d_fl d) (Z.lnot ZERO_PAD))%Z, d_t d)
      | _ => True end ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (1 <= i4 <= zlength fmt)%Z -> znth fmt (i4 - 1) = d_t d -> conv_type (d_t d) = Some (d_ty d) ->
      (0 <= d_fl d < 131072)%Z -> (0 <= d_w d <= INT_MAX)%Z -> (-1 <= d_p d <= INT_MAX)%Z ->
      ((d_xp d = false /\ d_p d = -1) \/ (d_xp d = true /\ 0 <= d_p d <= INT_MAX))%Z ->
      (0 <= c <= INT_MAX)%Z ->
      implAM RNG (cnt' <- conv OUT OUTFP c d a ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z (d_xp d))) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 (-1)) (Z_to_bv 64 (d_ty d)) x12 x13 x14 (Z_to_bv 64 (-58)) (Z_to_bv 64 58) (Z_to_bv 64 8)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 (d_w d)) x23 (Z_to_bv 64 (d_fl d)) (Z_to_bv 64 (d_p d)) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc337c) fc None m (seg_rom asegs)).
  Definition body_loc (BA n : Z) : Prop :=
    ((q + -392 <= BA /\ BA + n <= q + -368)
     \/ ((BA + n <= lo \/ q <= BA) /\ (BA + n <= Fp \/ Fp + 232 <= BA) /\ (BA + n <= B \/ B + BS <= BA)
         /\ BA + n <= 2^47))%Z.
  Definition S_TAIL : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at asegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> body_loc BA (zlength body) -> (BA + zlength body < 2^64)%Z -> (zlength body <= INT_MAX)%Z ->
      (exists rb, rclean m0 rb /\ inreg rb BA (zlength body) /\ rrng RNG rb) -> rng RNG BA (zlength body) ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 835584)%Z -> (zlength prefix <= 2)%Z -> (68781 <= PFXA)%Z -> (PFXA + zlength prefix <= 68790)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      implAM RNG (cnt' <- conv_tail OUT c fl w p prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 (Z_to_bv 64 (BA + zlength body)) x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3800) fc None m (seg_rom asegs)).
  Definition tregs (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s2 s8 s9 t3 t4 t5 t6 : word) (i4 c w BA wq pq : Z) : bvmap 5 word :=
    mkR xra SPv gp tp t0 t1 t2 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 a4 a5 a6 a7
        s2 (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) s8 s9 (Z_to_bv 64 wq) (Z_to_bv 64 pq) t3 t4 t5 t6.
  Ltac mseq ::= C7_9_general.F_printf_core_2.mseq_of_F_printf_core_2 tregs.
  Definition tinv (m : word -> option byte) (st : St) (k i4 : Z) (args : list parg) (fuel : nat)
      (PFXA fl n pl pq BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte) : Prop :=
    finv m
    /\ rw_cells asegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) (Z_to_bv 64 (Z.land fl 73728)) (Z_to_bv 64 n) (Z_to_bv 64 pl) (Z_to_bv 64 (pl + pq)) (Z_to_bv 64 0) alo ahi j128)
    /\ rw_cells asegs m (q + -392) [CB 24 digs]
    /\ rw_cells asegs m (q + -368) [CB 256 pad]
    /\ SINK m st /\ rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] /\ (0 <= k)%Z
    /\ args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args
    /\ Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args)
    /\ bytes_at asegs m BA (zb body) /\ Forall (fun c => 0 <= c < 256)%Z body /\ body_loc BA n /\ (BA + n < 2^64)%Z /\ n = zlength body
    /\ (exists rb, rclean m0 rb /\ inreg rb BA n /\ rrng RNG rb) /\ rng RNG BA n
    /\ (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) /\ Forall (fun c => 0 <= c < 256)%Z prefix
    /\ (0 <= PFXA)%Z /\ (PFXA + pl <= 835584)%Z /\ pl = zlength prefix /\ (pl <= 2)%Z /\ (68781 <= PFXA)%Z /\ (PFXA + pl <= 68790)%Z
    /\ (0 <= i4 <= zlength fmt)%Z /\ (0 <= fl < 131072)%Z /\ (0 <= n <= INT_MAX)%Z /\ (n <= pq)%Z /\ (pl + pq <= INT_MAX)%Z.
  Definition S_T6 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xc3a1c) fc None m (seg_rom asegs)).
  Definition S_T5 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 s9 t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xc3a00) fc None m (seg_rom asegs)).
  Definition S_T4 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xc397c) fc None m (seg_rom asegs)).
  Definition S_T3 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xc38f4) fc None m (seg_rom asegs)).
  Definition S_T2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      implAM RNG (OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 (Z.land fl 73728)) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xc38d8) fc None m (seg_rom asegs)).
  Definition S_T1 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 t3 t4 t5 t6 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (k i4 c w wq pq : Z) (args : list parg)
           (PFXA fl n pl BA : Z) (prefix body : list Z) (alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      tinv m st k i4 args fuel PFXA fl n pl pq BA prefix body alo ahi j128 digs pad ->
      frm0 fc -> Fok Ft -> (0 <= c)%Z -> (0 <= w <= wq)%Z -> wq = Z.max w (pl + pq) -> (c + wq <= INT_MAX)%Z ->
      Z.land fl 73728 = 0%Z ->
      implAM RNG (mpad OUT 32 wq (pl + pq) fl ;;; OUT prefix ;;; mpad OUT 48 wq (pl + pq) (Z.lxor fl ZERO_PAD) ;;; mpad OUT 48 pq n 0 ;;; OUT body ;;; mpad OUT 32 wq (pl + pq) (Z.lxor fl LEFT_ADJ) ;;; printf_loop OUT OUTFP fuel (sfx i4) args (c + wq)) st POST
        (MS (tregs xra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 (Z_to_bv 64 0) s8 (Z_to_bv 64 pq) t3 t4 t5 t6 i4 c w BA wq pq)
            Ft (Z_to_bv 64 0xc3858) fc None m (seg_rom asegs)).
  Definition S_INTC2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at asegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 835584)%Z -> (zlength prefix <= 2)%Z -> (68781 <= PFXA)%Z -> (PFXA + zlength prefix <= 68790)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (-1 <= p <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      (0 <= argi < 2^64)%Z ->
      implAM RNG (cnt' <- (if ((argi =? 0) && (p =? 0))%Z then conv_tail OUT c fl w p prefix []
                            else conv_tail OUT c fl w (Z.max p (zlength body + (if (argi =? 0)%Z then 1 else 0))) prefix body) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc37c8) fc None m (seg_rom asegs)).
  Definition S_INTC : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (argi : Z) (prefix body : list Z) (BA PFXA : Z)
           (s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells (Z_to_bv 64 PFXA) s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 argi) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      bytes_at asegs m BA (zb body) -> Forall (fun c => 0 <= c < 256)%Z body -> (BA + zlength body = q + -368)%Z -> (zlength body <= 24)%Z ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 835584)%Z -> (zlength prefix <= 2)%Z -> (68781 <= PFXA)%Z -> (PFXA + zlength prefix <= 68790)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= argi < 2^64)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp argi prefix body ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 BA) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc37b0) fc None m (seg_rom asegs)).
  Definition dloop_post (x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : bv 32) (x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (xq : Z) (W : list Z) (m' : word -> option byte),
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 xq) (Z_to_bv 64 (q + -392 + (j - zlength W))) a2 a3
                    (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength W))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc3798) fc None m' (seg_rom asegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength W)) ds ++ zb W ++ skipn (Z.to_nat j) ds)]
      /\ (1 <= xq <= 9)%Z /\ dec_digits x = (48 + xq)%Z :: W /\ (zlength W + 1 <= j)%Z.
  Definition S_DLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x11 x12 x13 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv asegs m -> rw_cells asegs m (q + -392) [CB 24 ds] ->
      (10 <= x < 2^64)%Z -> (zlength (dec_digits x) <= j <= 24)%Z -> x11 = Z_to_bv 64 (q + -392 + j) ->
      evtF asegs RNG (dloop_post x1 x5 x6 x7 x8 x9 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) x11 x12 x13
                 (Z_to_bv 64 10) (Z_to_bv 64 18446744072850558157) (Z_to_bv 64 99) x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3760) fc None m (seg_rom asegs)).
  Definition S_FMTU2 : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x14 x15 x16 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x d jj : Z) (W prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 pre pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 (pre ++ zb W)] -> zlength pre = jj -> (1 <= jj)%Z ->
      ((d = 0 /\ W = [] /\ dec_digits x = []) \/ (1 <= d <= 9 /\ dec_digits x = (48 + d) :: W))%Z ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 835584)%Z -> (zlength prefix <= 2)%Z -> (68781 <= PFXA)%Z -> (PFXA + zlength prefix <= 68790)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 d) x11 x12 x13 x14 x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) (Z_to_bv 64 (q + -392 + jj)) (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3798) fc None m (seg_rom asegs)).
  Definition S_FMTU : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x11 x12 x13 x15 x16 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (x : Z) (prefix : list Z) (PFXA : Z)
           (pfx s2s za plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za (Z_to_bv 64 (zlength prefix)) plp (Z_to_bv 64 0) (Z_to_bv 64 x) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (forall m', mem_inv asegs m' -> bytes_at asegs m' PFXA (zb prefix)) -> Forall (fun c => 0 <= c < 256)%Z prefix ->
      (0 <= PFXA)%Z -> (PFXA + zlength prefix <= 835584)%Z -> (zlength prefix <= 2)%Z -> (68781 <= PFXA)%Z -> (PFXA + zlength prefix <= 68790)%Z ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= x < 2^64)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp x prefix (dec_digits x) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 (Z_to_bv 64 x) x11 x12 x13 (Z_to_bv 64 10) x15 x16 (Z_to_bv 64 PFXA)
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3750) fc None m (seg_rom asegs)).
  Definition S_CV_D : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (i : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (i mod 2^64)) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (-2^31 <= i < 2^31)%Z ->
      implAM RNG (cnt' <- (let '(argi, prefix) :=
                               (if INTMAX_MAX <? i mod 2^64 then ((- (i mod 2^64)) mod 2^64, [45])
                                else if negb (Z.land fl MARK_POS =? 0) then (i mod 2^64, [43])
                                else if negb (Z.land fl PAD_POS =? 0) then (i mod 2^64, [32])
                                else (i mod 2^64, []))%Z in
                            conv_int OUT c fl w p xp argi prefix (dec_digits argi)) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc344c) fc None m (seg_rom asegs)).
  Definition S_CV_U : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^32)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp u [] (dec_digits u) ;; printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3584) fc None m (seg_rom asegs)).
  Definition xloop_post (x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 : word)
      (Ft : bvmap 5 word) (fc : bv 32) (l x j : Z) (ds : list byte) (m : word -> option byte) : machine_state -> Prop :=
    fun ms' => exists (a2 a3 : word) (m' : word -> option byte),
      let H := hex_digits l x in
      ms' = MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 0) (Z_to_bv 64 l) a2 a3 x14 x15 x16 x17
                    x18 x19 x20 x21 x22 (Z_to_bv 64 (q + -392 + (j - zlength H))) x24 x25 x26 x27 x28 x29 x30 x31)
               Ft (Z_to_bv 64 0xc363c) fc None m' (seg_rom asegs)
      /\ munch [(q + -392, q + -368)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ rw_cells asegs m' (q + -392) [CB 24 (firstn (Z.to_nat (j - zlength H)) ds ++ zb H ++ skipn (Z.to_nat j) ds)]
      /\ (zlength H <= j)%Z.
  Definition S_XLOOP : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (l x j : Z) (ds : list byte),
      let _ := ctx_all in
      mem_inv asegs m -> rw_cells asegs m (q + -392) [CB 24 ds] ->
      (0 < x < 2^64)%Z -> (l = 0 \/ l = 32)%Z -> (zlength (hex_digits l x) <= j <= 24)%Z -> x23 = Z_to_bv 64 (q + -392 + j) ->
      evtF asegs RNG (xloop_post x1 x5 x6 x7 x8 x9 x14 x15 x16 x17 x18 x19 x20 x21 x22 x24 x25 x26 x27 x28 x29 x30 x31 Ft fc l x j ds m)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 (Z_to_bv 64 x) (Z_to_bv 64 l) x12 x13 x14 x15 x16 x17
                 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3614) fc None m (seg_rom asegs)).
  Definition S_CV_X : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (u t : Z)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 u) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= u < 2^32)%Z -> (t = 120 \/ t = 88)%Z ->
      implAM RNG (cnt' <- conv_int OUT c fl w p xp u
                              (if negb (u =? 0) && negb (Z.land fl ALT_FORM =? 0) then (if t =? 120 then [48; 120] else [48; 88]) else [])%Z
                              (hex_digits (Z.land t 32) u) ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc35fc) fc None m (seg_rom asegs)).
  Definition S_CV_S : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x23 x27 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p fl10 : Z) (xp : bool) (P : Z) (s : list Z) (slack : list byte)
           (pfx s2s za pl plp ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 P) ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      bytes_at asegs m P (zb s ++ Z_to_bv 8 0 :: slack) -> Forall (fun c => 0 < c < 256)%Z s ->
      ((- (P + zlength s + 1)) mod 8 <= zlength slack)%Z -> (0 < P)%Z ->
      (P + zlength s + 1 + zlength slack <= lo \/ q <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= Fp \/ Fp + 232 <= P)%Z ->
      (P + zlength s + 1 + zlength slack <= B \/ B + BS <= P)%Z ->
      (P + zlength s + 1 <= 2^47)%Z ->
      rng RNG P (zlength s + 1 + zlength slack) ->
      (exists r, rclean m0 r /\ inreg r P (zlength s + 1 + zlength slack) /\ rrng RNG r) ->
      (fl10 = Z.land fl (Z.lnot 65536))%Z ->
      implAM RNG (cnt' <- (if (p <? 0) && (INT_MAX <=? zlength s) then munr
                            else conv_tail OUT c (Z.land fl (Z.lnot ZERO_PAD)) w (if p <? 0 then zlength s else Z.min (zlength s) p) []
                                           (firstn (Z.to_nat (if p <? 0 then zlength s else Z.min (zlength s) p)) s))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 x16 x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) (Z_to_bv 64 fl10) x27 x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc3494) fc None m (seg_rom asegs)).
  Definition S_CV_FP : Prop :=
    forall fuel, S_HEAD fuel ->
    forall (x1 x6 x7 x10 x11 x12 x13 x14 x15 x17 x23 x26 x28 x29 x30 x31 : word)
           (Ft : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (st : St) (i4 k c : Z) (args : list parg)
           (fl w p : Z) (xp : bool) (y t : Z)
           (pfx s2s za pl plp : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) (Z_to_bv 64 (lo64 y)) (Z_to_bv 64 (hi64 y)) j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      SINK m st -> rw_cells asegs m AP [C8 (Z_to_bv 64 (VA + 8 * k))] -> (0 <= k)%Z ->
      args_ok Fp B BS RNG m0 lo q AP (skipn (Z.to_nat k) slots) args ->
      fpcall_stmt Fp B BS RB SINK TOPOK OUTFP (y, w, p, fl, t) ->
      Forall (fpcall_stmt Fp B BS RB SINK TOPOK OUTFP) (fp_calls fuel (sfx i4) args) ->
      frm0 fc -> Fok Ft ->
      (0 <= i4 <= zlength fmt)%Z -> (0 <= fl < 131072)%Z -> (0 <= w <= INT_MAX)%Z -> (0 <= c <= INT_MAX)%Z ->
      ((xp = false /\ p = -1) \/ (xp = true /\ 0 <= p <= INT_MAX))%Z ->
      (0 <= y < 2^128)%Z -> conv_type t = Some T_DBL ->
      implAM RNG (cnt' <- (if xp && (p <? 0) then munr
                            else if (1 <? w) || (2^20 <=? p) then munr
                            else r <- OUTFP y w p fl t ;; if (r <? 0) || (INT_MAX - c <? r) then munr else mret (c + r))%Z ;;
                   printf_loop OUT OUTFP fuel (sfx i4) args cnt') st POST
        (MS (mkR x1 SPv gp tp (Z_to_bv 64 (Z.b2z xp)) x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647)
                 x10 x11 x12 x13 x14 x15 (Z_to_bv 64 t) x17
                 (Z_to_bv 64 (2147483647 - c)) (Z_to_bv 64 c) FPv (Z_to_bv 64 (A + i4)) (Z_to_bv 64 w) x23 (Z_to_bv 64 fl) (Z_to_bv 64 p) x26 (Z_to_bv 64 0) x28 x29 x30 x31)
            Ft (Z_to_bv 64 0xc33fc) fc None m (seg_rom asegs)).
  Definition POST1 : Z -> machine_state -> Prop :=
    fun r ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : word -> option byte),
      ms' = MS (mkR ra (Z_to_bv 64 q) gp tp t0 t1 t2 s0e s1e (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e t3 t4 t5 t6)
               F (ret_pc ra) fc0 None m' (seg_rom asegs)
      /\ munch [(lo, q)] m0 m' /\ wmono asegs m0 m' /\ mem_inv asegs m'
      /\ stk asegs m' lo q
      /\ ssp_cells m' canary.
  Definition S_EXIT1 : Prop :=
    forall (x1 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (r : Z)
           (pfx s2s za pl plp l10n alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp l10n alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      (0 <= r < 2^64)%Z ->
      evtF asegs RNG (POST1 r)
        (MS (mkR x1 SPv gp tp x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 (Z_to_bv 64 r) x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0xc3c90) fc0 None m (seg_rom asegs)).
  Definition S_P1 : Prop :=
    forall (x1 x5 x6 x7 x10 x11 x12 x13 x14 x15 x16 x17 x18 x22 x23 x24 x25 x27 x28 x29 x30 x31 : word)
           (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte),
      let _ := ctx_all in
      finv m -> munch [(lo, q)] m0 m ->
      rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
      rw_cells asegs m (q + -392) [CB 24 digs] ->
      rw_cells asegs m (q + -368) [CB 256 pad] ->
      pass1_ok fmt = true ->
      evtF asegs RNG (POST1 0)
        (MS (mkR x1 SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) x10 x11 x12 x13 x14 x15 x16 x17
                 x18 (Z_to_bv 64 0) (Z_to_bv 64 0) (Z_to_bv 64 A) x22 x23 x24 x25 (Z_to_bv 64 0) x27 x28 x29 x30 x31)
            F (Z_to_bv 64 0xc2f64) fc0 None m (seg_rom asegs)).
  Definition S_PRO : Prop :=
    forall (x5 x6 x7 x15 x16 x17 x28 x29 x30 x31 : word) (f : Z) (Q : machine_state -> Prop),
      let _ := ctx_all in
      stk asegs m0 lo q -> mem_inv asegs m0 -> bytes_at asegs m0 A (zb fmt) -> va_area m0 VA slots -> ssp_cells m0 canary ->
      (0 <= f < 2^64)%Z ->
      (forall (m : word -> option byte) (pfx s2s za pl plp alo ahi : word) (j128 digs pad : list byte) (a0 a1 a2 a3 : word),
         finv m -> munch [(q + -544, q)]%Z m0 m ->
         rw_cells asegs m (q + -544) (lo_cells pfx s2s za pl plp (Z_to_bv 64 0) alo ahi j128) ->
         rw_cells asegs m (q + -392) [CB 24 digs] ->
         rw_cells asegs m (q + -368) [CB 256 pad] ->
         evtF asegs RNG Q
           (MS (mkR ra SPv gp tp x5 x6 x7 (Z_to_bv 64 37) (Z_to_bv 64 2147483647) a0 a1 a2 a3 nlt x15 x16 x17
                    s2e (Z_to_bv 64 0) (Z_to_bv 64 f) (Z_to_bv 64 A) s6e s7e s8e s9e (Z_to_bv 64 0) s11e x28 x29 x30 x31)
               F (Z_to_bv 64 0xc2f64) fc0 None m (seg_rom asegs))) ->
      evtF asegs RNG Q
        (MS (mkR ra (Z_to_bv 64 q) gp tp x5 x6 x7 s0e s1e (Z_to_bv 64 f) (Z_to_bv 64 A) (Z_to_bv 64 AP) nla nlt x15 x16 x17
                 s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e x28 x29 x30 x31)
            F (Z_to_bv 64 0xc2eb4) fc0 None m0 (seg_rom asegs)).
End PrintfCore.
End CANSEC3.
End F_printf_core_common.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkTables.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.CkA Require
  AsanChecksumImageAndStatements.
Module CkAShadow.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow.
Import StepFAndExecF.ExecF Shadow.
Import AsanChecksumImageAndStatements.CkAImg AsanChecksumImageAndStatements.CkATables.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import BothChecksumStatementsAndImage_general.CkBShadow AsanChecksumImageAndStatements.CkAShadow.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::=
  C7_Iface.Defaults_Step.is_concrete_map_default R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::=
  C7_Iface.Defaults_Step.map_cbv_get_default.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::=
  C7_Iface.Defaults_Step.map_cbv_set_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::=
  C7_Iface.Defaults_Step.mem_after_store_default.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::=
  C7_Iface.Defaults_Step.mem_after_store_opt_default.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::=
  MachineStepsAndNumberGoals.Step.solve_load_base.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv
  m ro ::= C7_Iface.Defaults_Step.step_core_default segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= C8_Iface_general.Defaults_Step.transport_chunks_default segs m a bs.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.ZifyLit.zify_pre_extra
  ::= idtac.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::=
  MachineStepsAndNumberGoals.Step.step;
  MachineStepsAndNumberGoals.ZBridge.zsimp.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Notation rt_got m :=
  (rw_cells asegs m Symbols.Asan.Sec.s_got_p50 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer21common_flags_dont_useE);
    C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64
    Symbols.Asan.s___asan_shadow_memory_dynamic_address);
                             C8 (Z_to_bv 64 Symbols.Asan.s__ZN6__asan10kMidMemBegE); C8 (Z_to_bv 64
                               Symbols.Asan.s__ZN6__asan10kMidMemEndE); C8 (Z_to_bv 64
                               Symbols.Asan.s__ZN6__asan11kHighMemEndE)]).
Notation rt_shbase m := (rw_cells asegs m Symbols.Asan.s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64
  0x7fff8000)]).
Notation rng_aimg_sh RNG := (rng RNG 0x7fffa000 0xcdc00).
Lemma shrng_acc : forall RNG lo hi a,
  shrng RNG lo hi -> lo <= a < hi -> 0 <= lo ->
  acc_in RNG (Z_to_bv 64 (Z.shiftr a 3 + 2147450880), 1%nat).
Proof.
  intros RNG lo hi a H Ha L0. specialize (H ltac:(lia)).
  apply (rng_acc_litZ RNG (shad lo) (shad (hi - 1) + 1 - shad lo) _ 1%nat 1 H eq_refl ltac:(lia)).
  rewrite !shad_div. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. unfold ASHOFF.
  Z.div_mod_to_equations. lia.
Qed.
Fixpoint wabove (W : list ivl) (L : Z) : Prop :=
  match W with [] => True | (lo, _) :: W' => L <= lo /\ wabove W' L end.
Lemma wabove_disjoint : forall W L a n, wabove W L -> a + n <= L -> disjoint_from W a n.
Proof.
  induction W as [|[lo hi] W IH]; intros L a n HW Ha; cbn in *; [exact I|].
  destruct HW as [H1 H2]. split; [lia| eapply IH; eauto].
Qed.
Lemma shad_lt_floor : forall a L, a < L -> KHIGH <= L -> shad a + 1 <= L.
Proof. intros a L Ha HL. rewrite shad_div. unfold ASHOFF, KHIGH in *. Z.div_mod_to_equations. lia. Qed.
Lemma unpoisoned_mu : forall W L m m1 lo hi,
  unpoisoned m lo hi -> munch W m m1 -> wabove W L -> hi <= L -> KHIGH <= L -> unpoisoned m1 lo hi.
Proof.
  intros W L m m1 lo hi U MU HW Hhi HL.
  destruct (Z.lt_ge_cases lo hi) as [Hlt|Hge].
  - eapply unpoisoned_munch; [exact U| exact MU|]. eapply wabove_disjoint; [exact HW|].
    pose proof (shad_lt_floor (hi - 1) L ltac:(lia) HL). lia.
  - destruct U as (A & B & _). split; [lia|]. split; [lia|]. intros G H0; lia.
Qed.
Lemma unpoisoned_check_mu : forall W L m m1 lo hi a N,
  unpoisoned m lo hi -> munch W m m1 -> wabove W L -> hi <= L -> KHIGH <= L ->
  lo <= a -> a + N <= hi -> 1 <= N -> a mod 8 + N <= 8 ->
  exists b, ov_read_bytes asegs m1 (Z_to_bv 64 (Z.shiftr a 3 + 2147450880)) 1 = Some [b]
            /\ (sval b = 0 \/ (0 < sval b <= 7 /\ a mod 8 + N - 1 < sval b)) /\ -128 <= sval b <= 127.
Proof.
  intros W L m m1 lo hi a N U MU HW Hhi HL H1 H2 H3 H4.
  pose proof (unpoisoned_mu W L m m1 lo hi U MU HW Hhi HL) as U1.
  destruct (unpoisoned_check_rd asegs m1 lo hi a N U1 H1 H2 H3 H4) as (b & RD & CK).
  exists b. split; [|split; [exact CK| apply sval_range]].
  unfold shad, ASHOFF in RD. unfold wa in RD.
  replace (Z.shiftr a 3 + 2147450880) with (2147450880 + Z.shiftr a 3) by lia. exact RD.
Qed.
Definition bz (bs : list Z) (i : Z) : Z := nth (Z.to_nat i) bs 0.
Lemma ck_buf_read : forall m A bs (i : Z) a,
  bytes_at asegs m A (zb bs) -> 0 <= i < Z.of_nat (length bs) -> a = wa (A + i) ->
  ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 (bz bs i)].
Proof.
  intros m A bs i a HB Hi ->. unfold bz.
  apply (u8ro_read asegs m A (zb bs) i); [exact HB| | lia | reflexivity].
  unfold zb. rewrite nth_error_map. rewrite (nth_error_nth' bs 0) by lia. reflexivity.
Qed.
Lemma bz_range : forall bs i, Forall (fun b => 0 <= b < 256) bs -> 0 <= bz bs i < 256.
Proof.
  intros bs i F. unfold bz.
  destruct (Nat.lt_ge_cases (Z.to_nat i) (length bs)) as [L|L].
  - apply (proj1 (Forall_forall _ _) F). apply nth_In. exact L.
  - rewrite nth_overflow by exact L. lia.
Qed.
Lemma bz_val : forall bs i, Forall (fun b => 0 <= b < 256) bs -> bv_unsigned (Z_to_bv 8 (bz bs i)) = bz bs i.
Proof.
  intros bs i F. pose proof (bz_range bs i F) as R.
  rewrite Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. apply Z.mod_small. cbn. lia.
Qed.
Import C7_3_general.CkAShadow.
Lemma bz_skipn : forall bs i, 0 <= i < Z.of_nat (length bs) ->
  skipn (Z.to_nat i) bs = bz bs i :: skipn (Z.to_nat (i + 1)) bs.
Proof.
  intros bs i Hi. unfold bz. replace (Z.to_nat (i + 1)) with (S (Z.to_nat i)) by lia.
  apply skipn_nth_S. lia.
Qed.
End CkAShadow.

Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require CkModel.
Module AdlA_wrap.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Cells Arr.
Import Cells RegsEquivAnd2More.Image Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.cks Require Import CkTables.
Import AsanChecksumImageAndStatements.CkAImg AsanChecksumImageAndStatements.CkAIface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More.
Import OffsetPairAnd3More.CodeAt.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MizPSharedAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_Asan.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
(** From the walk of zshared/MizPSharedAnd2More.v (module P7), with adler32's code in the ASan build (a jump to
    adler32_z) checked by computation *)
Section Wrap.
Hypothesis ADLZ : adler32_z_stmtA.
Hypothesis ADLZ0 : adler32_z_null_stmtA.
Lemma adler32_proofA : adler32_stmtA.
Proof using ADLZ.
  assert (C : code_ok asegs Symbols.Asan.s_adler32 (P3CodeAnd17More.P7Code.zext_jump_items Symbols.Asan.s_adler32_z))
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (MizPSharedAnd2More.P7.adler32_w asegs Rec_Asan.rec CK_ADLER32Z_STACK C ADLZ).
Qed.
Lemma adler32_null_proofA : adler32_null_stmtA.
Proof using ADLZ0.
  assert (C : code_ok asegs Symbols.Asan.s_adler32 (P3CodeAnd17More.P7Code.zext_jump_items Symbols.Asan.s_adler32_z))
    by (apply code_okb_sound; vm_compute; reflexivity).
  exact (MizPSharedAnd2More.P7.adler32_null_w asegs Rec_Asan.rec CK_ADLER32Z_STACK C ADLZ0).
Qed.
End Wrap.
End AdlA_wrap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C78.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AS Require AsanMainEntry
  MainFactsAsan
  MainEntry.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Module AKit2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Export AsanW.KitCore.AKit2.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import C7_3_general.AKit2.
Ltac sym_store_bytes :=
  try (lazymatch goal with
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (le1 (Z_to_bv 64 ?z))) _) => rewrite (le1_sym z)
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 1 ?z)) _) => change (Z_to_le_bytes 1 z) with (le1 (Z_to_bv 64 z)); rewrite (le1_sym z)
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 2 ?z)) _) => change (Z_to_le_bytes 2 z) with (le2 (Z_to_bv 64 z))
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 4 ?z)) _) => change (Z_to_le_bytes 4 z) with (le4 (Z_to_bv 64 z))
       | |- evtF _ _ _ (MS _ _ _ _ _ (write_to_mem _ _ (Z_to_le_bytes 8 ?z)) _) => change (Z_to_le_bytes 8 z) with (le8 (Z_to_bv 64 z))
       end).
Ltac sstep := step; sym_store_bytes; mem_after_store_opt.
Ltac snapshot W MUx WMx :=
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m _) =>
    pose proof (munch_refl W m) as MUx; pose proof (wmono_refl asegs m) as WMx end.
Ltac xport := C7_3_general.AKit2.xport_with asegs.
Ltac carry := C7_3_general.AKit2.carry_with asegs.
Local Ltac addr_diff E A ::= addr_diff_of_c7_3 E A.
End AKit2.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::= C7_3_general.AKit2.addr_diff_of_c7_3 E A.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SharedRuntimeWalks.
Module F_adrain.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase C7_Iface.AQConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2 C7_1.AKitQ.
Import STRW_memsetAndRunDraw.RunDraw.

Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Lemma
  _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__code_A
  : OffsetPairAnd3More.CodeAt.code_ok asegs 0x3ee60
  (P3CodeAnd17More.SharedRuntimeWalksCode._ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__items
  0x3f004 0x71d68 0x12768 0x18ace 0x77cf4).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition drain_post (gfull : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t nb fst lst qb gnb gfst glst gqb lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (t + 80, t + 112); (0xd5688, 0xd5688 + 4); (0xd5690, 0xd5690 + 32); (glst, glst + 8)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (t + 80) [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells asegs m' 0xd5688 [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ rw_cells asegs m' 0xd5690 [C8 (Z_to_bv 64 (gnb + nb)); C8 (Z_to_bv 64 (if gfull then gfst else fst)); C8 (Z_to_bv 64 lst);
                                   C8 (Z_to_bv 64 (gqb + qb))]
    /\ (if gfull then rw_cells asegs m' glst [C8 (Z_to_bv 64 fst)] else True).
Lemma drain_norecycle_spec : forall (gfull : bool) (t glst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst lst qb gnb gfst gqb gnx lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 AQUAR_Q -> a1 = Z_to_bv 64 (t + 80) ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  rw_cells asegs m AQ_MUTEX [C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  rw_cells asegs m AQ_GCACHE [C8 (Z_to_bv 64 gnb); C8 (Z_to_bv 64 gfst); C8 (Z_to_bv 64 glst); C8 (Z_to_bv 64 gqb)] ->
  0 <= gnb < 2^62 -> 0 <= gqb -> gqb + qb <= Q_MAX -> 0 <= gfst < 2^64 -> 0 <= glst < 2^64 ->
  rw_cells asegs m AQ_MAX [C8 (Z_to_bv 64 Q_MAX)] ->
  (if gfull then 0 < gnb /\ rw_cells asegs m glst [C8 (Z_to_bv 64 gnx)] /\ AIMG_HI <= glst /\ glst + Q_BATCH_BYTES <= ATOP
                 /\ (t + 4096 <= glst \/ glst + Q_BATCH_BYTES <= t)
   else gnb = 0) ->
  iclr t 4096 -> t + 4096 <= ATOP ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> (if gfull then rng RNG glst Q_BATCH_BYTES else True) ->
  evtF asegs RNG (drain_post gfull ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb gnb gfst glst gqb lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3ee60) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.DrainPShared.drain_norecycle_spec _ asegs 0x3ee60 0x3f004 0x71d68 0x12768 0x18ace
    0x77cf4 0xd55f0 (proj1
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__code_A)
    (proj2
    _ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2__code_A))
    as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_adrain.

Module F_aenqueue.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase C7_Iface.AQConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2 C7_1.AKitQ.
Import STRW_memsetAndRunDraw.RunDraw.

Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation acache24 t := (t + 2128) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs 0x41708
  (P3CodeAnd17More.SharedRuntimeWalksCode._ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items
  0xd5338 0xd5318 0x4203c 0xd01d0 0xd01d8 0x1a689 0x21174 0x77cf4 0x632a4 0x13222 0x79d50).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition enq_new_post (full : bool) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t nb fst lst qb hm n nx bsz cnt24 b lo : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (t + 80, t + 112); (acache24 t, acache24 t + 4); (acache_stats t, acache_stats t + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64 b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells asegs m' (acache24 t) [C4 (Z_to_bv 64 (cnt24 - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells asegs m' (acache_stats t) [C8 stj'])
    /\ rw_cells asegs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr asegs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells asegs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells asegs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True).
Lemma enqueue_new_spec : forall (full : bool) (t lst b : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt24 spacebeg lo : Z) (maxc csz stj idxw : word) (chunks : list word),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells asegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells asegs m 0xd5338 [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells asegs m (acache24 t) [C4 (Z_to_bv 64 cnt24); C4 maxc; C8 csz] ->
  u32arr asegs m (acache24 t + 16) chunks -> length chunks = 16%nat ->
  0 < cnt24 <= 16 -> nth_error chunks (Z.to_nat (cnt24 - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells asegs m (acache_stats t) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells asegs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b + Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES -> (if full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF asegs RNG (enq_new_post full ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb hm n nx bsz cnt24 b lo maxc csz m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x41708) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.EnqPShared.enqueue_new_spec _ asegs 0x41708 0xd5338 0x4203c 0xd01d0 0xd01d8 0x1a689
    0x21174 0x77cf4 0x632a4 0x13222 0x79d50 (proj1
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A) (proj2
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A)) as LT.
  link_fill LT.
Qed.
Definition enq_append_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (C nb fst lst qb hm n nx bsz cnt lo : Z) (hs : list word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (C + 24, C + 32); (lst + 8, lst + 24); (lst + 24 + 8 * cnt, lst + 24 + 8 * cnt + 8)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 (qb + n))]
    /\ rw_cells asegs m' lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 (bsz + n)); C8 (Z_to_bv 64 (cnt + 1))]
    /\ u64arr asegs m' (lst + 24) (hs ++ [Z_to_bv 64 hm])
    /\ (exists bs, rw_cells asegs m' (lst + 24 + 8 * (cnt + 1)) [CB (Z.to_nat (8192 - 24 - 8 * (cnt + 1))) bs]).
Lemma enqueue_append_spec : forall (C lst cnt : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (hs : list word),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 C -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells asegs m C [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 < nb < 2^63 -> 0 <= qb -> qb + n < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 ->
  rw_cells asegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 cnt)] ->
  0 <= cnt < Q_BATCH -> 0 <= bsz -> bsz + n < 2^63 -> 0 <= nx < 2^64 ->
  u64arr asegs m (lst + 24) hs -> length hs = Z.to_nat cnt ->
  (exists bs, rw_cells asegs m (lst + 24 + 8 * cnt) [CB (Z.to_nat (Q_BATCH_BYTES - 24 - 8 * cnt)) bs]) ->
  iclr C 32 -> C + 32 <= ATOP -> AIMG_HI <= lst -> lst + Q_BATCH_BYTES <= ATOP ->
  (C + 32 <= lst \/ lst + Q_BATCH_BYTES <= C) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG C 32 -> rng RNG lst Q_BATCH_BYTES ->
  evtF asegs RNG (enq_append_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc C nb fst lst qb hm n nx bsz cnt lo hs m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x41708) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.EnqPShared.enqueue_append_spec _ asegs 0x41708 0xd5338 0x4203c 0xd01d0 0xd01d8 0x1a689
    0x21174 0x77cf4 0x632a4 0x13222 0x79d50 (proj1
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A) (proj2
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_aenqueue.
Module F_aenqueueR.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase C7_Iface.AQConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2 C7_1.AKitQ.
Import STRW_memsetAndRunDraw.RunDraw.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation acache24 t := (t + 2128) (only parsing).
Notation acache_stats t := (t + 2784) (only parsing).
Section CANSEC1.
Context {rc : runConstT}.
Lemma _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A :
  OffsetPairAnd3More.CodeAt.code_ok asegs
    Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
  (P3CodeAnd17More.SharedRuntimeWalksCode._ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_items
  Symbols.Asan.s__ZN6__asanL8instanceE_p20 Symbols.Asan.s__ZN6__asanL8instanceE
    Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
    Symbols.Asan.Sec.s_got_pa0 Symbols.Asan.Sec.s_got_pa8 Symbols.Asan.Sec.s_rodata_pa3a9
    Symbols.Asan.Sec.s_rodata_p10e94 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    Symbols.Asan.s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE 0x13222
    Symbols.Asan.s__ZN11__sanitizer5AbortEv).
Proof using . ltac2:(PinC.pin_clear []). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound.
  vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Section CANSEC1.
Context {rc : runConstT}.
Definition enq_to_refill_post (ra sp gp tp s0 s1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t hm n lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 m' (j0 : list byte),
    ms' = MS (mkR (Z_to_bv 64
      Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p154) (Z_to_bv 64
      (bv_unsigned sp + -64)) gp tp t0 t1 t2
                  (Z_to_bv 64 (acache24 t)) (Z_to_bv 64 (t + 208))
                  (Z_to_bv 64 (t + 208)) (Z_to_bv 64 (acache24 t)) (Z_to_bv 64 Symbols.Asan.s__ZN6__asanL8instanceE)
                    (Z_to_bv 64 K_BATCH_CLASS) a4 a5 a6 a7
                  (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) a2 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
               Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m)
               fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + -64)
    /\ rw_cells asegs m' (bv_unsigned sp + -64) [CB 8 j0; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma enqueue_to_refill_spec : forall (full : bool) (t lst : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz lo : Z) (maxc csz : word),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 (t + 80) -> a1 = Z_to_bv 64 (t + 208) -> a3 = Z_to_bv 64 hm -> a4 = Z_to_bv 64 n ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells asegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP /\ rng RNG lst Q_BATCH_BYTES
   else nb = 0) ->
  rw_cells asegs m (acache24 t) [C4 (Z_to_bv 64 0); C4 maxc; C8 csz] ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 ->
  (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) ->
  rng RNG lo (bv_unsigned sp - lo) -> rng RNG t 4096 ->
  evtF asegs RNG (enq_to_refill_post ra sp gp tp s0 s1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm) fc
          None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.EnqPShared.enqueue_to_refill_spec _ asegs
    Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
    Symbols.Asan.s__ZN6__asanL8instanceE_p20
    Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
      Symbols.Asan.Sec.s_got_pa0 Symbols.Asan.Sec.s_got_pa8 Symbols.Asan.Sec.s_rodata_pa3a9
      Symbols.Asan.Sec.s_rodata_p10e94 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
      Symbols.Asan.s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE 0x13222
      Symbols.Asan.s__ZN11__sanitizer5AbortEv (proj1
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A) (proj2
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A)) as LT.
  link_fill LT.
Qed.
Definition enq_from_refill_post (full : bool) (vra sp gp tp v0 v1 v2 v3 v4 v5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t nb fst lst qb hm n nx bsz cnt b lo : Z) (maxc csz : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR vra (Z_to_bv 64 (bv_unsigned sp + 64)) gp tp t0 t1 t2 v0 v1 a0 a1 a2 a3 a4 a5 a6 a7 v2 v3 v4 v5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc vra) fc None m' (seg_rom asegs)
    /\ munch [(t + 80, t + 112); (acache24 t, acache24 t + 4); (acache_stats t, acache_stats t + 8);
              (lst, lst + 8); (b, b + 8192)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + 64)
    /\ rw_cells asegs m' (t + 80) [C8 (Z_to_bv 64 (nb + 1)); C8 (Z_to_bv 64 (if full then fst else b)); C8 (Z_to_bv 64 b);
                                 C8 (Z_to_bv 64 (qb + (n + 8192)))]
    /\ rw_cells asegs m' (acache24 t) [C4 (Z_to_bv 64 (cnt - 1)); C4 maxc; C8 csz]
    /\ (exists stj' : word, rw_cells asegs m' (acache_stats t) [C8 stj'])
    /\ rw_cells asegs m' b [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (n + 8192)); C8 (Z_to_bv 64 1)]
    /\ u64arr asegs m' (b + 24) [Z_to_bv 64 hm]
    /\ (exists bs, rw_cells asegs m' (b + 24 + 8 * 1) [CB (Z.to_nat (8192 - 24 - 8 * 1)) bs])
    /\ (if full then rw_cells asegs m' lst [C8 (Z_to_bv 64 b); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 1021)] else True).
Lemma enqueue_from_refill_spec : forall (full : bool) (t lst b : Z) RNG
    (ra0 sp gp tp t0 t1 t2 vra v0 v1 v2 v3 v4 v5 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : amem) (nb fst qb hm n nx bsz cnt spacebeg lo : Z) (maxc csz stj idxw : word) (chunks : list word) (j0 : list byte),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp -> bv_unsigned sp + 64 < 2^64 ->
  mem_inv asegs m ->
  rw_cells asegs m (bv_unsigned sp) [CB 8 j0; C8 v5; C8 v4; C8 v3; C8 v2; C8 v1; C8 v0; C8 vra] ->
  rw_cells asegs m (t + 80) [C8 (Z_to_bv 64 nb); C8 (Z_to_bv 64 fst); C8 (Z_to_bv 64 lst); C8 (Z_to_bv 64 qb)] ->
  0 <= nb < 2^62 -> 0 <= qb -> qb + n + Q_BATCH_BYTES < 2^63 -> 0 <= n -> 0 <= hm < 2^64 -> 0 <= fst < 2^64 -> 0 <= lst < 2^64 ->
  (if full then 0 < nb /\ rw_cells asegs m lst [C8 (Z_to_bv 64 nx); C8 (Z_to_bv 64 bsz); C8 (Z_to_bv 64 Q_BATCH)]
             /\ 0 <= nx < 2^64 /\ 0 <= bsz < 2^64 /\ AIMG_HI <= lst /\ lst + Q_BATCH_BYTES <= ATOP
   else nb = 0) ->
  rw_cells asegs m Symbols.Asan.s__ZN6__asanL8instanceE_p20 [C8 (Z_to_bv 64 spacebeg)] ->
  rw_cells asegs m (acache24 t) [C4 (Z_to_bv 64 cnt); C4 maxc; C8 csz] ->
  u32arr asegs m (acache24 t + 16) chunks -> length chunks = 16%nat ->
  0 < cnt <= 16 -> nth_error chunks (Z.to_nat (cnt - 1)) = Some idxw -> bv_unsigned idxw < 2^32 ->
  rw_cells asegs m (acache_stats t) [C8 stj] ->
  b = spacebeg + K_BATCH_CLASS * 2^32 + 16 * bv_unsigned idxw ->
  (exists bs, rw_cells asegs m b [CB (Z.to_nat Q_BATCH_BYTES) bs]) ->
  iclr t 4096 -> t + 4096 <= ATOP -> t mod 4096 = 0 -> 0 < spacebeg -> AIMG_HI <= b -> b + Q_BATCH_BYTES <= ATOP ->
  (t + 4096 <= b \/ b + Q_BATCH_BYTES <= t) -> (t + 4096 <= lst \/ lst + Q_BATCH_BYTES <= t \/ lst = 0) -> (b + Q_BATCH_BYTES <= lst \/ lst + Q_BATCH_BYTES <= b) ->
  rng_aimg RNG -> rng RNG (bv_unsigned sp) 64 -> rng RNG t 4096 -> rng RNG b Q_BATCH_BYTES -> (if full then rng RNG lst Q_BATCH_BYTES else True) ->
  evtF asegs RNG (enq_from_refill_post full vra sp gp tp v0 v1 v2 v3 v4 v5 s6 s7 s8 s9 s10 s11 F fc t nb fst lst qb hm n nx bsz cnt b lo maxc csz m)
    (MS (mkR ra0 sp gp tp t0 t1 t2 (Z_to_bv 64 (acache24 t)) (Z_to_bv 64 (t + 208))
             (Z_to_bv 64 1) a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 hm) (Z_to_bv 64 (t + 80)) s4 (Z_to_bv 64 n) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_p154) fc None m
          (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  pose proof (@SharedRuntimeWalks.EnqPShared.enqueue_from_refill_spec _ asegs
    Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm
    Symbols.Asan.s__ZN6__asanL8instanceE_p20
      Symbols.Asan.s__ZN11__sanitizer30SizeClassAllocator64LocalCacheINS_20SizeClassAllocator64IN6__asan4AP64INS_21LocalAddressSpaceViewEEEEEE6RefillEPNS7_8PerClassEPS6_m
      Symbols.Asan.Sec.s_got_pa0 Symbols.Asan.Sec.s_got_pa8 Symbols.Asan.Sec.s_rodata_pa3a9
      Symbols.Asan.Sec.s_rodata_p10e94 Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
      Symbols.Asan.s__ZN6__asan17ReportOutOfMemoryEmPN11__sanitizer18BufferedStackTraceE 0x13222
      Symbols.Asan.s__ZN11__sanitizer5AbortEv (proj1
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A) (proj2
    _ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm_code_A)) as LT.
  link_fill LT.
Qed.
End CANSEC1.
End F_aenqueueR.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P3.
Module F_afree_s.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase C7_Iface.AQConst.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(* The code of RunFreeHooks and of the two hook stubs that it calls in this build, checked by computation. *)
Local Lemma rfh_code : OffsetPairAnd3More.CodeAt.code_ok asegs Symbols.Asan.s__ZN11__sanitizer12RunFreeHooksEPv
  (P3CodeAnd17More.P3Code._ZN11__sanitizer12RunFreeHooksEPv_items Symbols.Asan.s___sanitizer_ignore_free_hook
  Symbols.Asan.s___sanitizer_free_hook Symbols.Asan.s__ZN11__sanitizerL7MFHooksE).
Proof using . apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Local Lemma ign_code : OffsetPairAnd3More.CodeAt.code_ok asegs Symbols.Asan.s___sanitizer_ignore_free_hook
  P3CodeAnd17More.P3Code.__sanitizer_ignore_free_hook_items.
Proof using . apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Local Lemma fh_code : OffsetPairAnd3More.CodeAt.code_ok asegs Symbols.Asan.s___sanitizer_free_hook RetWord.ret_code.
Proof using . apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Section CANSEC1.
Context {rc : runConstT}.
Lemma run_free_hooks_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 32 ->
  mem_inv asegs m ->
  rw_cells asegs m AFHOOK [C8 (Z_to_bv 64 0)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (fun ms' => exists m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) (Z_to_bv 64 0) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp))
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer12RunFreeHooksEPv) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  exact (@P3.run_free_hooks_w _ asegs 0x10000 0x67e000 Symbols.Asan.s__ZN11__sanitizer12RunFreeHooksEPv
    Symbols.Asan.s___sanitizer_ignore_free_hook Symbols.Asan.s___sanitizer_free_hook
    Symbols.Asan.s__ZN11__sanitizerL7MFHooksE (proj1 rfh_code) (proj2 rfh_code) (proj1 ign_code) (proj2 ign_code)
    (proj1 fh_code) (proj2 fh_code) ltac:(apply P3.zrg_leb; reflexivity) P3.box_img rc).
Qed.
End CANSEC1.
End F_afree_s.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_Asan.
Module F_aintal.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase C8_Iface_general.AQConst C7_Iface.AQConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StrwF.
Import StepFAndExecF.StepF StrwF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2 C7_1.AKitQ.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AsanS.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition ia_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a7 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE)
      a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE,
      Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x81030);
      (Symbols.Asan.s__ZN11__sanitizerL30internal_allocator_initializedE,
      Symbols.Asan.s__ZN11__sanitizerL30internal_allocator_initializedE + 4)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' Symbols.Asan.s__ZN11__sanitizerL30internal_allocator_initializedE [C1 (Z_to_bv 8 1);
      C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ stk asegs m' Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE
      (Symbols.Asan.s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x81030)
    /\ (forall j, 0 <= j < 32768 -> bytes_at asegs m' (0xd9b88 + 8 * j) (le8 (Z_to_bv 64 0))).
(** The build's facts for the walk of internal_allocator: the image's extent and the code of
    internal_allocator and internal_memset at the build's addresses. *)
Lemma lk_ia_img : (AsanS.img_hi asegs - AsanS.img_lo asegs =? 0x66e000)%Z = true.
Proof using . ltac2:(PinC.pin_clear []). vm_compute. reflexivity. Qed.
Lemma lk_ia_code : OffsetPairAnd3More.CodeAt.code_ok asegs (AsanS.s__ZN11__sanitizer18internal_allocatorEv Rec_Asan.rec)
  (P9CodeAnd13More.P1Code._ZN11__sanitizer18internal_allocatorEv_items
     (AsanS.s__ZN11__sanitizerL30internal_allocator_initializedE Rec_Asan.rec)
     (AsanS.s__ZN11__sanitizerL26internal_alloc_placeholderE Rec_Asan.rec)
     (AsanS.s___sanitizer_internal_memset Rec_Asan.rec)
     (AsanS.g__ZN11__sanitizer14PageSizeCachedE Rec_Asan.rec)
     (AsanS.s__ZN11__sanitizer11GetPageSizeEv Rec_Asan.rec)
     (AsanS.s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv Rec_Asan.rec)).
Proof using . ltac2:(PinC.pin_clear []). apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma lk_ms_code : OffsetPairAnd3More.CodeAt.code_ok asegs (AsanS.s___sanitizer_internal_memset Rec_Asan.rec)
  P9CodeAnd13More.P1Code.imemset_items.
Proof using . ltac2:(PinC.pin_clear []). apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma internal_allocator_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (ia : bool) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 ->
  mem_inv asegs m ->
  rw_cells asegs m AIA_FLAG [C1 (Z_to_bv 8 (if ia then 1 else 0)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  stk asegs m AIA_BASE (AIA_BASE + AIA_SIZE) ->
  (ia = true -> forall j, 0 <= j < AIA_MAP1_LEN / 8 -> bytes_at asegs m (AIA_MAP1 + 8 * j) (le8 (Z_to_bv 64 0))) ->
  rw_cells asegs m Symbols.Asan.Sec.s_got_p40 [C8 (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE)]
    -> rw_cells asegs m Symbols.Asan.s__ZN11__sanitizer14PageSizeCachedE [C8 (Z_to_bv 64 4096)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ia_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a7 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.Asan.s__ZN11__sanitizer18internal_allocatorEv) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc; @sp; @m]).
  pose proof (P1.IAlloc.internal_allocator_c_w asegs Rec_Asan.rec lk_ia_code lk_ia_img
    ltac:(vm_compute; reflexivity) (P1.Irt.imemset_aintal_c_w asegs Rec_Asan.rec lk_ms_code)) as H.
  unfold P1.IAlloc.IAC.internal_allocator_c in H. rewrite (proj1 (Z.eqb_eq _ _) lk_ia_img) in H. exact H.
Qed.
End CANSEC1.
End F_aintal.
Module F_afree_iseg.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase C8_Iface_general.AQConst C7_Iface.AQConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import StepFAndExecF.StepF.
Import C8_1_general.AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2 C7_1.AKitQ C7_3.F_aintal.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition ficptA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (p lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) m' (junk1 junk2 : list byte),
    ms' = MS (mkR (Z_to_bv 64 0x5ea3c) (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp t0 t1 t2
                  sp (Z_to_bv 64 p)
                  (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x5ea28) sp (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 30) a6 a7
                  (Z_to_bv 64 0x5ea28) (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81))
                  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x5ea80) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2176, bv_unsigned sp); (0xd9b80, 0xd9b80 + 0x81030); (0x168408, 0x168408 + 4)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + -2128)
    /\ rw_cells asegs m' (bv_unsigned sp + -2128) [C8 (Z_to_bv 64 (bv_unsigned sp + -2112)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
    /\ rw_cells asegs m' (bv_unsigned sp + -2112) [CB 2040 junk1]
    /\ rw_cells asegs m' (bv_unsigned sp + -72) [C8 sp; CB 8 junk2; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ rw_cells asegs m' 0x168408 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)]
    /\ stk asegs m' 0xd9b80 (0xd9b80 + 0x81030)
    /\ (forall j, 0 <= j < 32768 -> bytes_at asegs m' (0xd9b88 + 8 * j) (le8 (Z_to_bv 64 0))).
Lemma ficptA_spec : forall (p : Z) (ia : bool) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 2176 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 p -> 0 <= p < 2^47 ->
  rw_cells asegs m 0xd967c [C4 (Z_to_bv 64 30)] ->
  rw_cells asegs m 0xd0180 [C8 (Z_to_bv 64 0x16a4a8); C8 (Z_to_bv 64 0xd6178); C8 (Z_to_bv 64 0xd8978);
                             C8 (Z_to_bv 64 0xd9668); C8 (Z_to_bv 64 0xd9670); C8 (Z_to_bv 64 0xd9660)] ->
  rw_cells asegs m 0x16a4ca [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m 0xd0170 [C8 (Z_to_bv 64 0x168420)] -> rw_cells asegs m 0x168420 [C8 (Z_to_bv 64 4096)] ->
  rw_cells asegs m AIA_FLAG [C1 (Z_to_bv 8 (if ia then 1 else 0)); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0)] ->
  stk asegs m AIA_BASE (AIA_BASE + AIA_SIZE) ->
  (ia = true -> forall j, 0 <= j < 32768 -> bytes_at asegs m (AIA_MAP1 + 8 * j) (le8 (Z_to_bv 64 0))) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (ficptA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc p lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until lo. intros ST CEIL LO MI -> PR MCS GOT CF34 PG1 PG2 FL IA Z2 RIMG RSTK.
  unfold AFREE_SYM, AFREE_PC, AIA_BASE, AIA_SIZE, AIA_FLAG, AIA_MAP1, AIA_MAP1_LEN in *.
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 2176, bv_unsigned sp); (0xd9b80, 0xd9b80 + 0x81030); (0x168408, 0x168408 + 4)]%Z m) as MU.
  pose proof (wmono_refl asegs m) as WM.
  pose proof (munch_refl [(bv_unsigned sp - 2176, bv_unsigned sp)]%Z m) as MU0.
  step.
  carve_frame 2128%nat ST.
  cb_split3 FR 16%nat 2040%nat 72%nat. rw_split FR 1%nat FRa FR'. rw_split FR' 1%nat FRt FRs.
  do 8 step.
  zstep. zstep. step. step.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
    assert (Z2' : ia = true -> forall j, 0 <= j < 32768 -> bytes_at asegs mm (891784 + 8 * j) (le8 (Z_to_bv 64 0)))
      by (intros Hia j Hj; eapply bytes_at_agree; [exact (Z2 Hia j Hj)|];
          intros i Hi; apply MU0; cbn [outside]; rewrite length_le8 in Hi; rewrite wa_unsigned by lia; lia) end.
  clear Z2 MU0.
  step. call_sp internal_allocator_spec;
    [exact ST| exact CEIL| lia| exact MI| exact FL| exact IA| exact Z2'| exact PG1| exact PG2| solve_rng|].
  try rename MI0 into MI. clear Z2'.
  match goal with H : stk asegs ?mm lo _ |- _ => rename H into ST end.
  match goal with H : stk asegs ?mm 891776 _ |- _ => rename H into IA' end.
  match goal with H : rw_cells asegs ?mm 1475592 _ |- _ => rename H into FL' end.
  match goal with H : forall j, _ -> bytes_at asegs _ _ _ |- _ => rename H into MAP end.
  snapshot [(bv_unsigned sp - 2176, bv_unsigned sp)]%Z MU1 WM1.
  zstep. setreg 11%Z (Z_to_bv 64 0) ltac:(f_equal; rewrite Z.shiftr_div_pow2 by lia; symmetry; apply Z.div_small; lia).
  step. if_lit.
  zstep.
  remember (Z.shiftr p 32) as j eqn:Hj.
  assert (JR : 0 <= j < 32768) by (subst j; rewrite Z.shiftr_div_pow2 by lia; Z.div_mod_to_equations; lia).
  zstep. rewrite (Z.shiftl_mul_pow2 j 3) by lia. change (2^3) with 8. zstep.
  pose proof (bytes_at_read8 _ _ _ (MAP j JR)) as RD.
  replace (891784 + 8 * j) with (891776 + j * 8 + 8) in RD by lia.
  step. clear RD.
  step. step. if_lit.
  clear Hj JR.
  zstep. zstep. zstep. zstep. zstep.
  step. sstep. step.
  step. step. lstep. step. step.
  step. step. if_lit.
  step. step. step.
  step. step. lstep. step.
  step. step. lstep. step. step.
  step. zstep. zstep. zstep. step.
  change ((Z.b2z (30 <? 1) + -1) mod 18446744073709551616) with 18446744073709551615. rewrite land_ones_l by lia.
  sstep.
  step. if_lit.
  zstep. zstep. step. step. step. step.
  rw_split FRa 1%nat FRa1 FRa2. apply rw_cells_C8_to_C4C4_zero in FRa2. rw_join FRa1 FRa2 FRA.
  apply evtF_done. unfold ficptA_post. do 10 eexists. exists (firstn 2040 (skipn 16 junk)). eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [exact FRA|]. split; [exact FRt|]. split; [exact FRs|]. split; [exact FL'|]. split; [exact IA'|].
  intros j0 Hj0. eapply bytes_at_agree; [exact (MAP j0 Hj0)|].
  intros i Hi. apply MU1. cbn [outside]. rewrite length_le8 in Hi. rewrite wa_unsigned by lia. lia.
Qed.
Lemma ficptD_spec : forall RNG sp gp tp t0 t1 t2 s0x s1x a0 a1 a2 a3 a4 a5 a6 a7 s2x s3x s4x s5x s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (rav s0v s1v s2v s3v s4v s5v spv : word) (F : bvmap 5 word) fc (m : amem) (lo : Z) (junk2 : list byte),
  stk asegs m lo (bv_unsigned sp + -2128) -> ATOP <= lo -> lo <= bv_unsigned sp - 2128 ->
  mem_inv asegs m ->
  (exists csA, rw_cells asegs m (bv_unsigned sp + -2128) csA /\ cells_size csA = 16%nat) ->
  (exists csT, rw_cells asegs m (bv_unsigned sp + -2112) csT /\ cells_size csT = 2040%nat) ->
  rw_cells asegs m (bv_unsigned sp + -72) [C8 spv; CB 8 junk2; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (fun ms' =>
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v a0 a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc rav) fc None m (seg_rom asegs)
      /\ stk asegs m lo (bv_unsigned sp))
    (MS (mkR (Z_to_bv 64 0x5ea98) (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp t0 t1 t2 s0x s1x a0 a1 a2 a3 a4 a5 a6 a7
              s2x s3x s4x s5x s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5ea98) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until junk2. intros ST CEIL LO MI [csA [FRA SZA]] [csT [FRT SZT]] FRS RIMG RSTK. atop_facts.
  word_range sp SPR.
  pose proof (munch_refl (@nil (Z * Z)) m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. do 7 step. zstep. step.
  pose proof (rw_cells_forget asegs _ _ _ FRA) as [jA FRA']. rewrite SZA in FRA'. clear FRA.
  release_frame FRA' ST (bv_unsigned sp + -2112).
  pose proof (rw_cells_forget asegs _ _ _ FRT) as [jT FRT']. rewrite SZT in FRT'. clear FRT.
  release_frame FRT' ST (bv_unsigned sp + -72).
  release_frame FRS ST (bv_unsigned sp).
  apply evtF_done. split; [|exact ST].
  reflexivity.
Qed.
End CANSEC1.
End F_afree_iseg.
Module F_amalloc_iseg.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import KitCore_general.ABase C7_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import StepFAndExecF.StepF.
Import C8_1_general.AKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Definition icptA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (n lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) m' (junk1 junk2 : list byte),
    ms' = MS (mkR (Z_to_bv 64 0x5eb9c) (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp t0 t1 t2
                  sp (Z_to_bv 64 n)
                  (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 0x5eb88) sp (Z_to_bv 64 0) (Z_to_bv 64 1) (Z_to_bv 64 30) a6 a7
                  (Z_to_bv 64 0x5eb88) (Z_to_bv 64 1) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 (bv_unsigned sp + -81))
                  s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x5ebe0) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2144, bv_unsigned sp)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + -2128)
    /\ rw_cells asegs m' (bv_unsigned sp + -2128) [C8 (Z_to_bv 64 (bv_unsigned sp + -2112)); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0)]
    /\ rw_cells asegs m' (bv_unsigned sp + -2112) [CB 2040 junk1]
    /\ rw_cells asegs m' (bv_unsigned sp + -72) [C8 sp; CB 8 junk2; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].
Lemma icptA_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n lo : Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 2128 - 16 ->
  mem_inv asegs m ->
  a0 = Z_to_bv 64 n -> 0 <= n < 2^64 ->
  rw_cells asegs m 0xd9658 [C1 (Z_to_bv 8 1)] ->
  rw_cells asegs m 0xd967c [C4 (Z_to_bv 64 30)] ->
  rw_cells asegs m 0xd0180 [C8 (Z_to_bv 64 0x16a4a8); C8 (Z_to_bv 64 0xd6178); C8 (Z_to_bv 64 0xd8978);
                             C8 (Z_to_bv 64 0xd9668); C8 (Z_to_bv 64 0xd9670); C8 (Z_to_bv 64 0xd9660)] ->
  rw_cells asegs m 0x16a4ca [C1 (Z_to_bv 8 1)] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (icptA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc n lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5e8e4) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until lo. intros ST CEIL LO MI -> NR INI MCS GOT CF34 RIMG RSTK. atop_facts.
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 2128 - 16, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  step.
  carve_frame 2128%nat ST.
  cb_split3 FR 16%nat 2040%nat 72%nat. rw_split FR 1%nat FRa FR'. rw_split FR' 1%nat FRt FRs.
  do 8 step.
  zstep. zstep. step. step.
  step. carve_frame 16%nat ST.
  do 5 step. lstep. step. step. step. if_lit.
  do 4 step. release_frame FR ST (bv_unsigned sp + -2128).
  step. if_lit.
  zstep. zstep. zstep. zstep. zstep.
  step. sstep. step.
  step. step. lstep. step. step.
  step. step. if_lit.
  step. step. step.
  step. step. lstep. step.
  step. step. lstep. step. step.
  step. zstep. zstep. zstep. step.
  change ((Z.b2z (30 <? 1) + -1) mod 18446744073709551616) with 18446744073709551615. rewrite land_ones_l by lia.
  sstep.
  step. if_lit.
  zstep. zstep. step. step. step. step.
  rw_split FRa 1%nat FRa1 FRa2. apply rw_cells_C8_to_C4C4_zero in FRa2. rw_join FRa1 FRa2 FRA.
  apply evtF_done. unfold icptA_post. do 10 eexists. exists (firstn 2040 (skipn 16 junk)). eexists.
  split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|].
  split; [exact FRA|]. split; [exact FRt|]. exact FRs.
Qed.
Definition icptB_post (sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (s0v : word) (F : bvmap 5 word) (fc : bv 32)
    (n lo : Z) (t0 t1 t2 a6 a7 t3 t4 t5 t6 : word) (m : amem) : machine_state -> Prop :=
  fun ms' => exists m',
    ms' = MS (mkR (Z_to_bv 64 0x5ebf4) (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp t0 t1 t2
                  s0v s1
                  (Z_to_bv 64 AINSTANCE) (Z_to_bv 64 n) (Z_to_bv 64 8) (Z_to_bv 64 (bv_unsigned sp + -2128)) (Z_to_bv 64 1) (Z_to_bv 64 1) a6 a7
                  s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x3d160) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 2144, bv_unsigned sp - 2128)]%Z m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp + -2144)
    /\ rw_cells asegs m' (bv_unsigned sp + -2144) [C8 s0v; C8 (Z_to_bv 64 0x5ebf4)].
Lemma icptB_spec : forall RNG ra sp gp tp t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n lo : Z),
  stk asegs m lo (bv_unsigned sp + -2128) -> ATOP <= lo -> lo <= bv_unsigned sp - 2144 ->
  mem_inv asegs m ->
  s1 = Z_to_bv 64 n ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (icptB_post sp gp tp s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 sp F fc n lo t0 t1 t2 a6 a7 t3 t4 t5 t6 m)
    (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp t0 t1 t2 sp s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5ebe4) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until lo. intros ST CEIL LO MI -> RIMG RSTK. atop_facts.
  word_range sp SPR.
  pose proof (munch_refl [(bv_unsigned sp - 2144, bv_unsigned sp - 2128)]%Z m) as MU. pose proof (wmono_refl asegs m) as WM.
  zstep. zstep. step. step.
  carve_frame 16%nat ST.
  do 3 step.
  do 7 step.
  apply evtF_done. unfold icptB_post, AINSTANCE. eexists. split; [reflexivity|].
  split; [exact MU|]. split; [exact WM|]. split; [assumption|]. split; [exact ST|]. exact FR.
Qed.
Lemma icptC_spec : forall RNG sp gp tp t0 t1 t2 s0x s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (rav s0v s1v s2v s3v s4v s5v s0i : word) (F : bvmap 5 word) fc (m : amem) (UB lo : Z) (junk2 : list byte),
  stk asegs m lo (bv_unsigned sp + -2144) -> ATOP <= lo -> lo <= bv_unsigned sp - 2144 ->
  mem_inv asegs m ->
  0 < UB < 2^64 ->
  rw_cells asegs m (bv_unsigned sp + -2144) [C8 s0i; C8 (Z_to_bv 64 0x5ebf4)] ->
  (exists csA, rw_cells asegs m (bv_unsigned sp + -2128) csA /\ cells_size csA = 16%nat) ->
  (exists csT, rw_cells asegs m (bv_unsigned sp + -2112) csT /\ cells_size csT = 2040%nat) ->
  rw_cells asegs m (bv_unsigned sp + -72) [C8 sp; CB 8 junk2; C8 s5v; C8 s4v; C8 s3v; C8 s2v; C8 s1v; C8 s0v; C8 rav] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) ->
  evtF asegs RNG (fun ms' => exists m',
      ms' = MS (mkR rav sp gp tp t0 t1 t2 s0v s1v (Z_to_bv 64 UB) a1 a2 a3 a4 a5 a6 a7 s2v s3v s4v s5v s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc rav) fc None m' (seg_rom asegs)
      /\ munch [] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp))
    (MS (mkR (Z_to_bv 64 0x3d164) (Z_to_bv 64 (bv_unsigned sp + -2144)) gp tp t0 t1 t2 s0x s1 (Z_to_bv 64 UB) a1 a2 a3 a4 a5 a6 a7
              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x3d164) fc None m (seg_rom asegs)).
Proof using rc. ltac2:(PinC.pin_clear [@rc]).
  intros until junk2. intros ST CEIL LO MI UBR FR16 [csA [FRA SZA]] [csT [FRT SZT]] FRS RIMG RSTK. atop_facts.
  word_range sp SPR.
  pose proof (munch_refl (@nil (Z * Z)) m) as MU. pose proof (wmono_refl asegs m) as WM.
  step. if_cases K0; zify_cond K0. { exfalso. lia. }
  do 4 step.
  zstep. do 7 step. zstep. step.
  release_frame FR16 ST (bv_unsigned sp + -2128).
  pose proof (rw_cells_forget asegs _ _ _ FRA) as [jA FRA']. rewrite SZA in FRA'. clear FRA.
  release_frame FRA' ST (bv_unsigned sp + -2112).
  pose proof (rw_cells_forget asegs _ _ _ FRT) as [jT FRT']. rewrite SZT in FRT'. clear FRT.
  release_frame FRT' ST (bv_unsigned sp + -72).
  release_frame FRS ST (bv_unsigned sp).
  apply evtF_done. eexists. split; [reflexivity|]. split; [exact MU|]. split; [exact WM|]. split; [assumption|]. exact ST.
Qed.
End CANSEC1.
End F_amalloc_iseg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P3.
Module F_aput.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl
  AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import C7_Iface.ABase C7_Iface.AQConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import ABytes.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2 C7_1.AKitQ.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(* The code of Put in this build, checked by computation. *)
Local Lemma put_code : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  (P3CodeAnd17More.P3Code._ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m_items
     Symbols.Asan.s__ZN6__asanL8instanceE_p20 Symbols.Asan.Sec.s_got_p58 Symbols.Asan.Sec.s_got_p80
     Symbols.Asan.s__ZNK6__asan18QuarantineCallback7RecycleEPNS_9AsanChunkE
     Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE5DrainEPNS_15QuarantineCacheIS2_EES2_
     Symbols.Asan.s__ZN6__asan12PoisonShadowEmmh
     Symbols.Asan.s__ZN11__sanitizer15QuarantineCacheIN6__asan18QuarantineCallbackEE7EnqueueES2_Pvm).
Proof using . apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End F_aput.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P3.
Module F_aqchunk.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Arr
  InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import AsanCtrl
  AsanEmbed.
Import BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AImg
  ABase.
Import KitCore_general.ABase C7_Iface.ABase C7_Iface.AQConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require ABytes
  AsanRuntimeState.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABytes
  AsanRuntimeState.ADepot_iface.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2 C7_1.AKitQ C7_1.F_aunwind.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
(* The code of QuarantineChunk in this build, checked by computation. *)
Local Lemma qc_code : OffsetPairAnd3More.CodeAt.code_ok asegs
  Symbols.Asan.s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE
  (P3CodeAnd17More.P3Code._ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE_items
  Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv Symbols.Asan.s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE
  Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
  Symbols.Asan.Sec.s_rodata_p5388 (Symbols.Asan.Sec.s_rodata + 0x24f8)
  Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy Symbols.Asan.s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv).
Proof using . apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Section CANSEC1.
Context {rc : runConstT}.
(* The callee's fact of the walk, from this build's lemma of GetCurrentThread. *)
Local Lemma qc_zhgct : P3.ZHGCT_T asegs 0x10000 0x67e000 Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv
  Symbols.Asan.s____environ Symbols.Asan.s___pthread_tsd_main Symbols.Asan.s__ZN6__asanL14tsd_key_initedE
  Symbols.Asan.s__ZN6__asanL7tsd_keyE.
Proof using . unfold P3.ZHGCT_T, SymZh.zhb, SymZh.zhyp. exact get_current_thread_spec. Qed.
Section QChunk.
Variable DI : ADepotIface.
Definition qchunk_post (L : alayout) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t hm n S lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (id : Z) t0 t1 t2 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 Symbols.Asan.s__ZN6__asanL8instanceE_p2d8) (Z_to_bv 64 (t +
      80)) (Z_to_bv 64 (t + 208)) (Z_to_bv 64 S)
                  (Z_to_bv 64 hm) (Z_to_bv 64 n) a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64
               Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m)
               fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 1072, bv_unsigned sp); (hm + 16, hm + 24); (ADEPOT_LO, ADEPOT_HI); (al_nodes L, al_nodes L + 1048576); (al_store L, al_store L + 8388608)]%Z m m'
    /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ rw_cells asegs m' (hm + 16) [C8 (Z_to_bv 64 id)] /\ 0 < id < 2^31
    /\ ADEPOT DI L m'.
Lemma qchunk_spec : forall (L : alayout) (t hm S : Z) RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : amem) (n ctx b1 actx lo sz pc : Z) (uw top bot : word) (tb : list word) (tr : list Z),
  stk asegs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - 48 - ADEPOT_STACK ->
  mem_inv asegs m ->
  tp = Z_to_bv 64 ATP ->
  a0 = Z_to_bv 64 AINSTANCE -> a1 = Z_to_bv 64 hm -> a3 = Z_to_bv 64 S ->
  rw_cells asegs m hm [C1 (Z_to_bv 8 3); C1 (Z_to_bv 8 b1); C2 (Z_to_bv 64 0); C4 (Z_to_bv 64 n); C8 (Z_to_bv 64 actx)] ->
  rw_cells asegs m (hm + 16) [C8 uw] -> 0 <= b1 < 256 -> 0 <= n < 2^32 ->
  AIMG_HI <= hm -> hm + 24 <= ATOP ->
  rw_cells asegs m ATSDI [C1 (Z_to_bv 8 1)] -> rw_cells asegs m ATSDK [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m ATP88 [C8 (Z_to_bv 64 ATSD)] -> rw_cells asegs m ATSD [C8 (Z_to_bv 64 ctx)] ->
  rw_cells asegs m (ctx + 152) [C8 (Z_to_bv 64 t)] -> rw_cells asegs m (ctx + 8) [C4 (Z_to_bv 64 0)] ->
  rw_cells asegs m t [C8 (Z_to_bv 64 ctx); C8 top; C8 bot] ->
  0 < ctx -> AIMG_HI <= ctx -> ctx + 4096 <= ATOP -> iclr t 4096 -> t + 4096 <= ATOP ->
  rw_cells asegs m S [C8 (Z_to_bv 64 (S + 16)); C4 (Z_to_bv 64 sz); C4 (Z_to_bv 64 0)] ->
  u64arr asegs m (S + 16) tb -> length tb = 255%nat ->
  sz = 1 + Z.of_nat (length tr) -> sz <= 255 ->
  map bv_unsigned (firstn (Datatypes.S (length tr)) tb) = pc :: tr -> In (pc :: tr) (al_U L) ->
  bv_unsigned sp <= S -> S + 2056 <= 2^47 ->
  ADEPOT DI L m ->
  AIMG_HI <= al_nodes L -> al_nodes L + 1048576 <= ATOP -> AIMG_HI <= al_store L -> al_store L + 8388608 <= ATOP ->
  (hm + 24 <= al_nodes L \/ al_nodes L + 1048576 <= hm) -> (hm + 24 <= al_store L \/ al_store L + 8388608 <= hm) ->
  (hm + 24 <= t \/ t + 4096 <= hm) -> (hm + 24 <= ctx \/ ctx + 4096 <= hm) ->
  (t + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= t) -> (t + 4096 <= al_store L \/ al_store L + 8388608 <= t) ->
  (ctx + 4096 <= al_nodes L \/ al_nodes L + 1048576 <= ctx) -> (ctx + 4096 <= al_store L \/ al_store L + 8388608 <= ctx) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S 2056 -> rng RNG ctx 4096 -> rng RNG t 4096 -> rng RNG hm 24 ->
  rng RNG (al_nodes L) 1048576 -> rng RNG (al_store L) 8388608 ->
  evtF asegs RNG (qchunk_post L ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t hm n S lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64
          Symbols.Asan.s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE) fc
          None m (seg_rom asegs)).
Proof using rc DI. ltac2:(PinC.pin_clear [@rc; @DI]).
  unfold qchunk_post.
  P3.apply_walk (@P3.qchunk_w _ asegs 0x10000 0x67e000
    Symbols.Asan.s__ZN6__asan9Allocator15QuarantineChunkEPNS_9AsanChunkEPvPN11__sanitizer18BufferedStackTraceE
    Symbols.Asan.s__ZN6__asan16GetCurrentThreadEv Symbols.Asan.s__ZN11__sanitizer13StackDepotPutENS_10StackTraceE
    Symbols.Asan.s__ZN11__sanitizer10QuarantineIN6__asan18QuarantineCallbackENS1_9AsanChunkEE3PutEPNS_15QuarantineCacheIS2_EES2_PS3_m
    Symbols.Asan.Sec.s_rodata_p5388 (Symbols.Asan.Sec.s_rodata + 0x24f8)
    Symbols.Asan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy Symbols.Asan.s__ZN11__sanitizer15StaticSpinMutex8LockSlowEv
    Symbols.Asan.s__ZN6__asanL8instanceE Symbols.Asan.s____environ Symbols.Asan.s___pthread_tsd_main
    Symbols.Asan.s__ZN6__asanL14tsd_key_initedE Symbols.Asan.s__ZN6__asanL7tsd_keyE
    Symbols.Asan.s__ZN11__sanitizerL10stackStoreE (Symbols.Asan.Sec.s_bss + 0x5255d0) al_nodes al_store (ADEPOT DI)
    (proj1 qc_code) (proj2 qc_code) ltac:(apply P3.zrg_leb; reflexivity) ltac:(apply P3.zrg_leb; reflexivity)
    ltac:(apply P3.zrg_leb; reflexivity) ltac:(apply P3.zrg_leb; reflexivity) ltac:(apply P3.zrg_leb; reflexivity)
    ltac:(apply P3.zrg_leb; reflexivity) P3.box_img eq_refl rc (adi_put DI) (adi_frame DI) rw_cells_C4C4_to_C8
    qc_zhgct).
Qed.
End QChunk.
End CANSEC1.
End F_aqchunk.
Module F_aalloc2.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree
  Nodes
  Decode Arr.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  MonadFAndAProto.AProto
    OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase.
Import C7_Iface.ABase.
Import AsanRuntimeState.ADepot_iface.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import AKit.
Import C7_3.AKit2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
Import AFreeModelAnd4More.AModelFacts.
Import C7_1.F_memset.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  APoisonR_ifaceAndF_apoison.
Import APoisonR_ifaceAndF_apoison.F_apoison.
Import C7_1.F_apoison C7_1.F_aalloc_s.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_after_call
  segs m
  m' MU WM ::= C8_Iface_general.Defaults_Tac.transport_after_call_default segs m m' MU WM.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs
  ::= lazymatch goal with | SC :
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx a _ ?X ?b |-
    _ =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X b
  | _ => OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx_pose
    true a
    bs
  ltac:(fun SC X b =>
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_sc
    segs m a
    bs SC X
  b) ltac:(OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac.transport_chunks_orig
    segs m
  a bs) end.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_default.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  C8_Iface_general.Defaults_ZBridge.zs_idioms_in_default H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C7_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac transport_after_call segs m m' MU WM ::=
  C7_5_general.F_amalloc_tailg.transport_after_call_of_F_amalloc_tailg segs m m' MU WM.
End F_aalloc2.
