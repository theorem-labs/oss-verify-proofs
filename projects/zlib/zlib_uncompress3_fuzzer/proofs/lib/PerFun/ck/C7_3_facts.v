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
   b8db700b1bdbb4da1356111cc840fa1a9acbae84a2a6e6a571a2ce0c38a532c6; items without data of ck/C7_3.v; a lemma that used
   the place of a file structure in the image is stated for every place outside the shadow; names of files that are
   joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: one lemma that nothing uses left out; one repeated tactic left out; loads and
   names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C7_3_facts.v,
   SHA-256 92878d952d40249641762f2a6818f967808103466842675fc9b10ae2f384fe1d; with the module paths of this target. *)
(* 1 module: statements about the program's image that state no address, word or byte of it, from C7_3
   (F_printf_core_common). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C7_2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  Stdio_kitAndRtCells
  MonadFAndAProto AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require ATypes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require WalkAndLiaTier0U
  LiaTuning StoreFast ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C7_3_general.

Module F_printf_core_common.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import STRW_memsetAndRunDraw.RunDraw Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia
  Stdlib.Bool.Bool LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StdioAnd5More.Monad Shadow
    BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit Stdio_kitAndRtCells.Stdio_kit ATypes
    MonadFAndAProto.MonadF
  C7_2.MonadF AsanW.AImg StepFAndExecF.ExecF asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Open Scope mspec_scope.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Section PrintfCore.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Context {St : Type}.
Variables (Fp B BS : Z) (RB : region).
Variables (RNG : footprint).
Variables (m0 : word -> option byte).
Hypothesis RBI : inreg RB B BS.
Hypothesis RC_B : rclean m0 RB.
Lemma appB : (B + BS <= KLOW \/ KHIGH <= B)%Z.
  Proof using B BS RB m0 RBI RC_B. ltac2:(PinC.pin_clear [@B; @BS; @RB; @m0; @RBI; @RC_B; @ra; @A; @LO; @GLO; @fmt;
    @slots; @SINK; @lo; @rfmt; @q; @AP]).
    clear - RC_B RBI. destruct RC_B as [SH LT]. pose proof (shclean_app_blk _ _ _ _ _ SH) as [_ AB].
    unfold inreg in RBI. unfold KLOW, KHIGH, KEND in *. lia.
  Qed.
Lemma implAM_eq_ms : forall {X} (c : M St X) s Q ms ms', ms = ms' -> implAM RNG c s Q ms' -> implAM RNG c s Q ms.
  Proof using St RNG. intros X c s Q ms ms' -> H. exact H. Qed.
Variables (q lo AP : Z).
Hypothesis LO : (lo <= q)%Z.
Hypothesis SEP_F : (Fp + 232 <= KLOW \/ KHIGH <= Fp)%Z.
Hypothesis HAP : (q <= AP)%Z.
Hypothesis KH : (KHIGH <= lo)%Z.
Local Abbreviation W := (C7_3_general.F_printf_core_common.W Fp B BS q lo AP).
Lemma appW_W : appW W.
  Proof using Fp B BS RB q m0 lo AP LO SEP_F HAP KH RBI RC_B.
    pose proof appB as APPB.
    clear - LO SEP_F HAP KH APPB. unfold C7_3_general.F_printf_core_common.W. unfold appW.
    repeat (apply Forall_cons; [cbn [fst snd]; unfold KLOW, KHIGH in *; lia|]). apply Forall_nil.
  Qed.
End PrintfCore.
End F_printf_core_common.
