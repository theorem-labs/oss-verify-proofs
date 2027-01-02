(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: ADepot_init.v (release lines
   18-40, 42-57, 59-81, 88-94, 96-100, 102-111, 113-117, 119-120, 122-133, 135-220; addresses written as Symbols names),
   ASecSlog.v (its Ltac, Require, Import, Unset and Open Scope lines only), F_afreeC_iface.v (its Require, Import, Unset
   and Open Scope lines only), ASF_read.v (release lines 31-85, 87-88, 90-94, 96-207, 209-262, 264-273, 275-357),
   F_irt.v (release lines 19-25, 70-79, 82-86, 88-89, 91-101, 103-109, 111-117, 224-234, 334-340, 342-358; istrlen_spec,
   istrchr_spec and imemset_specZ proved from the walks of internal_strlen, internal_strchr and internal_memset in
   zshared/P1.v, find_byte_Some and find_byte_None from their copies there; the sections Strlen, Strchr and Memset,
   list_all_repeat, lor_land15_ne and imemset_post removed; addresses written as Symbols names), I_printf_lib.v (release
   lines 36-37, 39-40, 42-46, 48-63, 77-79, 101-107, 110-112, 115-119, 121-123, 129-136, 142-149, 151-157, 159-185,
   188-194), F_memchr.v (its Require, Import, Unset and Open Scope lines only), I_strnlen.v (release lines 49-50, 53-54,
   69-72, 106-127, 308, 311-318, 327, 363-368, 376-391, 604-618; 5 names not in the release; addresses written as
   Symbols names), Strnlen_proof.v (release lines 15-16, 18-40), F_printf_core_conv.v (release lines 100, 106, 122, 139,
   156-157, 160-162, 312-404, with a new proof at 312-404: exact of the walk in zshared/P2pc5.v; also the new lemma
   printf_core_code_AU; removed: Fok, Fok_trans, env_now, fmt_rng, lo_cells14, lo_join, lo_split, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvd.v (release lines 91, 146-147,
   308-354, with a new proof at 308-354: exact of the walk in zshared/P2pc1.v; removed: env_now, fl_shl52, fmt_rng,
   lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvfp.v
   (release lines 91, 118, 153, 298-344, with a new proof at 298-344: exact of the walk in zshared/P2pc1.v; removed:
   Fok, Fok_trans, env_now, fmt_rng, fp_postq, lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses
   written as Symbols names), F_printf_core_cvs.v (release lines 91, 114, 132, 152, 307-384, with a new proof at
   307-384: exact of the walk in zshared/P2pc1.v; removed: body_loc, env_now, fmt_rng, lo_cells, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvu.v (release lines 91, 146, 148,
   299-310, with a new proof at 299-310: exact of the walk in zshared/P2pc1.v; removed: env_now, fmt_rng, lo_cells,
   out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names), F_printf_core_cvx.v (release
   lines 91, 142, 150-151, 300-359, with a new proof at 300-359: exact of the walk in zshared/P2pc1.v; removed: POST,
   env_now, fmt_rng, lo_cells, out_callq, rc_now, sink_call, sink_store, tinv; addresses written as Symbols names),
   F_printf_core_dir.v (release lines 91, 121, 123, 125-127, 302-407, with a new proof at 302-407: exact of the walk in
   zshared/P2pc2.v; removed: SPv, env_now, fmt_rng, lo_cells, out_callq, rc_now, sfx, sink_call, sink_store, tinv;
   addresses written as Symbols names), F_printf_core_dloop.v (release lines 91, 144, 298-359, with a new proof at
   298-359: exact of the walk in zshared/P2pc4.v; removed: dloop_post, env_now, fmt_rng, out_callq, rc_now, sink_call,
   sink_store, tinv; addresses written as Symbols names), F_printf_core_end.v (release lines 91, 119, 128, 299-306, with
   a new proof at 299-306: exact of the walk in zshared/P2pc1.v; removed: env_now, fmt_rng, out_callq, rc_now,
   sink_call, sink_store, tinv; addresses written as Symbols names); in the 18 modules made from release files, these
   sentences that the release texts do not have: 77 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and
   tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 17 of the 18 modules); 49
   Local redefinitions that set the tactic hooks acc_facts, addr_diff, transport_after_call, zs_idioms, zs_idioms_in,
   zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_ modules of
   ck/C8_1.v; 33 other Local redefinitions, of acc_facts, transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (16 of
   them with names in the body written with a longer module path in front, for example store_ctx as
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac.store_ctx); 2 release sentences in
   which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of them Local redefinitions);
   Proof using lines on 74 lemmas, 73 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's
   context the section variables that its list does not name, but not one that the goal depends on, nor a section Let
   whose hypotheses all stay; in 37 sentences besides the Local redefinitions, names written with a longer module path
   in front (for example F_printf_core_common.ctx_all as C8_3.F_printf_core_common.ctx_all); in those modules, besides
   the Requires of ZArithSel, 356 Require, Import and Export sentences that the release texts do not have (84 Import
   sentences of modules of the merged ck/ files (for example Import C8_1.ABase); 81 release sentences with some of their
   names only; 151 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 15 release sentences (whole, or with
   only some of their names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written
   asan_agrees_alloc_forced_only.AsanW; 12 Requires of lib/Symbols.v; 1 Import by full module path (Import
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog.AsanS); 12 others (for example From
   OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt)), in place of 187 of theirs; in the 18 modules made
   from release files, against the release texts, leaving out changes only of white space or of these kinds (Require,
   Import and Export sentences; numbers written as Symbols names; names written with a longer module path; module paths
   of asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines;
   pin_clear steps; Local redefinitions of tactics; and Section CANSEC, Context and End CANSEC lines): 24 new or changed
   proofs, in the modules F_irt, I_strnlen, F_printf_core_conv, F_printf_core_cvd, F_printf_core_cvfp,
   F_printf_core_cvs, F_printf_core_cvu, F_printf_core_cvx, F_printf_core_dir, F_printf_core_dloop and
   F_printf_core_end; 9 new or changed lemma statements, in the modules F_irt, I_strnlen and F_printf_core_conv; 4 other
   new or changed sentences, in the modules F_memchr and I_strnlen; besides the cited lines, the modules with cited
   lines copy word for word these lines of the same release files (each release line counted once): 87 lines of Require
   and Import sentences; 500 lines of Section, Variables, Hypothesis, Context and End sentences; 24 lines of Set and
   Unset sentences; 33 lines of Open Scope sentences; 98 lines of Ltac definitions and Ltac redefinitions; and 3 lines
   of Notations; outside the cited lines, the modules with cited lines hold 22 release lines whose only change is white
   space (line breaks or indentation), 27 whose only change, apart from white space, is that numbers are written as
   Symbols names, and 143 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (141 lines of Require
   sentences and 2 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 35 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 15 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: its links to the shared walk of printf_core name the renamed files
   zshared/PrintfCoreKit.v, PrintfCoreWalk1.v, PrintfCoreWalk2.v, PrintfCoreWalk4.v and PrintfCoreWalk5.v, and give the
   walk this family's record (zshared/PrintfCoreAsanEnv.v); the instruction list comes from zshared/PrintfCoreCode.v. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_7.v, SHA-256
   b85e969a2184c175ef2c02873bc3143116f90f882ce413de2624b9f10bcc87fe; the bytes of printf's jump table are this target's;
   addresses, sizes and names are this target's; offsets and lengths of one binary became fields of the record, or went
   to the build's own file; addresses of read-only data became variables that each build's file fills; without its lists
   of instruction words, which have a file of their own; one more argument where a lemma over the image's end is used;
   modules that other files load for their statements stand in ck/C8_IfaceHeap.v now; names the joined files without a
   walk for the modules that stand there now; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; a tactic called by another name; short names added. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_7.v, SHA-256
   b980171d219cd0d406ec3731739141898fc6b5eafd76a56e0362ece675e77abb; with the module paths, addresses and data of this
   target. *)
Set Warnings "-require-in-module".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_Iface C8_IfaceHeap C8_6.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.AS Require
  MainEntryBoth.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  BothRuntimeState_general C78_general2 C7_3_general C7_4_general2 C7_6_general C8_1_general C8_Iface_general
  C8_Iface_general2And3More StwPShared_generalAndF_printf_iface_general KitCore_general P5t_general
  SFModel_generalAndF_memset_general Strnlen_iface_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.ck Require C8_1_facts C8_2_facts
  C8_3_generalAndC8_10_general
  C8_4_general C8_7_facts C8_7_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  Strnlen_iface_data.
Local Ltac MachineStepsAndNumberGoals.Step.is_concrete_map R ::= Tac.is_concrete_map_of_tac R.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_get ::= Tac.map_cbv_get_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.map_cbv_set ::= Tac.map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= Tac.mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= Tac.mem_after_store_opt_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.solve_load ::= Tac.solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::=
  MachineSteps_FastStepsAndStepDiet.StepFast.step_core_of_stepfast segs R F pc fc rv m ro.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= MachineSteps_FastStepsAndStepDiet.StepFast.zstep_of_stepfast.
Local Ltac ZifyLit.zify_pre_extra ::= RunDraw.atop_facts.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= StepFAndExecF.StepF.step_core_of_stepf segs RNG
  R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= StepFAndExecF.StepF.zstep_of_stepf.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(Corelib.Init.Datatypes.false).
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Module ASecSlog.
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree
  AsanCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABase.
Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
Import AFreeModelAnd4More.AModelFacts.
Import C8_IfaceHeap.APrimFacts C8_5.F_acache3 C8_IfaceHeap.ASecFacts.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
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
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
End ASecSlog.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_3_generalAndC8_10_general.C8_3_general.AKit2.addr_diff_of_c8_3 E A.
Module F_afreeC_iface.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode Arr InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
Import C8_Iface.ABase C8_Iface.AQConst.
Import BothRuntimeState.ADepot_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF.
Import StepFAndExecF.StepF.
Import C8_1.AKitQ.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  APoisonR_ifaceAndF_apoison.
Import APoisonR_ifaceAndF_apoison.F_apoison.
Import C8_1.F_apoison C8_1.F_aalloc1 C8_4.F_afree_tail C8_4.F_afree_icpt.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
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
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
End F_afreeC_iface.
Module ASF_read.
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells
  RegsEquivAnd2More Arr Tac ITree Nodes Decode.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem Cells
  MemAnd3More.Exec
  MachineStepsAndNumberGoals.Step
    RegsEquivAnd2More.Frame
  Arr OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require ITreeA.
Import StepFAndExecF.ExecF ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import STree AsanCtrl AsanEmbed.
Import KitCore_general.ABase BothRuntimeState_general2And3More.ABase_general.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg
  ABase.
Import C8_Iface.ABase.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  ABytes.
Import C8_Iface.AQConst.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARep BothRuntimeState.ARep.
Import C8_Iface.ARep.
Import BothRuntimeState_general.ARepQ BothRuntimeState.ARepQ.
Import C8_Iface.AQConst C8_Iface_general.ARepQ C8_Iface.ARepQ C8_1_general.ARepQP C8_1.ARepQP.
Import BothRuntimeState_general2And3More.BothRuntimeState_general2.ARepFrame
  BothRuntimeState.ARepFrame BothRuntimeState.ARepKit BothRuntimeState.ALayout BothRuntimeState.AHeapP.
Import C8_Iface.AHeapP.
Import AFreeModelAnd4More.AModelFacts AFreeModelAnd4More.AFreeModel.
Import C8_1.AFreeRep C8_1_facts.AFreeGeo
  C8_1.AFreeGeo C7_4_general2.F_afree_tail
  C8_4.F_afree_tail C7_4_general2.F_afree_icpt
  C8_4.F_afree_icpt C7_4_general2.AFreeRead
  C8_4_general.AFreeRead
  C8_4.AFreeRead C8_7.F_afreeC_iface.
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
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1.
Context {rc : runConstT}.
Section VariantS.
Variables (H : aholes) (L : alayout) (st : astate) (X : aconc) (Q : qconc) (m : amem) (RNG : footprint) (hm n : Z).
Hypothesis ALO : alayout_ok L.
Hypothesis ARNG : arng L RNG st.
Hypothesis AR : AREP H L st X m.
Hypothesis AQ : AQUAR_at L st X Q m.
Hypothesis N1 : 1 <= n.
Hypothesis NQM : n <= Q_MAX.
Hypothesis HM0 : ablk hm (hm + 24).
Hypothesis HMSEP : forall kk, 0 <= kk < ndist st K_BATCH_CLASS -> hm + 24 <= abatch_addr L kk \/ abatch_addr L kk + 8192 <= hm.
Local Abbreviation WFS' := (C8_7_facts.ASF_read.WFS' (rc:=rc) H L st X m AR).
Local Abbreviation CPS' := (C8_7_facts.ASF_read.CPS' L st X Q m AQ).
Lemma read_ek_appS : forall stj chunks k24,
  enq_is_app st = true ->
  let ek := ek_of L st X Q n k24 stj chunks in
  forall (maxc csz : word) (cnt24 : Z),
  rw_cells bsegs m (al_t L + 2128) [C4 (Z_to_bv 64 (c_count (get_cls st K_BATCH_CLASS))); C4 (Z_to_bv 64 (max_count st K_BATCH_CLASS));
                                     C8 (Z_to_bv 64 (if a_cinit st then size_of_class K_BATCH_CLASS else 0))] ->
  rw_cells bsegs m (al_t L + 2784) [C8 stj] ->
     ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) (qlast L (q_loc Q)) n hm m
  /\ ek_seps ek L hm (qlast L (q_loc Q))
  /\ ek_delta ek n = n /\ ek_b ek (qlast L (q_loc Q)) = qlast L (q_loc Q)
  /\ (exists l bl ql qz, a_qloc st = l ++ [bl] /\ q_loc Q = ql ++ [qz] /\ length ql = length l /\ b_count bl <> Q_BATCH
        /\ ek = EkAppend 0 (b_size bl) (b_count bl) (map (Z_to_bv 64) (qhdrs L (b_chunks bl) (qb_ks qz)))
                        (c_count (get_cls st K_BATCH_CLASS)) (Z_to_bv 64 (max_count st K_BATCH_CLASS))
                        (Z_to_bv 64 (if a_cinit st then size_of_class K_BATCH_CLASS else 0)) stj).
Proof using rc H L st X Q m RNG hm n ALO ARNG AR AQ NQM HMSEP. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @Q; @m;
  @RNG; @hm; @n; @ALO; @ARNG; @AR; @AQ; @NQM; @HMSEP]).
  intros stj chunks k24 EA ek maxc csz cnt24 CR STS. subst ek. unfold ek_of. rewrite EA. cbv zeta.
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & _).
  destruct AQ as (GC & [QC ABL] & GL & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  pose proof EA as EA0. unfold enq_is_app in EA0.
  destruct (rev (a_qloc st)) as [|blr rl] eqn:RV; [discriminate|].
  assert (QL : a_qloc st = rev rl ++ [blr]) by (rewrite <- (rev_involutive (a_qloc st)), RV; reflexivity).
  destruct (Z.eqb_spec (b_count blr) Q_BATCH) as [|NFULL]; [discriminate|]. clear EA0.
  set (l := rev rl) in *. set (bl := blr) in *.
  assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL, length_app; cbn; lia).
  destruct (q_loc Q) as [|q0 qs0] eqn:QQ0; [cbn in LQ; lia|]. rewrite <- QQ0 in *.
  assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]).
  { apply app_removelast_last. rewrite QQ0. discriminate. }
  set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
  assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; lia).
  rewrite QL, last_app1.
  unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
  cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
  assert (QLST : qlast L (q_loc Q) = abatch_addr L (qb_slot qz)) by (rewrite QQ; apply qlast_app1).
  assert (INz : In qz (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity).
  pose proof (bslot_range L st X Q WFS' CPS' qz INz) as KZ.
  pose proof (bslot_geo L st X ALO WFS' (qb_slot qz) KZ) as (B0 & B1 & BAL & BT & BN & BS & BR).
  destruct (bslot_busy L st X Q CPS' qz INz) as (yz & Hyz & Syz & Cyz & Kyz).
  pose proof (HMSEP (qb_slot qz) KZ) as DH.
  assert (INbl : In bl (a_qloc st ++ a_qglob st)) by (apply in_or_app; left; rewrite QL; apply in_or_app; right; left; reflexivity).
  pose proof (batches_bytes_In _ bl NF INbl) as [SZ1 _].
  assert (SZ2 : b_size bl <= a_qloc_bytes st).
  { rewrite NB1. apply Forall_app in NF. destruct NF as [NFl _]. exact (proj2 (batches_bytes_In _ bl NFl ltac:(rewrite QL; apply in_or_app; right; left; reflexivity))). }
  rewrite QLST. unfold fhm in *.
  split; [| split; [| split; [reflexivity| split; [reflexivity|]]]].
  -
    cbn [ek_pre]. unfold Q_BATCH, Q_BATCH_BYTES, Q_CACHE, Q_MAX in *.
    split; [rewrite ?QL, length_app; cbn; lia|]. split; [exact Z1|]. split; [lia|]. split; [lia|]. split; [lia|]. split; [lia|].
    split; [exact Z2|]. split; [rewrite length_map, qhdrs_length by exact Z5; rewrite Z4; lia|].
    split; [exact Z3|]. split; [exact B0|]. split; [exact B1|]. split; [exact BT|]. split; [generalize DH; clear; intros; lia|].
    split; [exact CR|]. split; [exact STS|]. apply BR. exact ARNG.
  - cbn [ek_seps]. split; [exact DH|]. split; [exact BN| exact BS].
  - exists l, bl, ql, qz. split; [first [exact QL| reflexivity]|]. split; [exact QQ|]. split; [exact LNl|]. split; [exact NFULL|]. reflexivity.
Qed.
Local Abbreviation max_count_24S := (C7_6_general.ASF_read.max_count_24S st).
Local Abbreviation cnt24_le16S := (C8_7_facts.ASF_read.cnt24_le16S (rc:=rc) H L st X m AR).
Lemma read_ek_newS : forall stj,
  enq_is_app st = false -> 0 < c_count (get_cls st K_BATCH_CLASS) ->
  rw_cells bsegs m (al_t L + 2784) [C8 stj] ->
  exists k24 chunks, let ek := ek_of L st X Q n k24 stj chunks in
     ek_pre ek RNG (al_t L) (Z.of_nat (length (a_qloc st))) (qlast L (q_loc Q)) n hm m
  /\ ek_seps ek L hm (qlast L (q_loc Q))
  /\ ek_delta ek n = n + 8192 /\ ek_b ek (qlast L (q_loc Q)) = abatch_addr L k24
  /\ nth_error (xc_cache (x_cls X K_BATCH_CLASS)) (Z.to_nat (c_count (get_cls st K_BATCH_CLASS) - 1)) = Some k24
  /\ busy_of X K_BATCH_CLASS k24 = None /\ 0 <= k24 < ndist st K_BATCH_CLASS
  /\ ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))
  /\ junk_at m (abatch_addr L k24) 8192 /\ fill_at m (shad (abatch_addr L k24)) (shlen 8192) 0xfa
  /\ a_cinit st = true
  /\ ((a_qloc st = [] /\ q_loc Q = [])
      \/ (exists l bl ql qz, a_qloc st = l ++ [bl] /\ q_loc Q = ql ++ [qz] /\ length ql = length l /\ b_count bl = Q_BATCH
            /\ qlast L (q_loc Q) = abatch_addr L (qb_slot qz) /\ 0 <= qb_slot qz < ndist st K_BATCH_CLASS /\ qb_slot qz <> k24))
  /\ ek = EkNew (match a_qloc st with [] => false | _ => true end) 0 (b_size (List.last (a_qloc st) dummy_batch))
               (c_count (get_cls st K_BATCH_CLASS)) (Z_to_bv 64 (max_count st K_BATCH_CLASS))
               (Z_to_bv 64 (if a_cinit st then size_of_class K_BATCH_CLASS else 0)) stj
               (Z_to_bv 64 (acompact K_BATCH_CLASS k24)) chunks (al_space_beg L) (abatch_addr L k24)
               (map (Z_to_bv 64) (qhdrs L (b_chunks (List.last (a_qloc st) dummy_batch)) (qb_ks (List.last (q_loc Q) dummy_qb)))).
Proof using rc H L st X Q m RNG hm n ALO ARNG AR AQ HM0 HMSEP. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @Q; @m;
  @RNG; @hm; @n; @ALO; @ARNG; @AR; @AQ; @HM0; @HMSEP]).
  intros stj EA POS STS.
  pose proof (ablk_lin _ _ HM0) as (HML1 & HML2 & HML3 & HML4). unfold AIMG_HI in HML1.
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BS & _).
  pose proof AQ as AQ0. destruct AQ0 as (GC & [QC ABL] & GL & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  destruct (kit_cache_pop H L st X m K_BATCH_CLASS (c_count (get_cls st K_BATCH_CLASS)) AR K24 eq_refl POS)
    as (k24 & chunks & NK & NB & KK & CR & CH & LCH & NTH & JK & FSH).
  rewrite size_of_class_24 in JK, FSH.
  assert (CIN : a_cinit st = true).
  { pose proof max_count_24S as MC. pose proof WFS' as WF0. destruct WF0 as (_ & _ & _ & _ & _ & PERC & _).
    destruct (PERC K_BATCH_CLASS K24) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & CNTB & _).
    unfold max_count in CNTB |- *. destruct (a_cinit st); [reflexivity| exfalso; lia]. }
  exists k24, chunks. cbv zeta. unfold ek_of. rewrite EA. cbv zeta.
  assert (NIB : ~ In k24 (map qb_slot (q_loc Q ++ q_glob Q))).
  { intros Hin. apply (BS k24) in Hin. destruct Hin as (y & Hy & Sy & Cy & Ky).
    enough (E : busy_of X K_BATCH_CLASS k24 <> None) by (apply E; exact NB).
    intros E. unfold busy_of in E. destruct (List.find _ _) eqn:FE; [discriminate|].
    apply (List.find_none _ _ FE) in Hy. rewrite Cy, Ky, !Z.eqb_refl in Hy. discriminate. }
  pose proof (bslot_geo L st X ALO WFS' k24 KK) as (B0 & B1 & BAL & BT & BN & BSR & BR).
  pose proof (HMSEP k24 KK) as DHB.
  pose proof (alayout_space L ALO) as (SP1 & SP2 & SP3 & SP4).
  destruct AR as (_ & _ & INST & _). destruct INST as (I32 & _).
  replace (acache_addr L K_BATCH_CLASS) with (al_t L + 2128) in CR, CH by (unfold acache_addr, K_BATCH_CLASS; lia).
  replace (al_t L + 2128 + 16) with (al_t L + 2128 + 16) in CH by lia.
  assert (IXS : bv_unsigned (Z_to_bv 64 (acompact K_BATCH_CLASS k24)) = k24 * 512 /\ k24 * 512 < 2^32).
  { unfold acompact. rewrite size_of_class_24. change (8192 / 16) with 512.
    assert (KB : k24 < 2^19).
    { pose proof (slot_geo L st X K_BATCH_CLASS k24 ALO WFS' K24 KK) as (_ & _ & _ & SG1 & SG2 & SG3 & SG4 & _).
      rewrite size_of_class_24 in SG2. unfold aslot_addr, K_FREEARR_OFF in *. rewrite size_of_class_24 in SG2. generalize SG1 SG2 SG3 SG4 KK. clear. intros. nia. }
    rewrite unsigned_lit by lia. lia. }
  destruct IXS as [IX1 IX2].
  assert (HBq : abatch_addr L k24 = al_space_beg L + 24 * 2 ^ 32 + 16 * bv_unsigned (Z_to_bv 64 (acompact K_BATCH_CLASS k24))).
  { rewrite IX1. unfold abatch_addr, aslot_addr, aregion. rewrite size_of_class_24. unfold K_REGION, K_BATCH_CLASS. lia. }
  pose proof EA as EA0. unfold enq_is_app in EA0.
  destruct (a_qloc st) as [|b0 bs0] eqn:QL0.
  -
    assert (QQ0 : q_loc Q = []) by (destruct (q_loc Q); [reflexivity| cbn in LN1; discriminate]).
    rewrite QQ0. cbn [qlast last qaddrs map List.last b_chunks qb_ks qhdrs dummy_batch dummy_qb b_size length Z.of_nat].
    unfold fhm in *.
    split; [| split; [| split; [reflexivity| split; [reflexivity|]]]].
    + cbn [ek_pre]. atop_facts. rewrite CIN.
      split; [split; reflexivity|]. split; [exact I32|]. split; [rewrite ?CIN in CR; exact CR|]. split; [exact CH|]. split; [exact LCH|].
      split; [split; [exact POS| exact cnt24_le16S]|]. split; [exact NTH|]. split; [lia|]. split; [exact STS|].
      split; [exact HBq|]. split; [exact JK|]. split; [lia|]. split; [exact B0|]. split; [exact B1|].
      split; [exact BT|]. split; [generalize (proj1 (alayout_t L ALO)); clear; intros; lia|]. split; [lia|].
      split; [generalize DHB; clear; intros; lia|]. split; [lia|]. apply BR. exact ARNG.
    + cbn [ek_seps]. split; [exact DHB|]. split; [exact BN|]. split; [exact BSR|]. intros; discriminate.
    + split; [exact NK|]. split; [exact NB|]. split; [exact KK|]. split; [rewrite QQ0 in NIB; exact NIB|]. split; [exact JK|]. split; [exact FSH|].
      split; [exact CIN|]. split; [left; split; [reflexivity| first [exact QQ0| reflexivity]]|]. rewrite CIN. reflexivity.
  -
    rewrite <- QL0 in *.
    destruct (rev (a_qloc st)) as [|blr rl] eqn:RV; [exfalso; rewrite <- (rev_involutive (a_qloc st)), RV in QL0; discriminate|].
    assert (QL : a_qloc st = rev rl ++ [blr]) by (rewrite <- (rev_involutive (a_qloc st)), RV; reflexivity).
    destruct (Z.eqb_spec (b_count blr) Q_BATCH) as [FULL|]; [| discriminate]. clear EA0.
    set (l := rev rl) in *. set (bl := blr) in *.
    assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL, length_app; cbn; lia).
    assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]).
    { apply app_removelast_last. destruct (q_loc Q); [cbn in LQ; lia| discriminate]. }
    set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
    assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; lia).
    unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
    cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
    assert (QLST : qlast L (q_loc Q) = abatch_addr L (qb_slot qz)) by (rewrite QQ; apply qlast_app1).
    assert (INz : In qz (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity).
    pose proof (bslot_range L st X Q WFS' CPS' qz INz) as KZ.
    pose proof (bslot_geo L st X ALO WFS' (qb_slot qz) KZ) as (Z0' & Z1' & ZAL & ZT & ZN & ZS & ZR).
    destruct (bslot_busy L st X Q CPS' qz INz) as (yz & Hyz & Syz & Cyz & Kyz).
    pose proof (HMSEP (qb_slot qz) KZ) as DHL.
    assert (NEz : qb_slot qz <> k24) by (intros E; apply NIB; rewrite <- E; apply in_map; exact INz).
    pose proof (slots_disjoint L K_BATCH_CLASS (qb_slot qz) k24 ltac:(lia) ltac:(lia) NEz ltac:(rewrite size_of_class_24; lia)) as DBL.
    rewrite size_of_class_24 in DBL.
    assert (INbl : In bl (a_qloc st ++ a_qglob st)) by (apply in_or_app; left; rewrite QL; apply in_or_app; right; left; reflexivity).
    pose proof (batches_bytes_In _ bl NF INbl) as [SZ1 _].
    assert (SZ2 : b_size bl <= a_qloc_bytes st).
    { rewrite NB1. apply Forall_app in NF. destruct NF as [NFl _]. exact (proj2 (batches_bytes_In _ bl NFl ltac:(rewrite QL; apply in_or_app; right; left; reflexivity))). }
    assert (LST : List.last (a_qloc st) dummy_batch = bl) by (rewrite QL; apply last_app1).
    rewrite QLST, !LST. fold qz. unfold fhm in *.
    split; [| split; [| split; [reflexivity| split; [reflexivity|]]]].
    + cbn [ek_pre]. unfold Q_CACHE, Q_BATCH, Q_BATCH_BYTES in *. rewrite CIN.
      split.
      { split; [rewrite QL, length_app; cbn; lia|]. split; [rewrite <- FULL; exact Z1|]. split; [lia|]. split; [lia|]. split; [exact Z0'|]. split; [exact Z1'|].
        split; [exact Z2|]. split; [rewrite length_map, qhdrs_length by exact Z5; apply Nat2Z.inj; rewrite <- Z4, FULL; reflexivity|]. apply ZR. exact ARNG. }
      split; [exact I32|]. split; [rewrite ?CIN in CR; exact CR|]. split; [exact CH|]. split; [exact LCH|].
      split; [split; [exact POS| exact cnt24_le16S]|]. split; [exact NTH|]. split; [lia|]. split; [exact STS|].
      split; [exact HBq|]. split; [exact JK|]. split; [lia|]. split; [exact B0|]. split; [exact B1|].
      split; [exact BT|]. split; [clear -ZT; lia|]. split; [generalize DBL; clear; unfold abatch_addr; intros; lia|].
      split; [generalize DHB; clear; intros; lia|]. split; [generalize DHL; clear; intros; lia|]. apply BR. exact ARNG.
    + cbn [ek_seps]. split; [exact DHB|]. split; [exact BN|]. split; [exact BSR|]. intros _. split; [exact DHL|]. split; [exact ZN| exact ZS].
    + split; [exact NK|]. split; [exact NB|]. split; [exact KK|]. split; [exact NIB|]. split; [exact JK|]. split; [exact FSH|]. split; [exact CIN|].
      split; [right; exists l, bl, ql, qz; repeat (split; [first [assumption| reflexivity]|]); exact NEz|].
      rewrite CIN. reflexivity.
Qed.
Lemma read_lastS : enq_is_app st = false ->
  let lst := qlast L (q_loc Q) in
  let bl := List.last (a_qloc st) dummy_batch in
  let hs := map (Z_to_bv 64) (qhdrs L (b_chunks bl) (qb_ks (List.last (q_loc Q) dummy_qb))) in
     (if match a_qloc st with [] => false | _ :: _ => true end
      then 0 < Z.of_nat (length (a_qloc st))
           /\ rw_cells bsegs m lst [C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 (b_size bl)); C8 (Z_to_bv 64 1021)]
           /\ 0x10007fff8000 <= lst /\ lst + 8192 <= ATOP /\ u64arr bsegs m (lst + 24) hs /\ length hs = 1021%nat /\ rng RNG lst 8192
           /\ 0 <= b_size bl < 2^64
      else Z.of_nat (length (a_qloc st)) = 0 /\ lst = 0)
  /\ (al_t L + 4096 <= lst \/ lst + 8192 <= al_t L \/ lst = 0) /\ (hm + 24 <= lst \/ lst + 8192 <= hm)
  /\ (al_nodes L + 1048576 <= lst \/ lst + 8192 <= al_nodes L) /\ (al_store L + 8388608 <= lst \/ lst + 8192 <= al_store L)
  /\ 0 <= lst < 2^64.
Proof using rc H L st X Q m RNG hm ALO ARNG AR AQ HM0 HMSEP. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @Q; @m; @RNG;
  @hm; @ALO; @ARNG; @AR; @AQ; @HM0; @HMSEP]).
  intros EA. cbv zeta.
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BS & _).
  pose proof AQ as AQ0. destruct AQ0 as (GC & [QC ABL] & GL & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  pose proof (ao_nodes L ALO) as ON. pose proof (ao_store L ALO) as OS. unfold aobj in ON, OS.
  pose proof EA as EA0. unfold enq_is_app in EA0.
  destruct (a_qloc st) as [|b0 bs0] eqn:QL0.
  - assert (QQ0 : q_loc Q = []) by (destruct (q_loc Q); [reflexivity| cbn in LN1; discriminate]).
    rewrite QQ0. cbn [qlast last qaddrs map length Z.of_nat]. unfold fhm in *.
    split; [split; reflexivity|]. generalize TL1 HM0 ON OS. clear. intros HA HB HC HD. pose proof (ablk_lin _ _ HB) as (HB1 & HB2 & HB3 & HB4). unfold sclr, iclr, KLS, AIMG_LO, AIMG_HI in *. lia.
  - rewrite <- QL0 in *.
    destruct (rev (a_qloc st)) as [|blr rl] eqn:RV; [exfalso; rewrite <- (rev_involutive (a_qloc st)), RV in QL0; discriminate|].
    assert (QL : a_qloc st = rev rl ++ [blr]) by (rewrite <- (rev_involutive (a_qloc st)), RV; reflexivity).
    destruct (Z.eqb_spec (b_count blr) Q_BATCH) as [FULL|]; [| discriminate]. clear EA0.
    set (l := rev rl) in *. set (bl := blr) in *.
    assert (LQ : (0 < length (q_loc Q))%nat) by (rewrite LN1, QL, length_app; cbn; lia).
    assert (QQ : q_loc Q = removelast (q_loc Q) ++ [List.last (q_loc Q) dummy_qb]).
    { apply app_removelast_last. destruct (q_loc Q); [cbn in LQ; lia| discriminate]. }
    set (ql := removelast (q_loc Q)) in *. set (qz := List.last (q_loc Q) dummy_qb) in *.
    assert (LNl : length ql = length l) by (rewrite QQ, QL, !length_app in LN1; cbn in LN1; lia).
    unfold abatches in ABL. rewrite QL, QQ in ABL. apply abatches_to_app in ABL; [| exact LNl]. destruct ABL as [ABl ABz].
    cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & Z2 & Z3 & Z4 & Z5 & Z6) _].
    assert (QLST : qlast L (q_loc Q) = abatch_addr L (qb_slot qz)) by (rewrite QQ; apply qlast_app1).
    assert (INz : In qz (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; rewrite QQ; apply in_or_app; right; left; reflexivity).
    pose proof (bslot_range L st X Q WFS' CPS' qz INz) as KZ.
    pose proof (bslot_geo L st X ALO WFS' (qb_slot qz) KZ) as (Z0' & Z1' & ZAL & ZT & ZN & ZS & ZR).
    destruct (bslot_busy L st X Q CPS' qz INz) as (yz & Hyz & Syz & Cyz & Kyz).
    pose proof (HMSEP (qb_slot qz) KZ) as DHL.
    assert (INbl : In bl (a_qloc st ++ a_qglob st)) by (apply in_or_app; left; rewrite QL; apply in_or_app; right; left; reflexivity).
    pose proof (batches_bytes_In _ bl NF INbl) as [SZ1 _].
    assert (SZ2 : b_size bl <= a_qloc_bytes st).
    { rewrite NB1. apply Forall_app in NF. destruct NF as [NFl _]. exact (proj2 (batches_bytes_In _ bl NFl ltac:(rewrite QL; apply in_or_app; right; left; reflexivity))). }
    assert (LST : List.last (a_qloc st) dummy_batch = bl) by (rewrite QL; apply last_app1).
    rewrite QLST, !LST. fold qz. unfold fhm, Q_CACHE, Q_BATCH, Q_BATCH_BYTES in *.
    split.
    + split; [rewrite QL, length_app; cbn; lia|]. split; [rewrite <- FULL; exact Z1|]. split; [exact Z0'|]. split; [exact Z1'|].
      split; [exact Z2|]. split; [rewrite length_map, qhdrs_length by exact Z5; apply Nat2Z.inj; rewrite <- Z4, FULL; reflexivity|].
      split; [apply ZR; exact ARNG| lia].
    + split; [clear -ZT; lia|]. split; [generalize DHL; clear; intros; lia|]. split; [exact ZN|]. split; [exact ZS| lia].
Qed.
Local Abbreviation qfirst_casesS := (C8_7_general.ASF_read.qfirst_casesS L).
Local Abbreviation qlast_casesS := (C8_7_general.ASF_read.qlast_casesS L).
Lemma read_dkS : forall (eb delta : Z) (ek : enq_kind),
  0 <= delta ->
  (eb = qlast L (q_loc Q) \/ exists kk, eb = abatch_addr L kk /\ 0 <= kk < ndist st K_BATCH_CLASS /\ ~ In kk (map qb_slot (q_loc Q ++ q_glob Q))) ->
  (Q_CACHE < a_qloc_bytes st + delta -> a_qglob_bytes st + (a_qloc_bytes st + delta) <= Q_MAX) ->
  ek_b ek (qlast L (q_loc Q)) = eb ->
  let g := g_of L st Q delta in
     dk_pre ek g RNG (al_t L) (qlast L (q_loc Q)) hm (a_qloc_bytes st + delta) m
  /\ dk_seps g L hm
  /\ g_lst g = qlast L (q_glob Q) /\ dk_glst g (qlast L (q_loc Q)) = (if Q_CACHE <? a_qloc_bytes st + delta then qlast L (q_glob Q) else qlast L (q_loc Q)).
Proof using rc H L st X Q m RNG hm ALO ARNG AR AQ HMSEP. ltac2:(PinC.pin_clear [@rc; @H; @L; @st; @X; @Q; @m; @RNG; @hm;
  @ALO; @ARNG; @AR; @AQ; @HMSEP]).
  intros eb delta ek D0 EB NOREC EKB g. subst g. unfold g_of. cbv beta iota zeta delta [dk_pre dk_seps g_drain g_full g_nb g_fst g_lst g_qb g_nx dk_glst].
  pose proof CPS' as CP0. destruct CP0 as (LN1 & LN2 & _ & _ & ND2 & BS & _).
  pose proof AQ as AQ0. destruct AQ0 as ([QK MX] & [QC ABL] & [GC ABG] & IA & _ & NUM). destruct NUM as (NB1 & NB2 & NF & NC & NM).
  apply Forall_app in NF. destruct NF as [NFl NFg].
  pose proof (batches_bytes_lb _ NFg) as GLB0. rewrite <- NB2 in GLB0.
  pose proof (alayout_t L ALO) as (TL1 & TL2 & TL3 & TL4).
  assert (AB64 : forall q, In q (q_loc Q ++ q_glob Q) -> 0 <= abatch_addr L (qb_slot q) < 2^64).
  { intros q Hq. pose proof (bslot_geo L st X ALO WFS' (qb_slot q) (bslot_range L st X Q WFS' CPS' q Hq)) as (B0 & B1 & _). atop_facts. lia. }
  assert (GF64 : 0 <= qfirst L (q_glob Q) < 2^64).
  { destruct (qfirst_casesS (q_glob Q)) as [-> |(q & Hq & ->)]; [lia| apply AB64; apply in_or_app; right; exact Hq]. }
  assert (GL64 : 0 <= qlast L (q_glob Q) < 2^64).
  { destruct (qlast_casesS (q_glob Q)) as [-> |(q & Hq & ->)]; [lia| apply AB64; apply in_or_app; right; exact Hq]. }
  assert (GFULL : a_qglob st <> [] ->
      0 < Z.of_nat (length (a_qglob st))
   /\ rw_cells bsegs m (qlast L (q_glob Q)) [C8 (Z_to_bv 64 0)]
   /\ 0x10007fff8000 <= qlast L (q_glob Q) /\ qlast L (q_glob Q) + 8192 <= ATOP
   /\ (al_t L + 4096 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_t L)
   /\ (hm + 24 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= hm)
   /\ (qlast L (q_loc Q) + 8192 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= qlast L (q_loc Q))
   /\ (eb + 8192 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= eb)
   /\ (al_nodes L + 1048576 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_nodes L)
   /\ (al_store L + 8388608 <= qlast L (q_glob Q) \/ qlast L (q_glob Q) + 8192 <= al_store L)
   /\ rng RNG (qlast L (q_glob Q)) 8192).
  { intros GNE.
    assert (QG : a_qglob st = removelast (a_qglob st) ++ [List.last (a_qglob st) dummy_batch]) by (apply app_removelast_last; exact GNE).
    assert (LQ : (0 < length (q_glob Q))%nat) by (rewrite LN2; destruct (a_qglob st); [congruence| cbn; lia]).
    assert (QQ : q_glob Q = removelast (q_glob Q) ++ [List.last (q_glob Q) dummy_qb]).
    { apply app_removelast_last. destruct (q_glob Q); [cbn in LQ; lia| discriminate]. }
    set (lg := removelast (a_qglob st)) in *. set (blg := List.last (a_qglob st) dummy_batch) in *.
    set (qg := removelast (q_glob Q)) in *. set (qgz := List.last (q_glob Q) dummy_qb) in *.
    assert (LNg : length qg = length lg) by (rewrite QQ, QG, !length_app in LN2; cbn in LN2; lia).
    unfold abatches in ABG. rewrite QG, QQ in ABG. apply abatches_to_app in ABG; [| exact LNg]. destruct ABG as [_ ABz].
    cbn [abatches_to qaddrs map hd] in ABz. destruct ABz as [(Z1 & _) _].
    assert (QLST : qlast L (q_glob Q) = abatch_addr L (qb_slot qgz)) by (rewrite QQ; apply qlast_app1). rewrite QLST.
    assert (INz : In qgz (q_loc Q ++ q_glob Q)) by (apply in_or_app; right; rewrite QQ; apply in_or_app; right; left; reflexivity).
    pose proof (bslot_range L st X Q WFS' CPS' qgz INz) as KZ.
    pose proof (bslot_geo L st X ALO WFS' (qb_slot qgz) KZ) as (B0 & B1 & BAL & BT & BN & BSR & BR).
    destruct (bslot_busy L st X Q CPS' qgz INz) as (yz & Hyz & Syz & Cyz & Kyz).
    pose proof (HMSEP (qb_slot qgz) KZ) as DH.
    assert (DL : qlast L (q_loc Q) + 8192 <= abatch_addr L (qb_slot qgz) \/ abatch_addr L (qb_slot qgz) + 8192 <= qlast L (q_loc Q)).
    { destruct (qlast_casesS (q_loc Q)) as [E0 |(q & Hq & Eq)]; [rewrite E0; left; lia| rewrite Eq].
      assert (INq : In q (q_loc Q ++ q_glob Q)) by (apply in_or_app; left; exact Hq).
      pose proof (bslot_range L st X Q WFS' CPS' q INq) as KQ.
      assert (NEq : qb_slot q <> qb_slot qgz).
      { apply in_split in Hq. destruct Hq as (qs1 & qs2 & EQl).
        apply (bslots_nodup_split L st X Q CPS' qs1 q (qs2 ++ qg) qgz []). rewrite EQl, QQ. rewrite <- ?app_assoc. cbn [app]. rewrite <- ?app_assoc. reflexivity. }
      pose proof (slots_disjoint L K_BATCH_CLASS (qb_slot q) (qb_slot qgz) ltac:(lia) ltac:(lia) NEq ltac:(rewrite size_of_class_24; lia)) as DD.
      rewrite size_of_class_24 in DD. unfold abatch_addr. exact DD. }
    assert (DE : eb + 8192 <= abatch_addr L (qb_slot qgz) \/ abatch_addr L (qb_slot qgz) + 8192 <= eb).
    { destruct EB as [-> |(kk & -> & KK & NIK)]; [exact DL|].
      assert (NEq : kk <> qb_slot qgz) by (intros ->; apply NIK; apply in_map; exact INz).
      pose proof (slots_disjoint L K_BATCH_CLASS kk (qb_slot qgz) ltac:(lia) ltac:(lia) NEq ltac:(rewrite size_of_class_24; lia)) as DD.
      rewrite size_of_class_24 in DD. unfold abatch_addr. exact DD. }
    split; [rewrite QG, length_app; cbn; lia|].
    split; [pose proof Z1 as Z1'; rw_split Z1' 1%nat ZN ZR; exact ZN|].
    split; [exact B0|]. split; [exact B1|]. split; [exact BT|]. split; [exact DH|]. split; [exact DL|]. split; [exact DE|].
    split; [exact BN|]. split; [exact BSR|]. apply BR. exact ARNG. }
  unfold Q_CACHE, Q_MAX, Q_BATCH_BYTES in *.
  split; [| split; [| split; [reflexivity| reflexivity]]].
  - split; [exact MX|]. split; [exact GC|].
    split; [lia|]. split; [lia|]. split; [exact GF64|]. split; [exact GL64|].
    destruct (Z.ltb_spec 1048576 (a_qloc_bytes st + delta)) as [LT|GE]; [| lia].
    split; [exact LT|]. split; [lia|].
    destruct (a_qglob st) as [|bg lg0] eqn:QG0.
    + split; [reflexivity|]. assert (QQ0 : q_glob Q = []) by (destruct (q_glob Q); [reflexivity| cbn in LN2; discriminate]). rewrite QQ0. reflexivity.
    + rewrite <- QG0 in *. destruct (GFULL ltac:(rewrite QG0; discriminate)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
      rewrite EKB. unfold fhm in *.
      split; [exact F1|]. split; [exact F2|]. split; [exact F3|]. split; [exact F4|]. split; [exact F5|]. split; [generalize F6; clear; intros; lia|].
      split; [exact F7|]. split; [exact F8|]. exact F11.
  - intros DR FU. destruct (a_qglob st) as [|bg lg0] eqn:QG0; [discriminate|]. rewrite <- QG0 in *.
    destruct (GFULL ltac:(rewrite QG0; discriminate)) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & F10 & F11).
    unfold fhm in *. split; [generalize F6; clear; intros; lia|]. split; [exact F9| exact F10].
Qed.
End VariantS.
End CANSEC1.
End ASF_read.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More P1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AsanS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_AsanUbsan.
Module F_irt.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import AFreeModelAnd4More.ShadowTac.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog.AsanS.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::=
  C8_Iface.Defaults_ShadowTac.acc_facts_default B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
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
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Abbreviation find_byte := _ZN11__sanitizer15internal_strchrEPKci_c.istrchr.find_byte.
Section CANSEC1.
Context {rc : runConstT}.
Definition istrlen_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (str : list byte) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (Z.of_nat (length str))) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom bsegs)
    /\ munch [] m m /\ wmono bsegs m m /\ mem_inv bsegs m.
Lemma lk_irt_strlen : OffsetPairAnd3More.CodeAt.code_ok bsegs (AsanS.s__ZN11__sanitizer15internal_strlenEPKc
  Rec_AsanUbsan.rec)
  P9CodeAnd13More.P1Code.istrlen_items.
Proof using . ltac2:(PinC.pin_clear []). apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma istrlen_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str rest : list byte),
  mem_inv bsegs m ->
  bytes_at bsegs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest) ->
  Forall (fun b : byte => bv_unsigned b <> 0%Z) str ->
  rng RNG (bv_unsigned a0) (Z.of_nat (length str) + 1) ->
  evtF bsegs RNG (istrlen_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a3 a4 a5 a6 a7 t3 t4 t5 t6 str m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer15internal_strlenEPKc) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []). exact (P1.Irt.istrlen_c_w bsegs Rec_AsanUbsan.rec lk_irt_strlen). Qed.
Definition istrchr_res (A : Z) (str : list byte) (c : Z) : Z :=
  match find_byte c str with Some i => (A + Z.of_nat i)%Z | None => 0%Z end.
Definition istrchr_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 : word) (A : Z) (str : list byte) (c : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists a1 a2 a3,
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (istrchr_res A str c)) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m (seg_rom bsegs)
    /\ munch [] m m /\ wmono bsegs m m /\ mem_inv bsegs m.
Lemma lk_irt_strchr : OffsetPairAnd3More.CodeAt.code_ok bsegs (AsanS.s__ZN11__sanitizer15internal_strchrEPKci
  Rec_AsanUbsan.rec)
  P9CodeAnd13More.P1Code.istrchr_items.
Proof using . ltac2:(PinC.pin_clear []). apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma istrchr_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (str rest : list byte) (c : Z),
  mem_inv bsegs m ->
  bytes_at bsegs m (bv_unsigned a0) (str ++ (Z_to_bv 8 0) :: rest) ->
  Forall (fun b : byte => bv_unsigned b <> 0%Z) str ->
  a1 = Z_to_bv 64 c -> (0 < c < 256)%Z ->
  rng RNG (bv_unsigned a0) (Z.of_nat (length str) + 1) ->
  evtF bsegs RNG (istrchr_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a4 a5 a6 a7 t3 t4 t5 t6 (bv_unsigned a0) str c m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s__ZN11__sanitizer15internal_strchrEPKci) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []). exact (P1.Irt.istrchr_c_w bsegs Rec_AsanUbsan.rec lk_irt_strchr). Qed.
Definition imemset_postZ (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (t0 t1 t2 a1 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m : word -> option byte) (D n : Z) : machine_state -> Prop :=
  fun ms' => exists a2 a3 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(D, D + n)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ u8arr bsegs m' D (repeat (Z_to_bv 8 (bv_unsigned a1)) (Z.to_nat n)).
Lemma lk_irt_memset : OffsetPairAnd3More.CodeAt.code_ok bsegs (AsanS.s___sanitizer_internal_memset Rec_AsanUbsan.rec)
  P9CodeAnd13More.P1Code.imemset_items.
Proof using . ltac2:(PinC.pin_clear []). apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma imemset_specZ : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (D n : Z) (junk : list byte),
  mem_inv bsegs m ->
  u8arr bsegs m D junk -> length junk = Z.to_nat n ->
  (1 <= n)%Z -> (0 <= D)%Z -> (D + n < 2^64)%Z -> Z.land n 15 <> 0%Z ->
  rng RNG D n ->
  evtF bsegs RNG (imemset_postZ ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc t0 t1 t2 a1 a4 a5 a6 a7 t3 t4 t5 t6 m D n)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 D) a1 (Z_to_bv 64 n) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s___sanitizer_internal_memset) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []). exact (P1.Irt.imemset_specZ_c_w bsegs Rec_AsanUbsan.rec lk_irt_memset). Qed.
End CANSEC1.
End F_irt.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_idioms_in H ::=
  SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap e ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::= MachineStepsAndNumberGoals.ZBridge.zs_wrap_land_in e H.
Module I_printf_lib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  Stdio_pureAndMM_syscalls.
Import StrFun Stdio_pureAndMM_syscalls.Stdio_pure.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg
  Stdio_kitAndRtCells.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AFreeModelAnd4More.ShadowTac.
Import C7_6_general.F_irt C8_7.F_irt C8_2.F_rip.
Local Abbreviation find_byte := _ZN11__sanitizer15internal_strchrEPKci_c.istrchr.find_byte.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= C8_1_general.F_adepot1.solve_load_of_F_adepot1.
Local Ltac solve_store ::= solve_store_guarded.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::=
  C8_Iface.Defaults_ShadowTac.acc_facts_default B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Import P5t_general.P5pc_2.
Section CANSEC5.
Context {rc : runConstT}.
Definition S_DIOUX : Z := 0x1d5bf.  Definition B_DIOUX : list byte := [Z_to_bv 8 100; Z_to_bv 8 105; Z_to_bv 8 111; Z_to_bv 8 117; Z_to_bv 8 120; Z_to_bv 8 88; Z_to_bv 8 110].
End CANSEC5.
Import C7_6_general.I_printf_lib.
Section CANSEC6.
Context {rc : runConstT}.
Lemma dioux_bytes : forall m, mem_inv bsegs m -> bytes_at bsegs m S_DIOUX (B_DIOUX ++ Z_to_bv 8 0 :: []). Proof using .
  ltac2:(PinC.pin_clear []). img_str S_DIOUX B_DIOUX. Qed.
End CANSEC6.
Section CANSEC7.
Context {rc : runConstT}.
Lemma dioux_noz : Forall (fun b : byte => bv_unsigned b <> 0%Z) B_DIOUX. Proof using . ltac2:(PinC.pin_clear []).
  noz_tac. Qed.
Definition fgvs_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 4) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 32, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).
Lemma fgvs_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (c : Z) (idx : nat) (LM : Z),
  mem_inv bsegs m -> stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 32)%Z ->
  find_byte c B_DIOUX = Some idx -> (0 < c < 256)%Z ->
  rw_cells bsegs m LM [C1 (Z_to_bv 8 0)] -> (bv_unsigned sp <= LM)%Z -> (LM < 2^64)%Z ->
  rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng RNG LM 1 ->
  evtF bsegs RNG (fgvs_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 c) (Z_to_bv 64 LM) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x53574) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until LM. intros MI ST LO HF CR LMC SEP LMH RSTK RI RLM.
  pose proof (munch_refl [(bv_unsigned sp + -32, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl bsegs m) as WM.
  assert (LO0 : (0 <= lo)%Z) by (destruct ST as [? _]; assumption).
  assert (RSTK' : rng RNG (bv_unsigned sp + -32) 32) by (eapply rng_sub'; [exact RSTK| lia]).
  carve_frame 32%nat ST.
  do 11 zstep. zstep.
  call istrchr_spec; [ eassumption | apply dioux_bytes; assumption | exact dioux_noz | reflexivity | exact CR
                     | rewrite unsigned_lit by lia; eapply rng_sub'; [exact RI | cbn; lia] | ].
  unfold istrchr_res. rewrite HF. rewrite unsigned_lit by (unfold S_DIOUX; lia).
  zstep. if_cases K1; zify_cond K1.
  { exfalso. apply find_byte_Some in HF. destruct HF as [HF _]. cbn in HF.
    change 18446744073709551615%Z with (Z.ones 64) in K1. rewrite Z.land_ones in K1 by lia. rewrite Z.mod_small in K1 by lia. lia. }
  clear K1. zstep. cbv beta. rewrite unsigned_lit8 by lia. zstep. zstep. zstep. if_cases K2; zify_cond K2. 2:{ exfalso. clear -K2. lia. }
  clear K2. zstep. if_cases K3; zify_cond K3. 2:{ exfalso. clear -K3. lia. }
  do 7 zstep.
  release_frame FR ST (bv_unsigned sp). finish.
Qed.
Definition printf_common_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 2320, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).
End CANSEC7.
End I_printf_lib.
Module F_memchr.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import STRW_memsetAndRunDraw.RunDraw.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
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
  C8_Iface.Defaults_ZBridge.zs_wrap_default e.
Local Ltac MachineStepsAndNumberGoals.ZBridge.zs_wrap_in e H ::=
  C8_Iface.Defaults_ZBridge.zs_wrap_in_default e H.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
End F_memchr.
Module I_strnlen.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import MachineStepsAndNumberGoals.ZBridge.
Import StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AFreeModelAnd4More.ShadowTac.
Import C8_2.F_rip C8_2.F_tryinit C8_7.F_memchr C8_7.I_printf_lib.
Import STRW_memsetAndRunDraw.RunDraw.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require UnwQShared.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope bv_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= acc_hint_shadow.
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.
Local Ltac solve_load ::= C8_1_general.F_adepot1.solve_load_of_F_adepot1.
Local Ltac solve_store ::= solve_store_guarded.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Notation rt_real_memchr m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception11real_memchrE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_memchr)]).
Notation rt_real_strnlen m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN14__interception12real_strnlenE [C8 (Z_to_bv 64
  Symbols.AsanUbsan.s_strnlen)]).
Section CANSEC1.
Context {rc : runConstT}.
Lemma __interceptor_memchr_code_AU : OffsetPairAnd3More.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s____interceptor_memchr
  (C78Code.__interceptor_memchr_items
  Symbols.AsanUbsan.s__ZN6__asan10AsanInitedEv Symbols.AsanUbsan.s__ZN6__asan18TryAsanInitFromRtlEv
  Symbols.AsanUbsan.s__ZN14__interception11real_memchrE 0xd16b8
  Symbols.AsanUbsan.s__ZN11__sanitizer15internal_memchrEPKvim
  Symbols.AsanUbsan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv 0xd16a8
  Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  Symbols.AsanUbsan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  Symbols.AsanUbsan.s___asan_region_is_poisoned Symbols.AsanUbsan.Sec.s_rodata_pacf8
  Symbols.AsanUbsan.s__ZN6__asan23IsInterceptorSuppressedEPKc
  Symbols.AsanUbsan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE 0x103f8
  Symbols.AsanUbsan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @R1; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1;
  @RMC; @BUF; @OK; @RNG; @sp; @RSTK; @RSL; @ISL]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma __interceptor_strnlen_code_AU : OffsetPairAnd3More.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s____interceptor_strnlen
  (C78Code.__interceptor_strnlen_items
  Symbols.AsanUbsan.s__ZN6__asan18TryAsanInitFromRtlEv Symbols.AsanUbsan.s__ZN14__interception12real_strnlenE 0xd16a8
  0xd16b8 Symbols.AsanUbsan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv
  Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  Symbols.AsanUbsan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
  Symbols.AsanUbsan.s___asan_region_is_poisoned Symbols.AsanUbsan.Sec.s_rodata_pbfc1
  Symbols.AsanUbsan.s__ZN6__asan23IsInterceptorSuppressedEPKc
  Symbols.AsanUbsan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
  Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE 0x103f8
  Symbols.AsanUbsan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @R1; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1;
  @RMC; @BUF; @OK; @RNG; @sp; @RSTK; @RSL; @ISL]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma _ZN6__asan10AsanInitedEv_code_AU : OffsetPairAnd3More.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s__ZN6__asan10AsanInitedEv
  (P3CodeAnd17More.UnwQSharedCode._ZN6__asan10AsanInitedEv_items
    Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @R1; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1;
  @RMC; @BUF; @OK; @RNG; @sp; @RSTK; @RSL; @ISL]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma strnlen_code_AU : OffsetPairAnd3More.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s_strnlen (C78Code.strnlen_items
  Symbols.AsanUbsan.s___interceptor_trampoline_memchr).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @R1; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1;
  @RMC; @BUF; @OK; @RNG; @sp; @RSTK; @RSL; @ISL]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma memchr_thunk_code_AU : OffsetPairAnd3More.CodeAt.code_ok bsegs
  Symbols.AsanUbsan.s___interceptor_trampoline_memchr
  (C78Code.memchr_thunk_items
  Symbols.AsanUbsan.s____interceptor_memchr).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @R1; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1;
  @RMC; @BUF; @OK; @RNG; @sp; @RSTK; @RSL; @ISL]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.
Local Ltac link_go t :=
  lazymatch goal with
  | |- let _ := _ in _ => let x := fresh "x" in intro x; link_go t
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | OffsetPairAnd3More.SymZb.zbundle _ => let F := fresh "F" in assert (F : P) by OffsetPairAnd3More.SymZb.zb_solve;
        link_fill constr:(t F)
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
          link_fill constr:(t F)
      | forall (_ : Z) (_ : Z), _ => let F := fresh "F" in assert (F : P) by exact no_image_asan;
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.
Import C78_general2.IsnPShared.
Section CANSEC1.
Context {rc : runConstT}.
Section MEMCHR.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (buf : list byte) (RLO RHI : Z).
  Notation S := (bv_unsigned a0).
  Notation cc := (bv_unsigned a1 mod 256)%Z.
  Notation n := (bv_unsigned a2).
  Notation N := (hitlen cc n buf).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis ST : stk bsegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2208)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis RMC : rt_real_memchr m.
  Hypothesis BUF : bytes_at bsegs m S buf.
  Hypothesis OK : memchr_ok S cc n buf.
  Hypothesis SEPB : (S + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= S)%Z.
  Hypothesis SPOS : (0 < S)%Z.
  Hypothesis APP : app_blk S (S + N).
  Hypothesis UNP : unpoisoned m S (S + N).
  Hypothesis NSZ : (N <= 2^40)%Z.
  Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
  Hypothesis WR1 : wr_at bsegs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RB : rng RNG S (Z.of_nat (length buf)).
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).
  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ KHIGH <= lo /\ bv_unsigned sp < 2^64 /\ 0 <= N /\ N <= 2^40 /\ 0 <= n < 2^64
     /\ 0 <= S /\ S + N + 8 <= KEND
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad S /\ shad (S + N - 1) + 1 <= shad RHI /\ shad RHI <= KHIGH
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + N + -1) 3 < 2^44
     /\ shad RLO mod 8 = 0 /\ shad RHI mod 8 = 0
     /\ RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0)%Z.
  Local Abbreviation hitlen_range := (C8_7_general.I_strnlen.hitlen_range a0 a1 a2 buf RLO RHI R1).
  Lemma BND_ok : BND.
  Proof using sp a0 a1 a2 m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1. ltac2:(PinC.pin_clear [@sp; @a0; @a1; @a2; @m;
    @lo; @buf; @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @F; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1;
    @RMC; @BUF; @OK; @RNG; @RSTK; @RSL; @ISL]).
    unfold BND. destruct ST as (L0 & _). destruct APP as [LES AS]. unfold KLOW, KHIGH, KEND in *.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    pose proof (bv_unsigned_in_range 64 a2) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in NR.
    pose proof hitlen_range as HR.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF.
    Z.div_mod_to_equations. lia.
  Qed.
  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.
End MEMCHR.
End CANSEC1.
Notation rt_isl m := (rw_cells bsegs m Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE_pf8 [C8 (Z_to_bv 64
  72340172838076673)]).
Section CANSEC2.
Context {rc : runConstT}.
Definition strnlen_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (S n : Z) (buf : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 (strnlen_res n buf)) a1 a2 a3 a4 a5 a6 a7
                 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 4384, bv_unsigned sp)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp) /\ bytes_at bsegs m' S buf.
Section STRNLEN.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (buf : list byte) (RLO RHI : Z).
  Notation S := (bv_unsigned a0).
  Notation n := (bv_unsigned a1).
  Notation N := (hitlen 0 n buf).
  Hypothesis MI : mem_inv bsegs m.
  Hypothesis ST : stk bsegs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 4384)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis RMC : rt_real_memchr m.
  Hypothesis RSL : rt_real_strnlen m.
  Hypothesis ISL : rt_isl m.
  Hypothesis BUF : bytes_at bsegs m S buf.
  Hypothesis OK : memchr_ok S 0 n buf.
  Hypothesis SEPB : (S + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= S)%Z.
  Hypothesis SPOS : (0 < S)%Z.
  Hypothesis APP : app_blk S (S + N).
  Hypothesis UNP : unpoisoned m S (S + N).
  Hypothesis NSZ : (N <= 2^40)%Z.
  Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
  Hypothesis WR1 : wr_at bsegs m (shad RLO) (shad RHI - shad RLO).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RB : rng RNG S (Z.of_nat (length buf)).
  Hypothesis RSH1 : rng RNG (shad RLO) (shad RHI - shad RLO).
  Local Abbreviation hitlen_range2 := (C8_7_general.I_strnlen_2.hitlen_range2 a0 a1 buf RLO RHI R1).
  Definition SBND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 4384 /\ KHIGH <= lo /\ bv_unsigned sp < 2^64 /\ 0 <= N /\ N <= 2^40 /\ 0 <= n < 2^64
     /\ 0 <= S /\ S + N + 8 <= KEND
     /\ 2147450880 <= shad RLO /\ shad RLO <= shad S /\ shad (S + N - 1) + 1 <= shad RHI /\ shad RHI <= KHIGH
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + N + -1) 3 < 2^44
     /\ shad RLO mod 8 = 0 /\ shad RHI mod 8 = 0
     /\ RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0)%Z.
  Lemma SBND_ok : SBND.
  Proof using sp a0 a1 m lo buf RLO RHI ST LO KLO SPOS APP NSZ R1. ltac2:(PinC.pin_clear [@sp; @a0; @a1; @m; @lo; @buf;
    @RLO; @RHI; @ST; @LO; @KLO; @SPOS; @APP; @NSZ; @R1; @F; @MI; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1; @RMC; @BUF;
    @OK; @RNG; @RSTK; @RSL; @ISL]).
    unfold SBND. destruct ST as (LOW & _). destruct APP as [LES AS]. unfold KLOW, KHIGH, KEND in *.
    pose proof (bv_unsigned_in_range 64 sp) as SPR. unfold bv_modulus in SPR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in SPR.
    pose proof (bv_unsigned_in_range 64 a1) as NR. unfold bv_modulus in NR. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in NR.
    pose proof hitlen_range2 as HR.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF.
    Z.div_mod_to_equations. lia.
  Qed.
  Ltac acc_facts B ::= pose proof SBND_ok as B; unfold SBND, KHIGH, KEND in B.
End STRNLEN.
Lemma strnlen_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (buf : list byte) (RLO RHI : Z),
  let S := bv_unsigned a0 in let n := bv_unsigned a1 in let N := hitlen 0 n buf in
  mem_inv bsegs m -> stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 4384)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_memchr m -> rt_real_strnlen m -> rt_isl m ->
  bytes_at bsegs m S buf -> memchr_ok S 0 n buf ->
  (S + Z.of_nat (length buf) <= lo \/ bv_unsigned sp <= S)%Z -> (0 < S)%Z ->
  app_blk S (S + N) -> unpoisoned m S (S + N) -> (N <= 2^40)%Z ->
  (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z ->
  wr_at bsegs m (shad RLO) (shad RHI - shad RLO) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG S (Z.of_nat (length buf)) -> rng RNG (shad RLO) (shad RHI - shad RLO) ->
  evtF bsegs RNG (strnlen_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc S n buf lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 Symbols.AsanUbsan.s____interceptor_strnlen) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear [@m; @F; @lo; @R1; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY; @UNP; @WR1;
  @RMC; @BUF; @OK; @RNG; @sp; @RSTK; @RSL; @ISL]).
  pose proof (@C78.IsnPShared.strnlen_i_spec _ bsegs
    Symbols.AsanUbsan.s____interceptor_memchr Symbols.AsanUbsan.s____interceptor_strnlen
    Symbols.AsanUbsan.s__ZN6__asan10AsanInitedEv Symbols.AsanUbsan.s_strnlen
    Symbols.AsanUbsan.s___interceptor_trampoline_memchr Symbols.AsanUbsan.s__ZN6__asan18TryAsanInitFromRtlEv
    Symbols.AsanUbsan.s__ZN14__interception11real_memchrE Symbols.AsanUbsan.s__ZN11__sanitizer15internal_memchrEPKvim
    Symbols.AsanUbsan.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv 0xd16a8
    Symbols.AsanUbsan.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    Symbols.AsanUbsan.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE
    Symbols.AsanUbsan.s___asan_region_is_poisoned Symbols.AsanUbsan.Sec.s_rodata_pacf8
    Symbols.AsanUbsan.s__ZN6__asan23IsInterceptorSuppressedEPKc
    Symbols.AsanUbsan.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv
    Symbols.AsanUbsan.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE 0x103f8
    Symbols.AsanUbsan.s__ZN6__asan18ReportGenericErrorEmmmmbmjb Symbols.AsanUbsan.Sec.s_rodata_pbfc1 0x103f8
    Symbols.AsanUbsan.s__ZN6__asanL11asan_initedE Symbols.AsanUbsan.s_memchr
    Symbols.AsanUbsan.s__ZN6__asan28asan_flags_dont_use_directlyE
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
    Symbols.AsanUbsan.s__ZN11__sanitizer21common_flags_dont_useE Symbols.AsanUbsan.s__ZN6__asanL16AsanInitInternalEv
    Symbols.AsanUbsan.Sec.s_text_p241b0 Symbols.AsanUbsan.s__ZN11__sanitizer11mem_is_zeroEPKcm 0x20aaf
    Symbols.AsanUbsan.Sec.s_rodata_p11872 Symbols.AsanUbsan.s__ZN11__sanitizer11CheckFailedEPKciS1_yy
    Symbols.AsanUbsan.Sec.s_rodata_p10eaa
    0x10388 0x10370 0x15a47 0x1780a 0x13868
      0x19036 Symbols.AsanUbsan.s__ZN14__interception12real_strnlenE
    (proj1 __interceptor_memchr_code_AU) (proj2 __interceptor_memchr_code_AU)
    (proj1 __interceptor_strnlen_code_AU) (proj2 __interceptor_strnlen_code_AU) (proj1 _ZN6__asan10AsanInitedEv_code_AU)
    (proj2 _ZN6__asan10AsanInitedEv_code_AU) (proj1 strnlen_code_AU) (proj2 strnlen_code_AU) (proj1
    memchr_thunk_code_AU) (proj2 memchr_thunk_code_AU)) as LT.
  link_fill LT.
Qed.
End CANSEC2.
End I_strnlen.
Module Strnlen_proof.
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow.
Import Shadow StepFAndExecF.StepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg.
Import BImg Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit.
Import Strnlen_iface_data.Strnlen_iface Strnlen_iface_general.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  AProtoAnd2More.
Import AProtoAnd2More.Strnlen_iface.
Import C8_7.I_strnlen.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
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
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Import C8_7_general.Strnlen_proof.
Section CANSEC1.
Context {rc : runConstT}.
Theorem strnlen_a_proof : strnlen_a_stmt.
Proof using . ltac2:(PinC.pin_clear []).
  unfold strnlen_a_stmt. intros RNG r. intros until lo.
  intros -> -> PPOS Hn BUF OK MI ST LO KLO SEPB ENV RC IR RL40 RI RSTK RB RR.
  pose proof (rclean_shclean _ _ RC) as (U & HULL & W & AB). unfold hull64 in HULL. unfold inreg in IR. unfold rrng in RR.
  pose proof (strnlen_rl_res n buf ltac:(lia)) as RLR.
  assert (RL0 : 0 <= strnlen_rl n buf).
  { unfold strnlen_rl. destruct (find_byte 0 (firstn (Z.to_nat n) buf)); lia. }
  destruct ENV as (G1 & G2 & G3 & G4 & G5 & G6 & G7 & G8 & G9 & G10 & G11 & G12 & G13 & G14).
  assert (UP : bv_unsigned (Z_to_bv 64 P) = P).
  { apply unsigned_lit. pose proof AB as [AB1 AB2]. unfold KLOW, KHIGH, KEND in AB2. lia. }
  assert (UN : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  unfold STRNLEN_I_DEPTH in LO.
  eapply evtF_mono.
  { eapply (strnlen_i_spec RNG ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 P) (Z_to_bv 64 n) a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11
              t3 t4 t5 t6 F fc m lo buf (r_rlo r) (r_rhi r)); rewrite ?UP, ?UN, ?hitlen0_strnlen_rl; try assumption; try lia.
    - eapply app_blk_sub; [exact AB | lia | lia | lia].
    - eapply unpoisoned_sub; [exact U | lia | lia]. }
  cbv beta. intros ms' PO. unfold strnlen_i_post in PO. unfold strnlen_a_post, STRNLEN_I_DEPTH. rewrite ?UP, ?UN in PO.
  destruct PO as (x5 & x6 & x7 & x11 & x12 & x13 & x14 & x15 & x16 & x17 & x28 & x29 & x30 & x31 & m' & -> & MU & WM & MI' & ST' & BUF').
  do 15 eexists. split; [reflexivity|]. split; [| repeat (split; [assumption|]); assumption].
  eapply munch_weaken; [| exact MU]. unfold sub_fp. cbn [outside]. intros. lia.
Qed.
End CANSEC1.
End Strnlen_proof.
Local Ltac MachineStepsAndNumberGoals.Step.transport_chunks segs m a bs ::= Tac.transport_chunks_of_tac segs m a bs.
Module F_printf_core_conv.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr
  SysStepAndMonadX
  ITree Nodes Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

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
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothStatementsAndOutput.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model
  Printf_piecesAnd4More.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Import WalkAndLiaTier0U.LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::=
  tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreCode PrintfCoreAsanEnv
  PrintfCoreKit
  SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Lemma printf_core_code_AU : OffsetPairAnd3More.CodeAt.code_ok bsegs Symbols.AsanUbsan.s_printf_core
  (PrintfCoreCode.printf_core_items got_ssp Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states
    Symbols.AsanUbsan.s_pop_arg (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp
    Symbols.AsanUbsan.Sec.s_rodata_p9cd (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z
    Symbols.AsanUbsan.s____errno_location (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z
    Symbols.AsanUbsan.s___interceptor_trampoline_strerror Symbols.AsanUbsan.s___interceptor_trampoline_strnlen
    (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z Symbols.AsanUbsan.s_xdigits
    Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
    Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local).
Proof using . apply OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.

Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation arg_ok_s_W := (C8_3.F_printf_core_common.arg_ok_s_W Fp B BS RNG q lo fmt AP slots).
  Local Notation pop_arg_callq := (C8_3.F_printf_core_common.pop_arg_callq RNG q gp tp lo fmt AP VA slots LO GLO QHI HAP
    HVA RG_stk RG_img RG_ap RG_va).
  Local Notation S_CONV := (C8_3.F_printf_core_common.S_CONV (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (C8_3.F_printf_core_common.S_CV_D (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (C8_3.F_printf_core_common.S_CV_U (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (C8_3.F_printf_core_common.S_CV_X (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (C8_3.F_printf_core_common.S_CV_S (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_FP := (C8_3.F_printf_core_common.S_CV_FP (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra
    q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Hypothesis HS_CV_D : S_CV_D.
  Hypothesis HS_CV_U : S_CV_U.
  Hypothesis HS_CV_X : S_CV_X.
  Hypothesis HS_CV_S : S_CV_S.
  Hypothesis HS_CV_FP : S_CV_FP.

  Lemma L_CONV : S_CONV.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR SFL RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e
    s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt HF LO GLO QHI HA SEP_F SEP_B HAP HVA VAHI RG_stk RG_img
    RG_ap RG_va RG_F RG_fmt HS_CV_D HS_CV_U HS_CV_X HS_CV_S HS_CV_FP. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB;
    @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @SFL; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e;
    @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO;
    @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @VAHI; @RG_stk; @RG_img; @RG_ap; @RG_va; @RG_F; @RG_fmt; @HS_CV_D;
    @HS_CV_U; @HS_CV_X; @HS_CV_S; @HS_CV_FP; @RC_stk; @RR_stk; @KH]).
    pose proof printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk5.PCore5.L_CONV_g bsegs St
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 St) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
      ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity) eq_refl
      ltac:(split; apply Z.leb_le; reflexivity) ssp_cells arg_ok args_ok fpcall_stmt ctx_all
      (fun A B => implAM_unr_l (A:=A) (B:=B)) (fun A => implAM_from_evt (A:=A)) Fp B BS RB SINK TOPOK OUT OUTFP SFR
      SFL RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt
      HF LO GLO HA SEP_F SEP_B HAP HVA VAHI RG_stk RG_img RG_F RG_fmt arg_ok_s_W pop_arg_callq
      ltac:(split; apply Z.leb_le; reflexivity) HS_CV_D HS_CV_U HS_CV_X HS_CV_S HS_CV_FP 224 200 9 0 152 200 9 0 208
      201 9 0 72 202 9 0 72 200 9 0 C8_3.F_printf_core_common.jt1_read_s C8_3.F_printf_core_common.jt1_read_d
      C8_3.F_printf_core_common.jt1_read_u C8_3.F_printf_core_common.jt1_read_x C8_3.F_printf_core_common.jt1_read_fp
      (fun _ _ _ H => H) (fun _ _ _ _ _ H => H) (fun _ _ _ H => H) (fun _ _ _ H => H) (fun _ _ _ H => H) eq_refl).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_conv.
Module F_printf_core_cvd.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreAsanEnv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (C8_3.F_printf_core_common.S_FMTU (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_D := (C8_3.F_printf_core_common.S_CV_D (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Hypothesis HS_FMTU : S_FMTU.

  Lemma L_CV_D : S_CV_D.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk HS_FMTU.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @rstk; @rfmt; @ra; @q; @gp;
    @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @HS_FMTU; @RC_stk;
    @RR_stk; @KH; @RG_img]).
    pose proof C8_7.F_printf_core_conv.printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_D_g bsegs St
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 St) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
      ltac:(split; apply Z.leb_le; reflexivity) eq_refl ltac:(split; apply Z.leb_le; reflexivity) ssp_cells args_ok
      fpcall_stmt ctx_all (fun A => implAM_from_evt (A:=A)) Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e
      s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F
      SEP_B HAP HVA RG_stk pfx_bytes HS_FMTU).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_cvd.
Module F_printf_core_cvfp.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2_facts.MonadF C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreAsanEnv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation fp_callq := (C8_3.F_printf_core_common.fp_callq (St:=St) Fp B BS RB SINK TOPOK OUTFP TOK RNG q gp tp m0
    lo canary AP VA LO GLO QHI TQ SEP_F SEP_B HAP KH RBI RG_stk RG_img RG_F RG_B RR_B ENV0 RC_B).
  Local Notation S_CV_FP := (C8_3.F_printf_core_common.S_CV_FP (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra
    q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Lemma L_CV_FP : S_CV_FP.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP TOK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI TQ HA SEP_F SEP_B HAP HVA BS0 KH RBI RG_stk RG_img
    RG_F RG_B RR_B ENV0 RC_B. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @TOK; @RNG;
    @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0;
    @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @TQ; @HA; @SEP_F; @SEP_B; @HAP; @HVA;
    @BS0; @KH; @RBI; @RG_stk; @RG_img; @RG_F; @RG_B; @RR_B; @ENV0; @RC_B; @RC_stk; @RR_stk]).
    pose proof C8_7.F_printf_core_conv.printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_FP_g bsegs St
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 St) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
      ltac:(split; apply Z.leb_le; reflexivity) eq_refl ssp_cells eq_refl args_ok fpcall_stmt ctx_all
      (fun A B => implAM_bind (A:=A) (B:=B)) (fun A B => implAM_unr_l (A:=A) (B:=B))
      (fun A B C => implAM_assoc (A:=A) (B:=B) (C:=C)) (fun A B => implAM_ret_l (A:=A) (B:=B))
      (fun A => implAM_from_evt (A:=A)) Fp B BS RB SINK TOPOK OUT OUTFP RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e
      s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO HA SEP_F SEP_B HAP HVA RG_stk fp_callq).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_cvfp.
Module F_printf_core_cvs.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface_general2And3More.C8_Iface_general2.Stdio_kit C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreAsanEnv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation strnlen_callq := (C8_3.F_printf_core_common.strnlen_callq Fp B BS RB HSTRN RNG q gp tp m0 lo AP VA LO
    GLO QHI SEP_F SEP_B HAP KH RBI RG_stk RG_img ENV0 RC_B).
  Local Notation S_TAIL := (C8_3.F_printf_core_common.S_TAIL (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_S := (C8_3.F_printf_core_common.S_CV_S (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Hypothesis HS_TAIL : S_TAIL.

  Lemma L_CV_S : S_CV_S.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR HSTRN RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e
    s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 KH RBI RG_stk
    RG_img ENV0 RC_B HS_TAIL. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @HSTRN;
    @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F;
    @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA;
    @BS0; @KH; @RBI; @RG_stk; @RG_img; @ENV0; @RC_B; @HS_TAIL; @RC_stk; @RR_stk]).
    pose proof C8_7.F_printf_core_conv.printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_S_g bsegs St
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 St) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
      ltac:(split; apply Z.leb_le; reflexivity) eq_refl ltac:(split; apply Z.leb_le; reflexivity) ssp_cells args_ok
      fpcall_stmt ctx_all (fun A B => implAM_unr_l (A:=A) (B:=B)) (fun A => implAM_from_evt (A:=A)) inreg_sub
      strnlen_rl_cstr Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e
      s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA BS0 RG_stk pfx_bytes
      strnlen_callq HS_TAIL).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_cvs.
Module F_printf_core_cvu.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreAsanEnv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FMTU := (C8_3.F_printf_core_common.S_FMTU (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_U := (C8_3.F_printf_core_common.S_CV_U (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Hypothesis HS_FMTU : S_FMTU.

  Lemma L_CV_U : S_CV_U.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk HS_FMTU.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @rstk; @rfmt; @ra; @q; @gp;
    @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @HS_FMTU; @RC_stk;
    @RR_stk; @KH; @RG_img]).
    pose proof C8_7.F_printf_core_conv.printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_U_g bsegs St
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 St) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
      ltac:(split; apply Z.leb_le; reflexivity) eq_refl ltac:(split; apply Z.leb_le; reflexivity) ssp_cells args_ok
      fpcall_stmt ctx_all (fun A => implAM_from_evt (A:=A)) Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e
      s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F
      SEP_B HAP HVA RG_stk pfx_bytes HS_FMTU).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_cvu.
Module F_printf_core_cvx.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreAsanEnv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_INTC := (C8_3.F_printf_core_common.S_INTC (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_XLOOP := (C8_3.F_printf_core_common.S_XLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_CV_X := (C8_3.F_printf_core_common.S_CV_X (St:=St) Fp B BS RB SINK TOPOK OUT OUTFP RNG rstk rfmt ra q
    gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Hypothesis HS_INTC : S_INTC.
  Hypothesis HS_XLOOP : S_XLOOP.

  Lemma L_CV_X : S_CV_X.
  Proof using St Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e
    s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F SEP_B HAP HVA RG_stk HS_INTC HS_XLOOP.
    ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB; @SINK; @TOPOK; @OUT; @OUTFP; @SFR; @RNG; @rstk; @rfmt; @ra; @q; @gp;
    @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A;
    @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @QHI; @HA; @SEP_F; @SEP_B; @HAP; @HVA; @RG_stk; @HS_INTC; @HS_XLOOP;
    @RC_stk; @RR_stk; @KH; @RG_img]).
    pose proof C8_7.F_printf_core_conv.printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_CV_X_g bsegs St
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 St) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP ltac:(split; apply Z.leb_le; reflexivity) ltac:(split; apply Z.leb_le; reflexivity)
      ltac:(split; apply Z.leb_le; reflexivity) eq_refl ltac:(split; apply Z.leb_le; reflexivity) ssp_cells args_ok
      fpcall_stmt ctx_all (fun A => implAM_from_evt (A:=A)) Fp B BS RB SINK TOPOK OUT OUTFP SFR RNG ra q gp tp s0e
      s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP VA slots nla nlt LO GLO QHI HA SEP_F
      SEP_B HAP HVA RG_stk pfx_bytes HS_INTC HS_XLOOP).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_cvx.
Module F_printf_core_dir.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreAsanEnv
  SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_FLAGS := (C8_3.F_printf_core_common.S_FLAGS Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_WIDTH := (C8_3.F_printf_core_common.S_WIDTH Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_PREC := (C8_3.F_printf_core_common.S_PREC Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_STATE := (C8_3.F_printf_core_common.S_STATE Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DIR := (C8_3.F_printf_core_common.S_DIR Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e
    s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Hypothesis HS_FLAGS : S_FLAGS.
  Hypothesis HS_WIDTH : S_WIDTH.
  Hypothesis HS_PREC : S_PREC.
  Hypothesis HS_STATE : S_STATE.

  Lemma L_DIR : S_DIR.
  Proof using Fp B BS RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A
    fmt AP VA slots nla nlt HF LO RG_stk RG_fmt HS_FLAGS HS_WIDTH HS_PREC HS_STATE. ltac2:(PinC.pin_clear [@Fp; @B; @BS;
    @RB; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e;
    @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @HF; @LO; @RG_stk; @RG_fmt; @HS_FLAGS;
    @HS_WIDTH; @HS_PREC; @HS_STATE; @RC_stk; @RR_stk; @KH; @RG_img; @GLO; @SINK]).
    pose proof C8_7.F_printf_core_conv.printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk2.PCore2.L_DIR_g bsegs unit
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 unit) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP eq_refl ctx_all Fp B BS RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e m0 lo canary
      A fmt AP VA slots nla nlt HF LO RG_stk RG_fmt HS_FLAGS HS_WIDTH HS_PREC HS_STATE).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_dir.
Module F_printf_core_dloop.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreAsanEnv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_DLOOP := (C8_3.F_printf_core_common.S_DLOOP RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Lemma L_DLOOP : S_DLOOP.
  Proof using RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP
    VA slots nla nlt LO GLO QHI RG_stk. ltac2:(PinC.pin_clear [@RB; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e;
    @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e; @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA;
    @slots; @nla; @nlt; @LO; @GLO; @QHI; @RG_stk; @RC_stk; @RR_stk; @KH; @RG_img; @SINK]).
    pose proof C8_7.F_printf_core_conv.printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk4AndPrintfCoreWalk2.PrintfCoreWalk4.PCore4.L_DLOOP_g bsegs unit
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 unit) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP ltac:(split; apply Z.leb_le; reflexivity) eq_refl ltac:(split; apply Z.leb_le; reflexivity) ctx_all
      RNG q gp tp lo LO GLO QHI RG_stk).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_dloop.
Module F_printf_core_end.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Arr ITree Nodes
  Decode.
Import Arr SysStepAndMonadX.SysStep RegsEquivAnd2More.Image MemAnd3More.FP ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim.
Import Prelim StdioAnd5More.Monad.
Import FmtFpAnd2More.SoftFloat FmtFpAnd2More.FmtFp.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
Import SFW1_lemmasAnd2More.SFW1_lemmas.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
Import BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import C8_Iface.Stdio_kit C8_2.Stdio_kitI.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  F_syscalls.
Import C8_2.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  StdioFiles.
Import C8_2.StdioFiles.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  MonadF.
Import C8_2.MonadF C8_2.MonadF2.
Import Stdio_kitAndRtCells.RtCells.
Import C8_Iface.RtCells.
Import AProtoAnd2More.Strnlen_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  F_fmt_fp_lib.
Import BothStatementsAndOutput.F_pop_arg.
Import C8_2.F_pop_arg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Printf_model.
Import Printf_model Printf_piecesAnd4More.Printf_mlib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require Import
  Printf_zfacts.
Import StwPShared_generalAndF_printf_iface_general.F_printf_iface_general.F_printf_iface
  BothStatementsAndOutput.F_printf_iface.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
  BImg.
Import C8_3.F_printf_core_common.
Import StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Open Scope bv_scope.
Set Warnings "-notation-for-abbreviation".
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac AFreeModelAnd4More.ShadowTac.acc_facts B
  ::= pose
  proof C8_2.I_fwrite.BND_ok as B; unfold C8_2.I_fwrite.BND,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KHIGH,
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA.Shadow.KEND in B.
Local Ltac MachineStepsAndNumberGoals.Step.addr_diff E A ::=
  C8_Iface_general.Defaults_Step.addr_diff_default E A.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require PrintfCoreAsanEnv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Section CANSEC1.
Context {rc : runConstT}.
Section PrintfCore.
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
  Hypothesis HA : (A + zlength fmt <= 843776)%Z.
  Hypothesis SEP_F : ((Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE <= Fp /\ Fp + 232 <=
    Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address) \/ (AP + 8 <= Fp /\ Fp + 232 <= VA))%Z.
  Hypothesis SEP_B : ((Symbols.AsanUbsan.s___abort_lock <= B /\ B + BS <= lo) \/ (AP + 8 <= B /\ B + BS <= VA))%Z.
  Hypothesis HAP : (q <= AP)%Z.
  Hypothesis HVA : (AP + 8 <= VA)%Z.
  Hypothesis A0 : (0 <= A)%Z.
  Hypothesis VAHI : (VA + 8 * zlength slots <= 2^64)%Z.
  Hypothesis BS0 : (0 <= BS)%Z.
  Hypothesis KH : (KHIGH <= lo)%Z.
  Hypothesis RSK : (r_lo rstk <= lo /\ q <= r_hi rstk)%Z.
  Hypothesis RFM : inreg rfmt A (zlength fmt).
  Hypothesis RPF : inreg rfmt Symbols.AsanUbsan.Sec.s_rodata_p9cd 9.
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

  Local Notation ctx_all := (C7_3_general.F_printf_core_common.ctx_all RB RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e
    s5e s6e
    s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_EXIT := (C8_3.F_printf_core_common.S_EXIT (St:=St) Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e
    s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).
  Local Notation S_END := (C8_3.F_printf_core_common.S_END (St:=St) Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e
    s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo canary A fmt AP VA slots nla nlt).

  Hypothesis HS_EXIT : S_EXIT.

  Lemma L_END : S_END.
  Proof using St Fp B BS RB SINK RNG rstk rfmt ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F fc0 m0 lo
    canary A fmt AP VA slots nla nlt LO GLO SEP_F HAP VAHI HS_EXIT. ltac2:(PinC.pin_clear [@St; @Fp; @B; @BS; @RB;
    @SINK; @RNG; @rstk; @rfmt; @ra; @q; @gp; @tp; @s0e; @s1e; @s2e; @s3e; @s4e; @s5e; @s6e; @s7e; @s8e; @s9e; @s10e;
    @s11e; @F; @fc0; @m0; @lo; @canary; @A; @fmt; @AP; @VA; @slots; @nla; @nlt; @LO; @GLO; @SEP_F; @HAP; @VAHI;
    @HS_EXIT; @RC_stk; @RR_stk; @KH; @RG_img]).
    pose proof C8_7.F_printf_core_conv.printf_core_code_AU as [ZCP ZOKP].
    exact (@SharedPrintfWalks_PrintfCoreWalk1AndPrintfCoreWalk5.PrintfCoreWalk1.PCore1.L_END_g bsegs St
      (PrintfCoreAsanEnv.asan_env bsegs 0xce000 St) 0x10000 0x67f000
      Symbols.AsanUbsan.s_printf_core got_ssp
      Symbols.AsanUbsan.s___fwritex Symbols.AsanUbsan.s_states Symbols.AsanUbsan.s_pop_arg
      (Symbols.AsanUbsan.Sec.s_rodata + 0x17e00)%Z Symbols.AsanUbsan.s_fmt_fp Symbols.AsanUbsan.Sec.s_rodata_p9cd
      (Symbols.AsanUbsan.Sec.s_rodata + 0x11c80)%Z Symbols.AsanUbsan.s____errno_location
      (Symbols.AsanUbsan.Sec.s_rodata + 0x116e8)%Z Symbols.AsanUbsan.s___interceptor_trampoline_strerror
      Symbols.AsanUbsan.s___interceptor_trampoline_strnlen (Symbols.AsanUbsan.Sec.s_rodata + 0x17ee0)%Z
      Symbols.AsanUbsan.s_xdigits Symbols.AsanUbsan.s___interceptor_trampoline_wctomb Symbols.AsanUbsan.s_pad
      Symbols.AsanUbsan.s___interceptor_trampoline_memset Symbols.AsanUbsan.s___stack_chk_fail_local ssp_guard
      Symbols.AsanUbsan.s__ZN6__asanL17kSuppressionTypesE Symbols.AsanUbsan.s___asan_shadow_memory_dynamic_address
      ZCP ZOKP ltac:(split; apply Z.leb_le; reflexivity) eq_refl ltac:(split; apply Z.leb_le; reflexivity) ssp_cells
      ctx_all Fp B BS SINK RNG ra q gp tp s0e s1e s2e s3e s4e s5e s6e s7e s8e s9e s10e s11e F m0 lo canary A fmt AP
      VA slots nla nlt LO GLO SEP_F HAP VAHI HS_EXIT).
  Qed.
End PrintfCore.
End CANSEC1.
End F_printf_core_end.
