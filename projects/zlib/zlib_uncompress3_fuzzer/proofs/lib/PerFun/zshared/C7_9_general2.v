(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_printf_core.v (release lines 92-93,
   96-97, 100, 102, 106-108, 117, 120-131, 133, 135-143, 145-149, 151-158, 163, 298-495, 501-528, 530-546, 551-575,
   577-597), F_vfprintf_stdout.v (release lines 56-60, 62-76, 78-95, 102-111, 113-122, 124-130, 132-133, 147-157,
   159-183, 185-401, 405-412; addresses written as Symbols names), F_vfprintf_stderr.v (release lines 63-72, 74-80,
   83-105, 113-123, 125-148, 150-323; addresses written as Symbols names), F_sysconf30.v (its Ltac, Require, Import,
   Unset and Open Scope lines only), I_printf_common.v (release lines 43, 46-47, 53-55, 57-62, 64-73, 86-93, 127-171,
   174-176, 178-181, 183-203, 206-216, 218-241, 244-255, 257-258, 260-262, 264-308, 311-351, 358, 360-380, 383-425, 437,
   451-453, 455-468, 471-476, 478-489, 503-507, 509-512, 514-522, 524-540, 542-560, 562-596, 598-637, 639-681; addresses
   written as Symbols names), I_printf_formats.v (release lines 28, 30, 32, 41-44, 69-78, 80-89, 91-100, 102, 104-113,
   120-138, 140-145, 147-150; addresses written as Symbols names), I_printf_icpt.v (release lines 31, 35-47, 49-61,
   63-77, 101-112, 134, 136-172, 176-199, 202-203, 218-252, 256-267, 290-343, 347-357, 359-369, 371-388, 393-395),
   AD_emit.v (release lines 44, 46-48, 52-53, 55-66, 68-80, 82-175), AD_target_run.v (release lines 27-35, 86, 88-98,
   104, 143-146, 148-152, 154-158, 160-161, 163-165, 167-173, 175-185, 187-190, 192-197, 199-208, 210-211, 213-217,
   219-265, 277-294, 296-328, 330-341, 344-387, 389-424, 426-438, 440-471, 473-624, 626-642, 644, 646, 648-715, 717-719,
   721-722, 724-727, 729-747, 749-755, 757-977, 980-1000; addresses written as Symbols names), AD_diag.v (release lines
   50-53, 58-68, 70-84, 86-156, 159-163, 169-181, 183-255, 257-273, 275-288, 290-378, 380-431), AD_main_A.v (release
   lines 31-33, 38, 61-63, 65-69, 72-76, 78-85, 87-89, 91-92, 94-95, 97-109, 111-120, 122-133, 136-150, 152-168,
   170-176, 178-219, 221-233, 235-248, 250-301; addresses written as Symbols names); in the 11 modules made from release
   files, these sentences that the release texts do not have: 45 Local redefinitions of lia, lia3, lia3_u, lia_tier0u,
   tlia and tlia_u that first run the hypothesis selection of ZArithSel (a Require of ZArithSel in 10 of the 11
   modules); 17 Local redefinitions that set the tactic hooks acc_facts, addr_diff, transport_after_call, zs_idioms,
   zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_
   modules of ck/C7_1.v; 15 other Local redefinitions, of acc_facts, transport_chunks and
   zify_convert_to_euclidean_division_equations_flag, each with the body that a release file gives that tactic (4 of
   them with names in the body written with a longer module path in front, for example BND_ok as C7_2.I_fwrite.BND_ok);
   Proof using lines on 121 lemmas, 119 of them followed by ltac2:(PinC.pin_clear [...]), which clears from the proof's
   context the section variables that its list does not name, but not one that the goal depends on, nor a section Let
   whose hypotheses all stay; in 79 sentences besides the Local redefinitions, names written with a longer module path
   in front (for example F_printf_core_common.ctx_all as C7_3.F_printf_core_common.ctx_all); in those modules, besides
   the Requires of ZArithSel, 122 Require, Import and Export sentences that the release texts do not have (60 Import
   sentences of modules of the merged ck/ files (for example Import C7_2.Stdio_kit C7_2.Stdio_kitI); 56 release
   sentences with some of their names only; 1 Require of lib/Symbols.v; 5 others (for example Export
   C7_3.F_printf_core_common)), in place of 19 of theirs; in the 11 modules made from release files, against the release
   texts, leaving out changes only of white space or of these kinds (Require, Import and Export sentences; numbers
   written as Symbols names; names written with a longer module path; Proof using lines; pin_clear steps; and Local
   redefinitions of tactics): 20 new or changed proofs, in the modules F_vfprintf_stdout, F_vfprintf_stderr,
   I_printf_common, AD_target_run and AD_main_A; 7 new or changed lemma statements, in the module I_printf_common; 1
   other new or changed sentence, in the module I_printf_common; besides the cited lines, the modules with cited lines
   copy word for word these lines of the same release files (each release line counted once): 138 lines of Require and
   Import sentences; 256 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 10 lines of Let
   definitions; 11 lines of Set and Unset sentences; 18 lines of Open Scope sentences; 360 lines of Ltac definitions,
   Ltac redefinitions and Tactic Notations; and 1 line of Notations; outside the cited lines, the modules with cited
   lines hold 14 release lines whose only change is white space (line breaks or indentation), and 2 whose only change,
   apart from white space, is that numbers are written as Symbols names. *)
(* Modified by Theorem Labs, 2026-12: 28 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 12 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C7_9.v, SHA-256
   a81a2229ad0f11a250b53a219d2f161139aa340a2ba120c72e95b96c0b0f70bd; items without data of ck/C7_9.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C7_9_general2.v, SHA-256
   e7ae35f4fe6dc5b701fbbb8671ce8b7c5579c45f6f52c39df556f5d79ea0708e; with the module paths of this target. *)
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C7_9 (I_printf_formats). *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  MachineStepsAndNumberGoals MemAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  StepFAndExecF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C7_6_general C7_9_general.

Module I_printf_formats.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu AsanEmbed Shadow StepFAndExecF.ExecF RegsEquivAnd2More.Image
    MachineStepsAndNumberGoals.Step
  MemAnd3More.Mem C7_6_general.I_printf_lib C7_9_general.I_printf_common STRW_memsetAndRunDraw.RunDraw.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Definition zb8 (l : list Z) : list byte := map (Z_to_bv 8) l.
Ltac img_strz A B :=
  intros m MI; apply ro_bytes_at; [exact MI| unfold A; lia| unfold A, B, zb8; cbn; lia|];
  apply ro_bytes_b_sound; vm_compute; reflexivity.
Ltac norm_len CH :=
  unfold zb8, CH; repeat match goal with |- context [Z.of_nat (length ?l)] => let n := eval cbv in (Z.of_nat (length l)) in change (Z.of_nat (length l)) with n end.
Ltac pci A BY CH :=
  lazymatch goal with
  | |- _ = Z_to_bv 64 _ => eassumption
  | |- bytes_at _ _ _ _ => first [apply BY; assumption | eassumption]
  | |- Forall _ _ => first [assumption | unfold zb8, CH; cbn [map app]; noz_tac]
  | |- _ = zb8 _ ++ _ => unfold zb8, CH; cbn [map app]; reflexivity
  | |- shadow_bytes _ _ _ _ => norm_len CH; assumption
  | |- rng _ (shad _) _ => norm_len CH; assumption
  | |- intconv _ => unfold intconv; cbv; first [left; reflexivity | right; reflexivity]
  | |- sconv _ => unfold sconv; cbv; reflexivity
  | |- bv_unsigned _ = _ => cbv; reflexivity
  | |- _ <> [] => discriminate
  | |- rw_cells _ _ _ _ => eassumption
  | |- _ /\ _ => first [eassumption | norm_len CH; unfold A; lia]
  | |- _ => first [assumption | eassumption]
  end.
Ltac pc_inst_with printf_common_int1 A BY CH PRE :=
  intros; eapply printf_common_int1 with (pre := zb8 PRE); pci A BY CH.
Ltac pcs_inst_with printf_common_str1 A BY CH PRE :=
  intros; eapply printf_common_str1 with (pre := zb8 PRE); pci A BY CH.
End I_printf_formats.
