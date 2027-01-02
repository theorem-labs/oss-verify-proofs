(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/: AD_target_run.v (release lines
   27-35, 86, 88-98, 104, 143-146, 148-152, 154-158, 160-161, 163-165, 167-173, 175-185, 187-190, 192-197, 199-208,
   210-211, 213-217, 219-265, 277-294, 296-328, 330-341, 344-387, 389-424, 426-438, 440-471, 473-624, 626-642, 644, 646,
   648-715, 717-719, 721-722, 724-727, 729-747, 749-755, 757-977, 980-1000; addresses written as Symbols names),
   AD_diag.v (release lines 50-53, 58-68, 70-84, 86-156, 159-163, 169-181, 183-255, 257-273, 275-288, 290-378, 380-431),
   AD_main_A.v (release lines 31-33, 38, 61-63, 65-69, 72-76, 78-85, 87-89, 91-92, 94-95, 97-109, 111-120, 122-133,
   136-150, 152-168, 170-176, 178-219, 221-233, 235-248, 250-301; addresses written as Symbols names), AD_main_B1.v
   (release lines 31-33, 38-39, 41-47, 49-61, 65, 92, 94-96, 107-109, 111, 113-117, 119, 121-122, 124-131, 133-139,
   141-146, 148-158, 160-169, 171-183, 185-224; addresses written as Symbols names), AD_main_B2.v (release lines 31-33,
   38-44, 46-58, 60-69, 73, 96, 98, 100, 102-104, 115-117, 120, 123, 128-332, 334-358; addresses written as Symbols
   names), AD_main_B3.v (release lines 31-33, 39-45, 47-53, 55-61, 65, 88, 90, 92-96, 107-109, 111-115, 118-132,
   134-150, 152-164, 166-343, 345-377, 379-383, 385-396; addresses written as Symbols names), AD_main_B4.v (release
   lines 32-34, 43, 66, 68, 70, 72-74, 85-87, 89-90, 93, 95-96, 99-105, 107-111, 113-263; addresses written as Symbols
   names), AD_main_C.v (release lines 31-33, 40-41, 43-51, 53-91, 93-112, 117, 140, 142, 144, 146-148, 163-165, 168,
   170-176, 178-189, 191-195, 197-201, 203-205, 207-213, 215-279, 281-370; addresses written as Symbols names),
   AD_main_D.v (release lines 31-33, 36-38, 42, 70-72, 90, 94-96, 98-100, 102-105, 107-109, 113-143, 146-187, 189-252;
   addresses written as Symbols names), PrimaryShadow0.v (release lines 14-36, 39, 41-86), RT_stubs.v (release lines
   20-21, 23-26, 28-29, 36-37, 48-63), F_ammap.v (release lines 21, 23, 26-32, 35-44, 46-47, 49-63, 65-79, 81-89,
   91-191; addresses written as Symbols names), F_aalloc2s.v (release lines 27-35, 89-94, 98-141, 143, 145-149, 159-166,
   168-175, 177-181, 187-190, 192-211, 213-579); in the 13 modules made from release files, these sentences that the
   release texts do not have: 65 Local redefinitions of lia, lia3, lia3_u, lia_tier0u, tlia and tlia_u that first run
   the hypothesis selection of ZArithSel (a Require of ZArithSel in all 13 modules); 37 Local redefinitions that set the
   tactic hooks addr_diff, is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store, mem_after_store_opt, step_core,
   transport_after_call, transport_chunks, zs_idioms, zs_idioms_in, zs_wrap and zs_wrap_in back to their release bodies,
   copied (renamed with _default) in the Defaults_ modules of ck/C8_1.v; 17 other Local redefinitions, of solve_load,
   transport_chunks, zify_convert_to_euclidean_division_equations_flag and zstep, each with the body that a release file
   gives that tactic (5 of them with names in the body written with a longer module path in front, for example
   solve_load_base as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base);
   2 release sentences in which asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only (all of
   them Local redefinitions); Proof using lines on 102 lemmas, each followed by ltac2:(PinC.pin_clear [...]), which
   clears from the proof's context the section variables that its list does not name, but not one that the goal depends
   on, nor a section Let whose hypotheses all stay; in 1 sentence besides the Local redefinitions, a name written with a
   longer module path in front (AF_atexit_proof.atexit_guard_proofA as C8_2.AF_atexit_proof.atexit_guard_proofA); in
   those modules, besides the Requires of ZArithSel, 273 Require, Import and Export sentences that the release texts do
   not have (100 Import sentences of modules of the merged ck/ files (for example Import C8_2.RtCells); 99 release
   sentences with some of their names only; 72 release sentences (whole, or with only some of their names) in which
   asan_ubsan_agrees_alloc_forced_only is written asan_agrees_alloc_forced_only; 1 release sentence (whole, or with only
   some of its names) in which asan_ubsan_agrees_alloc_forced_only.BothW is written asan_agrees_alloc_forced_only.AsanW;
   1 other (From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require Import
   ACanary APoisonR_iface)), in place of 84 of theirs; in the 13 modules made from release files, against the release
   texts, leaving out changes only of white space or of these kinds (Require, Import and Export sentences; numbers
   written as Symbols names; names written with a longer module path; module paths of
   asan_ubsan_agrees_alloc_forced_only written as paths of asan_agrees_alloc_forced_only; Proof using lines; pin_clear
   steps; and Local redefinitions of tactics): 17 new or changed proofs, in the modules AD_target_run, AD_main_A,
   AD_main_B1, AD_main_B2, AD_main_B3, AD_main_B4, AD_main_C and AD_main_D; besides the cited lines, the modules with
   cited lines copy word for word these lines of the same release files (each release line counted once): 75 lines of
   Require and Import sentences; 272 lines of Section, Variable, Variables, Hypothesis, Context and End sentences; 15
   lines of Let definitions; 13 lines of Unset sentences; 22 lines of Open Scope sentences; and 197 lines of Ltac
   definitions and Ltac redefinitions; outside the cited lines, the modules with cited lines hold 13 release lines whose
   only change is white space (line breaks or indentation), 38 whose only change, apart from white space, is that
   numbers are written as Symbols names, and 73 whose only change, apart from white space, is that module paths of
   asan_ubsan_agrees_alloc_forced_only are written as paths of asan_agrees_alloc_forced_only (71 lines of Require
   sentences and 2 lines of Ltac redefinitions). *)
(* Modified by Theorem Labs, 2026-12: 32 Local redefinitions of tactics from Stdlib's Zify and
   PreOmega and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before; 13 of them are in the modules
   made from release files (the release texts do not have them). *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C8_10.v, SHA-256
   b7d38a52fc7d8beb2a9507699a0a5cb5227ca09ea5bf359c0b74ae1d52abb307; items without data of ck/C8_10.v; names of files
   that are joined now. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_10_general.v,
   SHA-256 69aeec199783ef2e6859aa24c86e72334bdee3a65f3c75387ef4200186816dcb and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_3_general.v, SHA-256
   f1fa090f71be180c0d0b8db0875c3a7b0632d016d9ce88a9a40be18a0fcd890f; 2 modules of those files joined in this one; one
   lemma that nothing uses left out; loads and names of other files brought up to date; comments reworded. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/ck/C8_3_generalAndC8_10_general.v, SHA-256
   8eb622c7563b5db146a7e30d62d1fca7924b8c1f1eb284b7f54b8843c6bcb58c; with the module paths of this target. *)
(* 2 modules, each named after the file that it was; other files name them C8_3_generalAndC8_10_general.<module>:
   C8_3_general, C8_10_general. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool Strings.String.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.StackLayout LinuxProcessSem.Specs.
From Ltac2 Require Ltac2.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals WalkAndLiaTier0U LiaTuning ZifyLit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require C7_3_general C8_Iface_general2And3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.

Module C8_3_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C8_3 (AKit2). *)

Module AKit2.
Set Warnings "-require-in-module".
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu MachineStepsAndNumberGoals.Step.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Import C7_3_general.AKit2.
Ltac addr_diff_of_c8_3 E A :=
  lazymatch E with
  | Z.add ?X ?c1 =>
      lazymatch A with
      | Z.add X ?c2 => let c1 := zlit c1 in let c2 := zlit c2 in let k := eval vm_compute in (c1 - c2)%Z in addr_diff_guard k
      | X => let k := zlit c1 in addr_diff_guard k
      | _ => let e := zlit E in let a := zlit A in let k := eval vm_compute in (e - a)%Z in addr_diff_guard k
      end
  | _ =>
      lazymatch A with
      | Z.add E ?c2 => let c2 := zlit c2 in let k := eval vm_compute in (- c2)%Z in addr_diff_guard k
      | E => constr:(0%Z)
      | _ => let e := zlit E in let a := zlit A in let k := eval vm_compute in (e - a)%Z in addr_diff_guard k
      end
  end.
End AKit2.
End C8_3_general.

Module C8_10_general.
(* 1 module: definitions, lemmas and tactics that hold no data of the program, from C8_10 (F_aalloc2s). *)

Module F_aalloc2s.
Set Warnings "-require-in-module".
Local Ltac ZifyLit.zify_pre_extra ::= STRW_memsetAndRunDraw.RunDraw.atop_facts.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu asan_agrees_alloc_forced_only.Lib.LiaTuning STRW_memsetAndRunDraw.RunDraw
    WalkAndLiaTier0U.LiaTier0U.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Import ZArithSel.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
Local Ltac Stdlib.micromega.Lia.lia ::= C8_Iface_general2And3More.C7_10_general.F_aalloc2s.lia_of_F_aalloc2s.
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
Lemma land_lnot7_eq : forall n, 0 <= n -> Z.land n (Z.lnot 7) = n - n mod 8.
Proof using . ltac2:(PinC.pin_clear []).
  intros n Hn. rewrite <- Z.ldiff_land. change 7 with (Z.ones 3). rewrite Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia.
Qed.
End F_aalloc2s.
End C8_10_general.
