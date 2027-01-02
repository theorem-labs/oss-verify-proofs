(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: what only the ck/ copies use, with its sections, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/CkA/: AdlAGlue.v (release lines 13-14, 16-22,
   25-32, 34-43, 45-54, 59-60, 63-64, 66-67, 69-70, 72-73, 75-79, 81-84, 86-87, 90-96, 98-104, 129-130, 132-134,
   136-137, 139-140, 142-143, 145-170, 172-176, 179-180, 182-186, 188, 190-191, 193-198, 200-201, 203-205, 207-213,
   215-216, 218-219, 221-223, 225-235, 237-242, 244-248), CrcAGlue.v (release lines 14-15, 17-18, 23-24, 26-27, 29-30,
   32-33, 43-44, 52-56, 58-59, 61-68, 70-74, 84-91, 93-94, 97-103, 105-108, 110-116, 118-124, 189-198, 206-215, 217-226,
   281, 283-284, 286-287, 308-312, 424-425, 427-437, 439-444, 450-458, 460-461, 463-464, 466-471), CrcAMirror.v (release
   lines 13, 15-22, 24, 26-32, 34-35, 37-39, 41-48, 51-54, 56-60, 62-67, 69-79, 81-85, 88-95, 97-106, 108-121, 123-124,
   126-127, 129-137, 142-143, 145-146, 148-149, 151-152, 154-161, 163, 165-166, 168-169, 172, 174-175, 177, 179,
   185-186, 188-189, 191-196, 198-202, 204-214, 216-217, 219-223, 226-229, 231-234, 245-246, 248-249, 251-262, 269-270,
   272-273, 275-276, 278-279, 281-282, 284-286, 289-296, 298-312), CrcATac.v (release lines 44-47), FuzzAGlue.v (release
   lines 11-12, 14-16, 18-19, 21-22, 24-27, 29-30, 32-33, 35-41, 43-51, 53-54, 56-62, 64-65, 67-68, 70-71, 73-76, 78-81,
   83-88); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Common/: WStr.v (release lines 49-55,
   57-65, 67-75, 77-81); projects/zlib/checksum_fuzzer/proofs/lib/zshared/: MemchrPShared.v (not in the release; that
   file was made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_memchr.v (lines
   16-333) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module leaves out 12 sentences of MemchrPShared.v
   (memchr_zimg and memchr_c_w and their proofs) and 2 of its Require or Import sentences), IsnPShared.v, sha256
   b96cedc99dc8391f8b5f10d04fb9be849e8107fc61f0ef1ad1f678e1adba3d67 (not in the release; in iprem, unland, BND_ok, LE,
   LC, SBND_ok, SE, SC, SJ and strnlen_i_body, a goal of numerals alone is closed by a boolean computation, zg5, not
   lia, as in that version; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: I_strnlen.v (lines 17-620) and
   RtCells.v (lines 21-23, 25-27) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this module leaves out 1 Require or
   Import sentence of IsnPShared.v), PopPShared.v, sha256
   9c920dfd1b64bf1cfec921f22868f8b8fffbb35dff926c19d06e15a594c7803f (not in the release; that file was made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/: F_apopulate.v (lines 20-1152), ARep.v
   (lines 63-66, 228-229), F_apoison.v (lines 20-28, 42-49, 133-145), F_ammap.v (lines 26-44, 91-108), F_aensure.v
   (lines 71-79, 81-82, 103-122, 127-157), ARepFrame.v (lines 163-164, 177-178, 191-192, 203-205, 258-259, 446-447,
   455), ARepKit.v (lines 81-82) and F_aalloc3.v (lines 25-43) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; this
   module has, more than PopPShared.v, 4 Local redefinitions that set the tactic hooks zs_idioms, zs_idioms_in, zs_wrap
   and zs_wrap_in back to their release bodies, copied (renamed with _default) in the Defaults_ modules of ck/C78.v;
   this module has 4 Require or Import sentences in place of 2 of PopPShared.v's); in a module SymLia, a copy of
   projects/zlib/checksum_fuzzer/proofs/lib/zshared/SymLia.v, sha256
   dc3408c8f9cef8c1ae10fc953cdd917ead885f77dbca163f98430cd4a99fc7ab (not in the release; that file holds LiaTuning's
   relevance pruning zify_prune_relevant without its guard, so that section hypotheses are pruned as local ones are, and
   was made from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/LiaTuning.v (lines 471-490:
   rv4_ids, with its guard false and its result split into local and section hypotheses, as zs_ids; line 492: rv_prune0,
   as zs_prune, which clears the section hypotheses that it selects too, and only the local ones when clearing them all
   fails; line 493: zify_prune_relevant, as zify_prune_relevant_s) at theorem-labs/oss-verify-proofs@07c9dc0b0c67; apart
   from leaving out SymLia.v's licence and Modified-by comments (its lines 1-7), this module differs from SymLia.v in
   two lines: its Set Default Proof Mode line has #[global], as LiaTuning.v line 9 has, where SymLia.v has #[export],
   and its first comment line calls it SymLia, not SymLia.v); the modules Defaults_Step and Defaults_ZBridge hold copies
   of the release bodies of tactic hooks, each renamed with _default, from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/Step.v (lines 251-257, 620-635, 637-661,
   663-667, 768-790) and projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Lib/ZBridge.v (lines
   313-328), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; each of these modules also has a Require of ZArithSel and a
   Require Import of the file it copies from; in the 6 modules made from release files, these sentences that the release
   texts do not have: 8 Local redefinitions of lia, lia3 and tlia that first run the hypothesis selection of ZArithSel
   (a Require of ZArithSel in all 6 modules); 12 Local redefinitions that set lia,
   zify_internal_to_euclidean_division_equations and zify_pre_hook to bodies that the standard library gives them; 7
   Local redefinitions that set the tactic hooks is_concrete_map, map_cbv_get, map_cbv_set, mem_after_store,
   mem_after_store_opt, step_core and transport_chunks back to their release bodies, copied (renamed with _default) in
   the Defaults_ modules of ck/C78.v; 2 other Local redefinitions, of solve_load and zstep, each with the body that a
   release file gives that tactic, but with names in each body written with a longer module path in front (for example
   solve_load_base as OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Step.solve_load_base);
   in those modules, besides the Requires of ZArithSel, 2 Require, Import and Export sentences that the release texts do
   not have (2 Import sentences of modules of the merged ck/ files (for example Import C78.CrcAGlue)), in place of 2 of
   theirs; besides the cited lines, the modules with cited lines copy word for word these lines of the same release
   files (each release line counted once): 69 lines of Require and Import sentences; 10 lines of Set and Unset
   sentences; 11 lines of Open Scope sentences; and 31 lines of Ltac definitions and Ltac redefinitions; outside the
   cited lines, the modules with cited lines hold 14 release lines whose only change is white space (line breaks or
   indentation). *)
(* Modified by Theorem Labs, 2026-12: 21 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before; 1 of them is in each of the modules MemchrPShared, IsnPShared and
   PopPShared; 1 of them is in a module made from release files (the release text does not have it); the
   module MemchrPShared leaves out 13 of the 14 Local redefinitions that this change adds to
   zshared/MemchrPShared.v (this file has the same 13 at its top level, before that module). *)
(* Modified by Theorem Labs, 2026-12: loads ck/CellLia.v; the disjointness goals of pop_map_spec use lia_d1 of that
   file, which first gives lia at most one "or" hypothesis, after its d1_flat has split the "and" hypotheses. *)
(* Modified by Theorem Labs, 2026-12: the local redefinition of Step.slia runs its body directly, without gdisp, as the
   body does more than lia; the module SymLia, its Import and the local redefinition of zify_prune_relevant that used it
   are removed, as no lia runs them now; 2 comments are removed. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are
   broken. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/ck/C78.v, SHA-256
   421ccacc85a2fee66c10334d9805fb367fb471cd4d49eb43edfdde4708f2242e; items without data of ck/C78.v; a name that holds
   an address says this target's symbol and offset; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C78_general2.v,
   SHA-256 8d51d0d9e3e3334bda4117214c03419c242295bf7ee1756f8a823eb84e2cc464; with the module paths of this target. *)
(* 3 modules: definitions, lemmas and tactics that hold no data of the program, from C78 (IsnPShared, IsnPShared_2,
   IsnPShared_3). *)
From Ltac2 Require Ltac2.
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require StrFun
  STRW_memsetAndRunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require WalkAndLiaTier0U
  LiaTuning StoreFast ZifyLit.

Module IsnPShared.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StrFun Shadow asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Definition hitlen (c n : Z) (buf : list byte) : Z :=
  match find_byte c (firstn (Z.to_nat n) buf) with Some j => Z.of_nat j + 1 | None => n end.
Local Open Scope Z_scope.
Section MEMCHR.
Local Open Scope Z_scope.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (buf :
  list byte) (RLO RHI : Z).
Local Notation S := (bv_unsigned a0).
Local Notation cc := (bv_unsigned a1 mod 256)%Z.
Local Notation n := (bv_unsigned a2).
Local Notation N := (hitlen cc n buf).
Local Open Scope Z_scope.
Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
Local Open Scope Z_scope.
Lemma hitlen_range : (0 <= N <= n)%Z.
  Proof using a0 a1 a2 buf RLO RHI R1. ltac2:(PinC.pin_clear [@a0; @a1; @a2; @buf; @RLO; @RHI; @R1; @segs; @m; @za_mi;
    @za_si;
  @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr;
  @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY;
  @UNP; @WR1; @RMC; @BUF; @RNG; @sp; @RSTK; @RSL; @ISL]).
    unfold hitlen. pose proof (bv_unsigned_in_range 64 a2) as R. unfold bv_modulus in R.
    destruct (find_byte cc (firstn (Z.to_nat n) buf)) as [j|] eqn:E; [|lia].
    apply find_byte_Some in E. destruct E as [E _]. rewrite firstn_length in E. lia.
  Qed.
End MEMCHR.
Local Open Scope Z_scope.
Ltac inv_open H := destruct H as (FR1 & ST1 & STM1 & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1 & UNP1 & WR11 & BUF1).
End IsnPShared.

Module IsnPShared_2.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StrFun Shadow asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Import IsnPShared.
Local Open Scope Z_scope.
Section STRNLEN.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (buf :
  list byte) (RLO RHI : Z).
Local Notation S := (bv_unsigned a0).
Local Notation n := (bv_unsigned a1).
Local Notation N := (hitlen 0 n buf).
Local Notation L0 := (strnlen_res n buf).
Local Open Scope Z_scope.
Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
Local Open Scope Z_scope.
Lemma hitlen_range2 : (0 <= N <= n)%Z.
  Proof using a0 a1 buf RLO RHI R1. ltac2:(PinC.pin_clear [@a0; @a1; @buf; @RLO; @RHI; @R1; @segs; @m; @za_mi; @za_si;
    @za_inited;
  @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr;
  @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY;
  @UNP; @WR1; @RMC; @BUF; @RNG; @sp; @RSTK; @RSL; @ISL]).
    unfold hitlen. pose proof (bv_unsigned_in_range 64 a1) as R. unfold bv_modulus in R.
    destruct (find_byte 0 (firstn (Z.to_nat n) buf)) as [j|] eqn:E; [|lia].
    apply find_byte_Some in E. destruct E as [E _]. rewrite firstn_length in E. lia.
  Qed.
Local Open Scope Z_scope.
Lemma hitlen_strnlen : N = Z.min (L0 + 1) n.
  Proof using a0 a1 buf RLO RHI R1. ltac2:(PinC.pin_clear [@a0; @a1; @buf; @RLO; @RHI; @R1; @segs; @m; @za_mi; @za_si;
    @za_inited;
  @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr;
  @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY;
  @UNP; @WR1; @RMC; @BUF; @RNG; @sp; @RSTK; @RSL; @ISL]).
    unfold hitlen, strnlen_res. pose proof (bv_unsigned_in_range 64 a1) as R. unfold bv_modulus in R.
    destruct (find_byte 0 (firstn (Z.to_nat n) buf)) as [j|] eqn:E; [|lia].
    apply find_byte_Some in E. destruct E as [E _]. rewrite firstn_length in E. lia.
  Qed.
End STRNLEN.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Ltac sinv_open H := destruct H as (FR1 & ST1 & STM1 & MU1 & WM1 & MI1 & GOT1 & SHB1 & LAY1 & UNP1 & WR11 & BUF1).
End IsnPShared_2.

Module IsnPShared_3.
Set Warnings "-require-in-module".
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool
  LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr
  LinuxProcessSemantics.Riscv.Decode LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem
  LinuxProcessSemantics.Riscv.Fpu StrFun Shadow asan_agrees_alloc_forced_only.Lib.LiaTuning
  asan_agrees_alloc_forced_only.Lib.StoreFast STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Import Stdlib.Lists.List.ListNotations.
Local Open Scope bv_scope.
Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Import IsnPShared.
Local Open Scope Z_scope.
Section STRNLEN.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Open Scope Z_scope.
Variables (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word) (buf :
  list byte) (RLO RHI : Z).
Local Notation S := (bv_unsigned a0).
Local Notation n := (bv_unsigned a1).
Local Notation N := (hitlen 0 n buf).
Local Notation L0 := (strnlen_res n buf).
Local Open Scope Z_scope.
Hypothesis SPOS : (0 < S)%Z.
Local Open Scope Z_scope.
Hypothesis R1 : (RLO <= S /\ S + N <= RHI /\ RLO mod 64 = 0 /\ RHI mod 64 = 0 /\ 0 <= RLO /\ RHI <= KEND)%Z.
Local Abbreviation hitlen_strnlen := (IsnPShared_2.hitlen_strnlen a0 a1 buf RLO RHI R1).
Local Open Scope Z_scope.
Lemma L0_range : (0 <= L0 <= n)%Z /\ N = Z.min (L0 + 1) n.
  Proof using a0 a1 buf RLO RHI SPOS R1. ltac2:(PinC.pin_clear [@a0; @a1; @buf; @RLO; @RHI; @SPOS; @R1; @segs; @m;
    @za_mi; @za_si;
  @za_inited; @za_strnlen; @za_mth; @s__ZN6__asan18TryAsanInitFromRtlEv_mi; @d_64_mi;
  @s__ZN11__sanitizer15internal_memchrEPKvim_mi; @c_340_mi; @d_348_mi;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj_mi;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE_mi;
  @s___asan_region_is_poisoned_mi; @d_512_mi; @s__ZN6__asan23IsInterceptorSuppressedEPKc_mi; @c_536_mi; @c_632_mi;
  @d_664_mi; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb_mi; @d_460_si; @d_604_si; @d_0_inited; @s_memchr;
    @s__ZN6__asan28asan_flags_dont_use_directlyE;
  @s___asan_shadow_memory_dynamic_address; @s__ZN11__sanitizer21common_flags_dont_useE; @c_128_tri; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA_mi; @ZOK_mi; @ZCA_si; @ZOK_si; @ZCA_inited;
  @ZOK_inited; @ZCA_strnlen; @ZOK_strnlen; @ZCA_mth; @ZOK_mth; @ZRO_d_664_mi; @ZRO_d_604_si; @ZCA_memchr;
  @ZOK_memchr; @ZCA_tri; @ZOK_tri; @ZCA_rip; @ZOK_rip; @OK; @LO; @KLO; @MI; @ST; @SEPB; @GOT; @SHB; @INI; @LAY;
  @UNP; @WR1; @RMC; @BUF; @RNG; @sp; @RSTK; @RSL; @ISL]).
    pose proof hitlen_strnlen as HS. unfold strnlen_res in *. pose proof (bv_unsigned_in_range 64 a1) as R. unfold bv_modulus in R.
    destruct (find_byte 0 (firstn (Z.to_nat n) buf)) as [j|] eqn:E; [|lia].
    apply find_byte_Some in E. destruct E as [E _]. rewrite firstn_length in E. lia.
  Qed.
End STRNLEN.
End IsnPShared_3.
