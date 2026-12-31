(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: memcpy_i_spec of I_memcpy.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 28 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_memcpy.v (lines 20-386: its
   definitions, tactics and lemmas, memcpy_i_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-28: rt_got,
   rt_got_ric, rt_shbase, rt_inited, rt_layout, rt_real_mem), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; no address
   written out (the image's address range as section variables img_lo and img_hi, with the fact ZIMG that the image lies
   below ASan's low shadow; the callees' data addresses as section variables (d_808_rip, d_288_m2s_rip, d_156_miz_rip,
   d_160_miz_rip)); lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions after its
   Requires); tlia likewise; Proof using lines that clear unused section variables on 12 section lemmas; closing
   theorem memcpy_c_w (the contract over the family's symbol record); in BND_ok, LWS, LW, LRS and LR, a goal of numerals
   alone is closed by a boolean computation (zg5), not lia (its proof changed). *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* ImcPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypotheses
   hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import StepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1 SymData SymCall SymRet SymZc SymZb SymAcc SymStore SymShadow.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1 SymData SymCall SymRet SymZc SymZb SymAcc SymStore SymShadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require MemcpyShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require M2sPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require MizPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require RipPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require Import AsanS.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require ___interceptor_memcpy_c.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= mem_after_store_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::= tlia_u.
Local Ltac OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::= lia3_u.
Import ListNotations.
Open Scope bv_scope.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac LiaTier0U.lia_tier0u ::= gdisp ltac:(lia_tier0u_body).
Local Ltac LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_u_body).
Local Ltac LiaTier0U.lia3_u ::= gdisp ltac:(lia3_u_body).
(* A goal with no evar and no variable is closed by a boolean computation over its numerals (Z.leb, Z.ltb, Z.eqb),
   not by lia; any other goal goes to lia. *)
Local Ltac zg5_go :=
  lazymatch goal with
  | |- _ /\ _ => split; zg5_go
  | |- (_ <= _)%Z => apply (proj1 (Z.leb_le _ _)); reflexivity
  | |- (_ < _)%Z => apply (proj1 (Z.ltb_lt _ _)); reflexivity
  | |- ~ (@eq Z _ _) => apply (proj1 (Z.eqb_neq _ _)); reflexivity
  end.
Local Ltac zg5 :=
  lazymatch goal with |- ?g =>
    tryif (assert_fails (idtac; has_evar g); assert_fails (idtac; match g with context [?x] => is_var x end))
    then zg5_go else lia
  end.

Definition __interceptor_memcpy_items (d_52 d_116 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628 s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660 s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z) : list item := [IW 0x81010113; IW 0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
   IW 0x7b513c23; IW 0x7b613823; IW 0x7b713423; IW 0x7b813023; IW 0x7f010413; IW 0xf8010113; IA 13 d_52;
   IL (load_word 3 13 13) d_52 4; IW 0x0006c683; IW 0x0e068a63; IW 0x80040a93; IW 0xf98a8a93; IW 0x00c589b3;
   IW 0x00c50a33; IW 0x00b50663; IW 0x0145f463; IW 0x1b356e63; IW 0xfff5c693; IW 0x26c6e863; IW 0xfbf60b13;
   IW 0xfbf00693; IW 0x2f66f663; IA 13 d_116; IL (load_word 3 13 13) d_116 4; IW 0x0006b703; IW 0xfff98993;
   IW 0x0035d693; IW 0x0039d793; IW 0x00d706b3; IW 0x00f70733; IW 0xff86f793; IW 0xff877813; IW 0x0007b783;
   IW 0x00083803; IW 0x00f867b3; IW 0x2a079e63; IW 0xfff54693; IW 0x0cc6ee63; IW 0xfbf00693; IW 0x1566fc63;
   IA 13 d_116; IL (load_word 3 13 13) d_116 4; IW 0x0006b703; IW 0xfffa0a13; IW 0x00355693; IW 0x003a5793;
   IW 0x00d706b3; IW 0x00f70733; IW 0xff86f793; IW 0xff877813; IW 0x0007b783; IW 0x00083803; IW 0x00f867b3;
   IW 0x36079a63; IA 13 d_244; IL (load_word 3 13 13) d_244 4; IW 0x000680e7; IW 0x08010113; IW 0x7e813083;
   IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03; IW 0x7b813a83; IW 0x7b013b03;
   IW 0x7a813b83; IW 0x7a013c03; IW 0x7f010113; IW 0x00008067; IW 0x00060913; IW 0x00058993; IW 0x00050493;
   IJ 1 s__ZN6__asan10AsanInitedEv; IW 0x00098593; IW 0x00090613; IW 0x00050693; IW 0x00048513; IW 0xfa0690e3;
   IW 0x08010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983; IW 0x7c013a03;
   IW 0x7b813a83; IW 0x7b013b03; IW 0x7a813b83; IW 0x7a013c03; IW 0x7f010113; IJ 0 s___sanitizer_internal_memcpy;
   IW 0x80040693; IW 0xfa868693; IW 0x80040713; IW 0xf9870713; IW 0x7ff70b93; IW 0x000bb4a3; IW 0x00dab023;
   IW 0x000ab423; IW 0x00060493; IW 0x00058993; IW 0x00050913; IJ 1 c_440; IW 0x00050593; IA 10 d_448;
   IL (load_word 3 10 10) d_448 4; IW 0x02154703; IW 0x008bb4a3; IW 0x80040513; IW 0xf9850513; IW 0x0ff00793;
   IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613;
   IW 0xf9860613; IW 0x00090513; IW 0x00048593;
   IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0x00090513;
   IW 0x00098593; IW 0x00048613; IW 0xfbf00693; IW 0xeb66e8e3; IW 0x28061463; IW 0xee1ff06f; IW 0x00050493;
   IW 0x00058913; IW 0x00060b13; IW 0x80040513; IW 0xfa850513; IW 0x80040593; IW 0xf9858593; IW 0x7ff58b93;
   IW 0x000bb4a3; IW 0x00aab023; IW 0x000ab423; IJ 1 c_440; IW 0x00050593; IA 10 d_448;
   IL (load_word 3 10 10) d_448 4; IW 0x02154703; IW 0x008bb4a3; IW 0x80040513; IW 0xf9850513; IW 0x0ff00793;
   IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IA 10 d_628;
   IL (addi_word 10 10) d_628 4; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x04051063; IJ 1 c_644;
   IW 0x00050a63; IW 0x80040513; IW 0xf9850513; IJ 1 c_660; IW 0x02051463; IA 10 d_628;
   IL (addi_word 10 10) d_628 4; IW 0x80040793; IW 0xf9878793; IW 0x00048593; IW 0x000b0613; IW 0x00090693;
   IW 0x000b0713;
   IJ 1 s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
   IW 0x000b0613; IW 0x00090593; IW 0x00048513; IW 0xfff94693; IW 0xd966fce3; IW 0x80040693; IW 0xfa868693;
   IW 0x80040713; IW 0xf9870713; IW 0x7ff70b93; IW 0x000bb4a3; IW 0x00dab023; IW 0x000ab423; IW 0x00060493;
   IW 0x00058913; IW 0x00050b13; IJ 1 c_440; IW 0x00050593; IA 10 d_448; IL (load_word 3 10 10) d_448 4;
   IW 0x02154703; IW 0x008bb4a3; IW 0x80040513; IW 0xf9850513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
   IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040613; IW 0xf9860613; IW 0x00090513;
   IW 0x00048593; IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE;
   IW 0x000b0513; IW 0x00090593; IW 0x00048613; IW 0xfbf48b13; IW 0xfbf00693; IW 0xd166eee3; IW 0x02061e63;
   IW 0xd4dff06f; IW 0x00070783; IW 0x0079f813; IW 0x00f038b3; IW 0x00f827b3; IW 0x0017c793; IW 0x00f8f7b3;
   IW 0x00e6fa63; IW 0x0006c803; IW 0x00168693; IW 0x00f867b3; IW 0xfee69ae3; IW 0x0ff7f693; IW 0xd0068ce3;
   IW 0x00050b93; IW 0x00058513; IW 0x00058c13; IW 0x00060593; IW 0x00060493; IJ 1 s___asan_region_is_poisoned;
   IW 0x000c0593; IW 0x00048613; IW 0x00050913; IW 0x000b8513; IW 0xce0906e3; IA 10 d_628;
   IL (addi_word 10 10) d_628 4; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x000c0593; IW 0x00048613;
   IW 0x00050693; IW 0x000b8513; IW 0xcc0696e3; IJ 1 c_644; IW 0x16050c63; IW 0x80040513; IW 0xfa850513;
   IW 0x80040593; IW 0xf9858593; IW 0x7ff58993; IW 0x0009b4a3; IW 0x00aab023; IW 0x000ab423; IJ 1 c_440;
   IW 0x00050593; IA 10 d_448; IL (load_word 3 10 10) d_448 4; IW 0x02154703; IW 0x0089b4a3; IW 0x80040513;
   IW 0xf9850513; IW 0x0ff00793; IW 0x00040613; IW 0x00000693;
   IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513; IW 0xf9850513; IJ 1 c_660;
   IW 0x00050693; IW 0x00040993; IW 0x00048613; IW 0x000c0593; IW 0x000b8513; IW 0xc40698e3; IW 0x1040006f;
   IW 0x00070783; IW 0x007a7813; IW 0x00f038b3; IW 0x00f827b3; IW 0x0017c793; IW 0x00f8f7b3; IW 0x00e6fa63;
   IW 0x0006c803; IW 0x00168693; IW 0x00f867b3; IW 0xfee69ae3; IW 0x0ff7f693; IW 0xc60680e3; IW 0x00050493;
   IW 0x00058b13; IW 0x00060593; IW 0x00060913; IJ 1 s___asan_region_is_poisoned; IW 0x000b0593; IW 0x00090613;
   IW 0x00050993; IW 0x00048513; IW 0xc2098ce3; IA 10 d_628; IL (addi_word 10 10) d_628 4;
   IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x000b0593; IW 0x00090613; IW 0x00050693; IW 0x00048513;
   IW 0xc0069ce3; IJ 1 c_644; IW 0x0c050263; IW 0x80040513; IW 0xfa850513; IW 0x80040593; IW 0xf9858593;
   IW 0x7ff58a13; IW 0x000a34a3; IW 0x00aab023; IW 0x000ab423; IJ 1 c_440; IW 0x00050593; IA 10 d_448;
   IL (load_word 3 10 10) d_448 4; IW 0x02154703; IW 0x008a34a3; IW 0x80040513; IW 0xf9850513; IW 0x0ff00793;
   IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
   IW 0xf9850513; IJ 1 c_660; IW 0x00050693; IW 0x00040a13; IW 0x00090613; IW 0x000b0593; IW 0x00048513;
   IW 0xb8069ee3; IW 0x0500006f; IW 0x00040993; IJ 1 c_440; IA 11 d_1384; IL (load_word 3 11 11) d_1384 4;
   IW 0x00bab023; IW 0x80040613; IW 0xf9860613; IW 0x00098593; IW 0x00090693; IW 0x00000713; IW 0x00048793;
   IW 0x00000813; IW 0x00000893; IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x000b8513; IW 0x000c0593;
   IW 0x00048613; IW 0xb09ff06f; IW 0x00040a13; IJ 1 c_440; IA 11 d_1384; IL (load_word 3 11 11) d_1384 4;
   IW 0x00bab023; IW 0x80040613; IW 0xf9860613; IW 0x00100713; IW 0x000a0593; IW 0x00098693; IW 0x00090793;
   IW 0x00000813; IW 0x00000893; IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x00048513; IW 0x000b0593;
   IW 0x00090613; IW 0xb09ff06f].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variables img_lo img_hi : Z.
Variable za : Z.
Variable d_52 : Z.
Variable d_244 : Z.
Variable s__ZN6__asan10AsanInitedEv : Z.
Variable s___sanitizer_internal_memcpy : Z.
Variable c_440 : Z.
Variable d_448 : Z.
Variable s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj : Z.
Variable s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE : Z.
Variable d_628 : Z.
Variable s__ZN6__asan23IsInterceptorSuppressedEPKc : Z.
Variable c_644 : Z.
Variable c_660 : Z.
Variable s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE : Z.
Variable s___asan_region_is_poisoned : Z.
Variable d_1384 : Z.
Variable s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z.
Variable L_92ab8 : Z.
Variable L_92ebc : Z.
Variable L_9f1f8 : Z.
Variable L_a19f8 : Z.
Variable L_a26d8 : Z.
Variable L_133528 : Z.
Variable c_228_rip : Z.
Variable s__ZN11__sanitizer11mem_is_zeroEPKcm_rip : Z.
Variable d_772_rip : Z.
Variable d_776_rip : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip : Z.
Variable d_284_m2s_rip : Z.
Variables d_808_rip d_288_m2s_rip d_156_miz_rip d_160_miz_rip : Z.
Hypothesis ZCA : code_at segs za (fill za (__interceptor_memcpy_items d_52 (d_448 + 0x10) d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628 s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660 s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb)).
Hypothesis ZOK : items_okb za 0 (__interceptor_memcpy_items d_52 (d_448 + 0x10) d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628 s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660 s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb) = true.
Hypothesis ZNI : forall s1 s2 : Z, (img_hi <= s1)%Z -> no_image segs s1 s2.
Hypothesis ZRG_d_52 : (img_lo <= d_52 /\ d_52 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_d_244 : (img_lo <= d_244 /\ d_244 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_d_448 : (img_lo <= d_448 /\ d_448 + 0x1000 <= img_hi)%Z.
Hypothesis ZRO_d_1384 : ro_bytes_b segs d_1384 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true.
Hypothesis ZRG_d_1384 : (img_lo <= d_1384 /\ d_1384 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_92ab8 : (img_lo <= L_92ab8 /\ L_92ab8 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_92ebc : (img_lo <= L_92ebc /\ L_92ebc + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_9f1f8 : (img_lo <= L_9f1f8 /\ L_9f1f8 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_a19f8 : (img_lo <= L_a19f8 /\ L_a19f8 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_a26d8 : (img_lo <= L_a26d8 /\ L_a26d8 + 0x1000 <= img_hi)%Z.
Hypothesis ZRG_L_133528 : (img_lo <= L_133528 /\ L_133528 + 0x1000 <= img_hi)%Z.
Hypothesis ZCA_memcpy : code_at segs L_92ab8 (fill L_92ab8 MemcpyShared.memcpy_items).
Hypothesis ZOK_memcpy : items_okb L_92ab8 0 MemcpyShared.memcpy_items = true.
Hypothesis ZCA_rip : code_at segs s___asan_region_is_poisoned (fill s___asan_region_is_poisoned
  (RipPShared.__asan_region_is_poisoned_items (d_448 + 0x10) (d_448 + 0x18) (d_448 + 0x20) (d_448 + 0x28) c_228_rip
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_448 + 0x8) d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_808_rip)).
Hypothesis ZOK_rip : items_okb s___asan_region_is_poisoned 0 (RipPShared.__asan_region_is_poisoned_items (d_448 + 0x10)
  (d_448 + 0x18) (d_448 + 0x20) (d_448 + 0x28) c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_448 + 0x8)
  d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_808_rip) = true.
Hypothesis ZB_rip : zbundle (((img_lo <= (L_a26d8 + 0x8) /\ (L_a26d8 + 0x8) + 0x1000 <= img_hi)%Z) /\ (code_at segs
  c_228_rip (fill c_228_rip (M2sPShared.m2s_items (d_448 + 0x10) (d_448 + 0x18) (d_448 + 0x20) (d_448 + 0x28) (d_448 +
  0x8) d_284_m2s_rip d_288_m2s_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb c_228_rip 0
  (M2sPShared.m2s_items (d_448 + 0x10) (d_448 + 0x18) (d_448 + 0x20) (d_448 + 0x28) (d_448 + 0x8) d_284_m2s_rip
  d_288_m2s_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true) /\ (code_at segs
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (fill s__ZN11__sanitizer11mem_is_zeroEPKcm_rip
  (MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156_miz_rip d_160_miz_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb s__ZN11__sanitizer11mem_is_zeroEPKcm_rip 0
  (MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156_miz_rip d_160_miz_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true)).
Hypothesis ZIMG : (0 <= img_lo /\ img_lo + (img_hi - img_lo) <= 0x7fff8000)%Z.
Definition zc_memcpy := @MemcpyShared.memcpy_spec segs L_92ab8 ZCA_memcpy ZOK_memcpy.
Definition zc_rip := ltac:(let H := fresh "H" in pose proof (@RipPShared.rip_spec segs img_lo img_hi
  s___asan_region_is_poisoned c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_808_rip d_448 L_9f1f8 L_a19f8 (L_a26d8 + 0x8) L_133528 d_284_m2s_rip
  d_288_m2s_rip d_156_miz_rip d_160_miz_rip ZCA_rip ZOK_rip ZRG_d_448 ZRG_L_9f1f8 ZRG_L_a19f8 (proj1 ZB_rip)
  ZRG_L_133528 (proj1 (proj2 ZB_rip)) (proj1 (proj2 (proj2 ZB_rip))) (proj1 (proj2 (proj2 (proj2 ZB_rip)))) (proj2
  (proj2 (proj2 (proj2 ZB_rip)))) ZIMG) as H; zc_norm H; exact H).
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, d_52, d_244, s__ZN6__asan10AsanInitedEv,
  s___sanitizer_internal_memcpy, c_440, d_448, s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj,
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE, d_628,
  s__ZN6__asan23IsInterceptorSuppressedEPKc, c_644, c_660,
  s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE,
  s___asan_region_is_poisoned, d_1384, s__ZN6__asan18ReportGenericErrorEmmmmbmjb, L_92ab8, L_92ebc, L_9f1f8, L_a19f8,
  L_a26d8, L_133528, c_228_rip, s__ZN11__sanitizer11mem_is_zeroEPKcm_rip, d_772_rip, d_776_rip,
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip, d_284_m2s_rip, ZCA, ZOK, ZNI, ZRG_d_52, ZRG_d_244, ZRG_d_448,
  ZRO_d_1384, ZRG_d_1384, ZRG_L_92ab8, ZRG_L_92ebc, ZRG_L_9f1f8, ZRG_L_a19f8, ZRG_L_a26d8, ZRG_L_133528, ZCA_memcpy,
  ZOK_memcpy, ZCA_rip, ZOK_rip, ZB_rip, ZIMG) as ZU; clear ZU.
Local Ltac zstep ::= try ret_norm; pcnorm; first [ sstep8c ZCA ZOK | sym_ro d_1384 0xaaaaaaaaaaaaaaaa%Z ZRO_d_1384; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __interceptor_memcpy_items : simpl never.
Local Arguments MemcpyShared.memcpy_items : simpl never.
Local Arguments RipPShared.__asan_region_is_poisoned_items : simpl never.
Local Arguments M2sPShared.m2s_items : simpl never.
Local Arguments MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items : simpl never.
Local Ltac StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | sym_ro d_1384 0xaaaaaaaaaaaaaaaa%Z ZRO_d_1384; sstep8_1 ZCA ZOK ].
Local Notation rt_got m :=
  (rw_cells segs m d_448 [C8 (Z_to_bv 64 L_133528); C8 (Z_to_bv 64 L_9f1f8); C8 (Z_to_bv 64 L_a19f8);
                              C8 (Z_to_bv 64 (L_a26d8 + 0x10)); C8 (Z_to_bv 64 (L_a26d8 + 0x18)); C8 (Z_to_bv 64 (L_a26d8 + 0x8))]).
Local Notation rt_got_ric m := (rw_cells segs m d_52 [C8 (Z_to_bv 64 (L_a26d8 + 0x1))]).
Local Notation rt_shbase m := (rw_cells segs m L_a19f8 [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_inited m := (rw_cells segs m L_a26d8 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Notation rt_layout m := (rw_cells segs m (L_a26d8 + 0x8) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Notation rt_real_mem m := (rw_cells segs m d_244 [C8 (Z_to_bv 64 L_92ab8); C8 (Z_to_bv 64 L_92ebc)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= first [ acc_zrg | acc_hint_shadow2 ].
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section CANSEC1. Context {rc : runConstT}.
Definition memcpy_i_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (a0 a1 a2 : word) (src : list byte) (lo : Z) (m : word -> option byte) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a1' a2' a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1' a2' a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 2240, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ rw_cells segs m' (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) src]
    /\ bytes_at segs m' (bv_unsigned a1) src.

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z).
  Notation D := (bv_unsigned a0).
  Notation S := (bv_unsigned a1).
  Notation n := (bv_unsigned a2).
  Hypothesis MI : mem_inv segs m.
  Hypothesis ST : stk segs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2240)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis RIC : rt_got_ric m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_mem m.
  Hypothesis SRC : bytes_at segs m S src.
  Hypothesis LEN : length src = Z.to_nat n.
  Hypothesis DST : rw_cells segs m D [CB (Z.to_nat n) junk].
  Hypothesis SEP : (S + n <= D \/ D + n <= S)%Z.
  Hypothesis SEPS : (S + n <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= S)%Z.
  Hypothesis SEPD : (D + n <= lo \/ bv_unsigned sp <= D)%Z.
  Hypothesis APPS : app_blk S (S + n).
  Hypothesis APPD : app_blk D (D + n).
  Hypothesis USRC : unpoisoned m S (S + n).
  Hypothesis UDST : unpoisoned m D (D + n).
  Hypothesis NSZ : (n <= 2^40)%Z.
  Hypothesis R1 : (RLO1 <= S /\ S + n <= RHI1 /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ 0 <= RLO1 /\ RHI1 <= KEND)%Z.
  Hypothesis R2 : (RLO2 <= D /\ D + n <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR1 : wr_at segs m (shad RLO1) (shad RHI1 - shad RLO1).
  Hypothesis WR2 : wr_at segs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng RNG img_lo (img_hi - img_lo).
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RS : rng RNG S n.
  Hypothesis RD : rng RNG D n.
  Hypothesis RSH1 : rng RNG (shad RLO1) (shad RHI1 - shad RLO1).
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).

  Notation POST := (memcpy_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m).

  Definition INV (mc : word -> option byte) : Prop :=
    rw_cells segs mc (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk segs mc lo (bv_unsigned sp + -2160)
    /\ stk segs mc (bv_unsigned sp + -2160) (bv_unsigned sp + -80)
    /\ munch [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m mc
    /\ wmono segs m mc /\ mem_inv segs mc
    /\ rt_got mc /\ rt_got_ric mc /\ rt_shbase mc /\ rt_inited mc /\ rt_layout mc /\ rt_real_mem mc
    /\ unpoisoned mc S (S + n) /\ unpoisoned mc D (D + n)
    /\ wr_at segs mc (shad RLO1) (shad RHI1 - shad RLO1) /\ wr_at segs mc (shad RLO2) (shad RHI2 - shad RLO2).

  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2240 /\ KHIGH <= lo /\ 0 <= n < 2^64 /\ n <= 2^40
     /\ 0 <= S /\ S + n + 8 <= KEND /\ 0 <= D /\ D + n + 8 <= KEND
     /\ 2147450880 <= shad RLO1 /\ shad RLO1 <= shad S /\ shad (S + n - 1) + 1 <= shad RHI1 /\ shad RHI1 <= KHIGH
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + n + -1) 3 < 2^44
     /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ shad RLO1 mod 8 = 0 /\ shad RHI1 mod 8 = 0 /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO1 <= S /\ S + n <= RHI1 /\ RLO2 <= D /\ D + n <= RHI2
     /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0)%Z.

  Lemma BND_ok : BND.
  Proof using segs sp a0 a1 a2 m lo src RLO1 RHI1 RLO2 RHI2 ST LO KLO LEN APPS APPD NSZ R1 R2. ltac2:(PinC.pin_clear
    [@segs; @sp; @a0; @a1; @a2; @m; @lo; @src; @RLO1; @RHI1; @RLO2; @RHI2; @ST; @LO; @KLO; @LEN; @APPS; @APPD; @NSZ;
    @R1; @R2; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv; @s___sanitizer_internal_memcpy; @c_440; @d_448;
    @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448;
    @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8; @ZRG_L_133528;
    @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD]).
    unfold BND. pose proof (bv_unsigned_in_range 64 a2) as Rn. unfold bv_modulus in Rn.
    destruct ST as (L0 & _). destruct APPS as [LES AS]. destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R1 as R1'. pose proof R2 as R2'. unfold sf_hide in R1', R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by zg5. unfold ASHOFF. change (2 ^ Z.of_N 64)%Z with (2^64)%Z in Rn.
    first [clear -Rn L0 LO KLO NSZ LES AS LED AD R1' R2'; Z.div_mod_to_equations; nia | Z.div_mod_to_equations; nia].
  Qed.

  Ltac acc_facts B ::= pose proof BND_ok as B; unfold BND, KHIGH, KEND in B.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2240 /\ 17594333495296 <= lo /\ 0 <= n < 2^64 /\ 0 <= S /\ S + n + 8 <= 2^47 /\ 0 <= D /\ D + n + 8 <= 2^47
     /\ 0 <= Z.shiftr S 3 < 2^44 /\ -1 <= Z.shiftr (S + n + -1) 3 < 2^44 /\ 0 <= Z.shiftr D 3 < 2^44 /\ -1 <= Z.shiftr (D + n + -1) 3 < 2^44
     /\ 2147450880 <= shad RLO1 /\ shad RLO1 <= shad S /\ shad (S + n - 1) + 1 <= shad RHI1 /\ shad RHI1 <= 17594333495296
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad D /\ shad (D + n - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296)%Z.
  Lemma BL_ok : BL. Proof using segs sp a0 a1 a2 m lo src RLO1 RHI1 RLO2 RHI2 ST LO KLO LEN APPS APPD NSZ R1 R2.
    ltac2:(PinC.pin_clear [@segs; @sp; @a0; @a1; @a2; @m; @lo; @src; @RLO1; @RHI1; @RLO2; @RHI2; @ST; @LO; @KLO; @LEN;
    @APPS; @APPD; @NSZ; @R1; @R2; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv; @s___sanitizer_internal_memcpy;
    @c_440; @d_448; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448;
    @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8; @ZRG_L_133528;
    @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD]). pose
    proof BND_ok as B. unfold BND, KHIGH, KEND in B. unfold BL. lia. Qed.

  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & RIC1 & SHB1 & INI1 & LAY1 & REAL1 & US1 & UD1 & WR11 & WR21).

  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let B := fresh "BL" in pose proof BL_ok as B; unfold BL in B;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2240) 2240) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST;
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS; change (?P) with (sf_hide P) in SEPD;
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.

  Lemma inv_of : forall mc,
    rw_cells segs mc (bv_unsigned sp + -80) [C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk segs mc lo (bv_unsigned sp + -2160) ->
    stk segs mc (bv_unsigned sp + -2160) (bv_unsigned sp + -80) ->
    munch [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m mc -> wmono segs m mc -> mem_inv segs mc ->
    rt_got mc -> rt_got_ric mc -> rt_shbase mc -> rt_inited mc -> rt_layout mc -> rt_real_mem mc ->
    INV mc.
  Proof using segs d_52 d_244 d_448 L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8 L_133528 ra sp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6
    s7 s8 m lo src RLO1 RHI1 RLO2 RHI2 ST LO KLO LEN SEP SEPS SEPD APPS APPD USRC UDST NSZ R1 R2 WR1 WR2.
    ltac2:(PinC.pin_clear [@segs; @d_52; @d_244; @d_448; @L_92ab8; @L_92ebc; @L_9f1f8; @L_a19f8; @L_a26d8; @L_133528;
    @ra; @sp; @s0; @s1; @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @m; @lo; @src; @RLO1; @RHI1; @RLO2; @RHI2;
    @ST; @LO; @KLO; @LEN; @SEP; @SEPS; @SEPD; @APPS; @APPD; @USRC; @UDST; @NSZ; @R1; @R2; @WR1; @WR2; @za;
    @s__ZN6__asan10AsanInitedEv; @s___sanitizer_internal_memcpy; @c_440;
    @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @c_228_rip;
    @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip; @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip;
    @d_284_m2s_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448; @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8;
    @ZRG_L_92ebc; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8; @ZRG_L_133528; @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip;
    @ZB_rip; @ZIMG; @RNG; @RSTK; @SRC; @DST]).
    intros mc FR ST1 STP MU1 WM1 MI1 G1 G2 G3 G4 G5 G6. pose proof BND_ok as B. unfold BND, KHIGH, KEND in B.
    split; [exact FR|]. repeat (split; [assumption|]).
    assert (SS : forall lo' hi', (0 <= lo' -> hi' + 8 <= 2^47 -> shad (hi' - 1) + 1 <= 17594333495296)%Z).
    { intros lo' hi' H1 H2. rewrite shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
    split. { eapply unpoisoned_munch; [exact USRC | exact MU1 |]. cbn [disjoint_from]. pose proof (SS S (S + n)%Z). lia. }
    split. { eapply unpoisoned_munch; [exact UDST | exact MU1 |]. cbn [disjoint_from]. pose proof (SS D (D + n)%Z). lia. }
    split; eapply wr_at_transport; eassumption.
  Qed.

  Lemma LX : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x28 x29 x30 x31,
    INV mc ->
    evtF segs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 x20 x21 x22 x23 x24 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0xf4)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
    s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
    s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
    L_133528 ZCA ZOK ZRG_d_244 ZCA_memcpy ZOK_memcpy RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
    m lo src junk RLO1 RHI1 RLO2 RHI2 ST LO KLO SRC LEN DST SEP SEPS SEPD APPS APPD NSZ R1 R2 RI RSTK RS RD.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memcpy; @c_440; @d_448; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @ZCA; @ZOK; @ZRG_d_244; @ZCA_memcpy; @ZOK_memcpy; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
    @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @src; @junk; @RLO1; @RHI1;
    @RLO2; @RHI2; @ST; @LO; @KLO; @SRC; @LEN; @DST; @SEP; @SEPS; @SEPD; @APPS; @APPD; @NSZ; @R1; @R2; @RI; @RSTK; @RS;
    @RD; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZNI; @ZRG_d_52; @ZRG_d_448; @ZRO_d_1384;
    @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8; @ZRG_L_133528; @ZCA_rip;
    @ZOK_rip; @ZB_rip; @ZIMG]).
    intros until x31. intros IV. prep IV.
    assert (SRC1 : bytes_at segs mc S src).
    { unfold sf_hide in *. eapply bytes_at_transport; [exact SRC | exact MU1 |]. rewrite LEN. cbn [disjoint_from]. lia. }
    assert (DST1 : rw_cells segs mc D [CB (Z.to_nat n) junk]).
    { unfold sf_hide in *. eapply rw_cells_transport; [exact DST | exact MU1 | exact WM1 |]. cbn [disjoint_from cells_size csize Nat.add]. lia. }
    zstep. zstep. zstep.
    unfold sf_hide in SEPD.
    apply (munch_weaken _ [(bv_unsigned sp + -2240, bv_unsigned sp); (bv_unsigned a0, bv_unsigned a0 + bv_unsigned a2)]%Z) in MU1.
    2:{ unfold sub_fp; cbn [outside]; intros; lia. }
    clear GOT1 RIC1 SHB1 INI1 LAY1 REAL1 WR11 WR21.
    call_entry ZCA_memcpy; call zc_memcpy; [exact SRC1 | exact LEN | exact DST1 | unfold sf_hide in SEP; exact SEP | exact MI1 |].
    do 13 zstep.
    pose proof (stk_merge segs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). finish.
  Qed.

  Lemma LWL : forall mc (k : nat) (c : Z) x1 x5 x6 x7 x9 x16 x17 x18 x19 x23 x24 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (D + n - 1) - c) = k -> (shad D <= c < shad (D + n - 1))%Z ->
    evtF segs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3)) (Z_to_bv 64 0) x16 x17
               x18 x19 (Z_to_bv 64 (D + n + -1)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x480)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
    s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
    s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
    L_133528 ZCA ZOK ZRG_d_244 ZCA_memcpy ZOK_memcpy RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
    m lo src junk RLO1 RHI1 RLO2 RHI2 ST LO KLO SRC LEN DST SEP SEPS SEPD APPS APPD NSZ R1 R2 RI RSTK RS RD RSH2.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memcpy; @c_440; @d_448; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @ZCA; @ZOK; @ZRG_d_244; @ZCA_memcpy; @ZOK_memcpy; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
    @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @src; @junk; @RLO1; @RHI1;
    @RLO2; @RHI2; @ST; @LO; @KLO; @SRC; @LEN; @DST; @SEP; @SEPS; @SEPD; @APPS; @APPD; @NSZ; @R1; @R2; @RI; @RSTK; @RS;
    @RD; @RSH2; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZNI; @ZRG_d_52; @ZRG_d_448; @ZRO_d_1384;
    @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8; @ZRG_L_133528; @ZCA_rip;
    @ZOK_rip; @ZB_rip; @ZIMG]).
    intros until x31. intros IV N1 Hk Hc. prep IV.
    revert c x16 Hk Hc. induction k as [|k IH]; intros c x16 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (D + n - 1) = 2147450880 + Z.shiftr (D + n + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd segs mc D (D + n) c UD1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K; zify_cond K.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LX; eassumption.
  Qed.

  Lemma LWS : forall mc x1 x5 x6 x7 x9 x15 x16 x17 x18 x19 x23 x24 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF segs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 (2147450880 + Z.shiftr D 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (D + n + -1) 3)) x15 x16 x17
               x18 x19 (Z_to_bv 64 (D + n + -1)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x464)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
    s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
    s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
    L_133528 ZCA ZOK ZRG_d_244 ZCA_memcpy ZOK_memcpy RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
    m lo src junk RLO1 RHI1 RLO2 RHI2 ST LO KLO SRC LEN DST SEP SEPS SEPD APPS APPD NSZ R1 R2 RI RSTK RS RD RSH2.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memcpy; @c_440; @d_448; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @ZCA; @ZOK; @ZRG_d_244; @ZCA_memcpy; @ZOK_memcpy; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
    @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @src; @junk; @RLO1; @RHI1;
    @RLO2; @RHI2; @ST; @LO; @KLO; @SRC; @LEN; @DST; @SEP; @SEPS; @SEPD; @APPS; @APPD; @NSZ; @R1; @R2; @RI; @RSTK; @RS;
    @RD; @RSH2; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @ZNI; @ZRG_d_52; @ZRG_d_448; @ZRO_d_1384;
    @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8; @ZRG_L_133528; @ZCA_rip;
    @ZOK_rip; @ZB_rip; @ZIMG]).
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd segs mc D (D + n) (D + n + -1) 1 UD1 ltac:(lia) ltac:(lia) ltac:(zg5)
      ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((D + n + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LX; eassumption.
    - eapply LWL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by zg5. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  Lemma LW : forall mc x1 x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x19 x23 x24 x28 x29 x30 x31,
    INV mc ->
    evtF segs RNG POST
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0xac)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
    s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
    s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
    L_133528 c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip d_160_miz_rip ZCA
    ZOK ZNI ZRG_d_52 ZRG_d_244 ZRG_d_448 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26d8 ZRG_L_133528 ZCA_memcpy ZOK_memcpy ZCA_rip
    ZOK_rip ZB_rip ZIMG RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo src junk RLO1 RHI1 RLO2
    RHI2 ST LO KLO SRC LEN DST SEP SEPS SEPD APPS APPD USRC UDST NSZ R1 R2 WR1 WR2 RI RSTK RS RD RSH2.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memcpy; @c_440; @d_448; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
    @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8;
    @ZRG_L_133528; @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
    @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @src; @junk; @RLO1; @RHI1;
    @RLO2; @RHI2; @ST; @LO; @KLO; @SRC; @LEN; @DST; @SEP; @SEPS; @SEPD; @APPS; @APPD; @USRC; @UDST; @NSZ; @R1; @R2;
    @WR1; @WR2; @RI; @RSTK; @RS; @RD; @RSH2; @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc]).
    intros until x31. intros IV. prep IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. if_cases K2; zify_cond K2.
    -
      zstep. if_cases K3; zify_cond K3.
      2:{ zstep. eapply LX; eassumption. }
      do 5 zstep.
      call_entry ZCA_rip; call_sp zc_rip;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1 | exact APPD | exact UD1
        | pose proof BND_ok as B; unfold BND in B; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      do 5 zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply LX; eapply inv_of; eassumption.
    -
      assert (N1 : (1 <= n <= 64)%Z) by (clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 10 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by zg5. zsimp.
      unfold sf_hide in R2.
      destruct (shadow_probe8 segs mc RLO2 RHI2 D WR21 ltac:(apply ZNI; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w1 P1].
      destruct (shadow_probe8 segs mc RLO2 RHI2 (D + n + -1) WR21 ltac:(apply ZNI; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. if_cases K5; zify_cond K5.
      + eapply LWS; eassumption.
      + eapply LX; eassumption.
  Qed.

  Lemma LRL : forall mc (k : nat) (c : Z) x5 x6 x7 x9 x16 x17 x18 x23 x24 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    Z.to_nat (shad (S + n - 1) - c) = k -> (shad S <= c < shad (S + n - 1))%Z ->
    evtF segs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (S + n + -1) 3)) (Z_to_bv 64 0) x16 x17
               x18 (Z_to_bv 64 (S + n + -1)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x380)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
    s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
    s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
    L_133528 c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip d_160_miz_rip ZCA
    ZOK ZNI ZRG_d_52 ZRG_d_244 ZRG_d_448 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26d8 ZRG_L_133528 ZCA_memcpy ZOK_memcpy ZCA_rip
    ZOK_rip ZB_rip ZIMG RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo src junk RLO1 RHI1 RLO2
    RHI2 ST LO KLO SRC LEN DST SEP SEPS SEPD APPS APPD USRC UDST NSZ R1 R2 WR1 WR2 RI RSTK RS RD RSH1 RSH2.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memcpy; @c_440; @d_448; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
    @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8;
    @ZRG_L_133528; @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
    @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @src; @junk; @RLO1; @RHI1;
    @RLO2; @RHI2; @ST; @LO; @KLO; @SRC; @LEN; @DST; @SEP; @SEPS; @SEPD; @APPS; @APPD; @USRC; @UDST; @NSZ; @R1; @R2;
    @WR1; @WR2; @RI; @RSTK; @RS; @RD; @RSH1; @RSH2; @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc]).
    intros until x31. intros IV N1 Hk Hc. prep IV.
    revert c x16 Hk Hc. induction k as [|k IH]; intros c x16 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (S + n - 1) = 2147450880 + Z.shiftr (S + n + -1) 3)%Z) by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd segs mc S (S + n) c US1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K; zify_cond K.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LW; eassumption.
  Qed.

  Lemma LRS : forall mc x5 x6 x7 x9 x15 x16 x17 x18 x23 x24 x28 x29 x30 x31,
    INV mc -> (1 <= n <= 64)%Z ->
    evtF segs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2
               (Z_to_bv 64 (2147450880 + Z.shiftr S 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (S + n + -1) 3)) x15 x16 x17
               x18 (Z_to_bv 64 (S + n + -1)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2152)) (Z_to_bv 64 (n + -65)) x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x364)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
    s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
    s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
    L_133528 c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip d_160_miz_rip ZCA
    ZOK ZNI ZRG_d_52 ZRG_d_244 ZRG_d_448 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26d8 ZRG_L_133528 ZCA_memcpy ZOK_memcpy ZCA_rip
    ZOK_rip ZB_rip ZIMG RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo src junk RLO1 RHI1 RLO2
    RHI2 ST LO KLO SRC LEN DST SEP SEPS SEPD APPS APPD USRC UDST NSZ R1 R2 WR1 WR2 RI RSTK RS RD RSH1 RSH2.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memcpy; @c_440; @d_448; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
    @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8;
    @ZRG_L_133528; @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
    @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @src; @junk; @RLO1; @RHI1;
    @RLO2; @RHI2; @ST; @LO; @KLO; @SRC; @LEN; @DST; @SEP; @SEPS; @SEPD; @APPS; @APPD; @USRC; @UDST; @NSZ; @R1; @R2;
    @WR1; @WR2; @RI; @RSTK; @RS; @RD; @RSH1; @RSH2; @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc]).
    intros until x31. intros IV N1. prep IV.
    destruct (unpoisoned_check_rd segs mc S (S + n) (S + n + -1) 1 US1 ltac:(lia) ltac:(lia) ltac:(zg5)
      ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((S + n + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LW; eassumption.
    - eapply LRL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by zg5. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  Lemma LR : forall mc x5 x6 x7 x9 x13 x14 x15 x16 x17 x18 x22 x23 x24 x28 x29 x30 x31,
    INV mc ->
    evtF segs RNG POST
      (MS (mkR ra (Z_to_bv 64 (bv_unsigned sp + -2160)) gp tp x5 x6 x7 sp x9 a0 a1 a2 x13 x14 x15 x16 x17
               x18 (Z_to_bv 64 (S + n)) (Z_to_bv 64 (D + n)) (Z_to_bv 64 (bv_unsigned sp + -2152)) x22 x23 x24
               s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x60)) fc None mc (seg_rom segs)).
  Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
    s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
    s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
    L_133528 c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip d_160_miz_rip ZCA
    ZOK ZNI ZRG_d_52 ZRG_d_244 ZRG_d_448 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26d8 ZRG_L_133528 ZCA_memcpy ZOK_memcpy ZCA_rip
    ZOK_rip ZB_rip ZIMG RNG ra sp gp tp s0 s1 a0 a1 a2 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc m lo src junk RLO1 RHI1 RLO2
    RHI2 ST LO KLO SRC LEN DST SEP SEPS SEPD APPS APPD USRC UDST NSZ R1 R2 WR1 WR2 RI RSTK RS RD RSH1 RSH2.
    ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_52; @d_244; @s__ZN6__asan10AsanInitedEv;
    @s___sanitizer_internal_memcpy; @c_440; @d_448; @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
    @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8;
    @ZRG_L_133528; @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @s0; @s1;
    @a0; @a1; @a2; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @F; @fc; @m; @lo; @src; @junk; @RLO1; @RHI1;
    @RLO2; @RHI2; @ST; @LO; @KLO; @SRC; @LEN; @DST; @SEP; @SEPS; @SEPD; @APPS; @APPD; @USRC; @UDST; @NSZ; @R1; @R2;
    @WR1; @WR2; @RI; @RSTK; @RS; @RD; @RSH1; @RSH2; @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc]).
    intros until x31. intros IV. prep IV.
    zstep. rewrite zb_lxor_ones by lia. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    -
      zstep. if_cases K3; zify_cond K3.
      2:{ zstep. eapply LW; eassumption. }
      do 6 zstep.
      call_entry ZCA_rip; call_sp zc_rip;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1 | exact APPS | exact US1
        | pose proof BND_ok as B; unfold BND in B; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      do 5 zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply LW; eapply inv_of; eassumption.
    -
      assert (N1 : (1 <= n <= 64)%Z) by (clear - K2 BL0; Z.div_mod_to_equations; lia).
      do 10 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by zg5. zsimp.
      unfold sf_hide in R1.
      destruct (shadow_probe8 segs mc RLO1 RHI1 S WR11 ltac:(apply ZNI; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w1 P1].
      destruct (shadow_probe8 segs mc RLO1 RHI1 (S + n + -1) WR11 ltac:(apply ZNI; pose proof BND_ok as B; unfold BND in B; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R1; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. if_cases K5; zify_cond K5.
      + eapply LRS; eassumption.
      + eapply LW; eassumption.
  Qed.

  Lemma memcpy_i_body :
    evtF segs RNG POST (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                       F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
    s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
    s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
    s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
    s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
    s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
    L_133528 c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
    s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip d_160_miz_rip ZCA
    ZOK ZNI ZRG_d_52 ZRG_d_244 ZRG_d_448 ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26d8 ZRG_L_133528 ZCA_memcpy ZOK_memcpy ZCA_rip
    ZOK_rip ZB_rip ZIMG RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5
    t6 F fc m lo src junk RLO1 RHI1 RLO2 RHI2 MI ST LO KLO GOT RIC SHB INI LAY REAL SRC LEN DST SEP SEPS SEPD APPS APPD
    USRC UDST NSZ R1 R2 WR1 WR2 RI RSTK RS RD RSH1 RSH2. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za; @d_52;
    @d_244; @s__ZN6__asan10AsanInitedEv; @s___sanitizer_internal_memcpy; @c_440; @d_448;
    @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
    @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
    @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
    @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
    @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
    @L_a19f8; @L_a26d8; @L_133528; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
    @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
    @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8;
    @ZRG_L_133528; @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip; @ZB_rip; @ZIMG; @RNG; @ra; @sp; @gp; @tp; @t0; @t1;
    @t2; @s0; @s1; @a0; @a1; @a2; @a3; @a4; @a5; @a6; @a7; @s2; @s3; @s4; @s5; @s6; @s7; @s8; @s9; @s10; @s11; @t3; @t4;
    @t5; @t6; @F; @fc; @m; @lo; @src; @junk; @RLO1; @RHI1; @RLO2; @RHI2; @MI; @ST; @LO; @KLO; @GOT; @RIC; @SHB; @INI;
    @LAY; @REAL; @SRC; @LEN; @DST; @SEP; @SEPS; @SEPD; @APPS; @APPD; @USRC; @UDST; @NSZ; @R1; @R2; @WR1; @WR2; @RI;
    @RSTK; @RS; @RD; @RSH1; @RSH2; @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8; @ZRG_L_92ebc]).
    pose proof (munch_refl [(bv_unsigned sp + -2240, bv_unsigned sp)]%Z m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof BL_ok as BL0. unfold BL in BL0.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2240) 2240) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2160)%Z) by lia.
    change (?P) with (sf_hide P) in SEP; change (?P) with (sf_hide P) in SEPS;
    change (?P) with (sf_hide P) in R1; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO; change (?P) with (sf_hide P) in NSZ.
    change (?P) with (sf_hide P) in SRC; change (?P) with (sf_hide P) in DST.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST.
    change (?P) with (sf_hide P) in WR1; change (?P) with (sf_hide P) in WR2.
    carve_frame 80%nat ST0.
    destruct (stk_split segs _ lo (bv_unsigned sp + -2160) (bv_unsigned sp + -80) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 13 zstep.
    do 3 zstep. cbv beta. zsimp. zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
    do 4 zstep.
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?m1 _) =>
      assert (IV : INV m1) by (eapply inv_of; eassumption) end.
    zstep. if_cases K1; zify_cond K1.
    { eapply LR; exact IV. }
    zstep. if_cases K2; zify_cond K2.
    { eapply LR; exact IV. }
    zstep. if_cases K3; zify_cond K3. { exfalso. unfold sf_hide in SEP. lia. }
    eapply LR; exact IV.
  Qed.
End Proofs.

Lemma memcpy_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (src junk : list byte) (RLO1 RHI1 RLO2 RHI2 : Z),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2240)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_got_ric m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_mem m ->
  bytes_at segs m (bv_unsigned a1) src -> length src = Z.to_nat (bv_unsigned a2) ->
  rw_cells segs m (bv_unsigned a0) [CB (Z.to_nat (bv_unsigned a2)) junk] ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned a0 \/ bv_unsigned a0 + bv_unsigned a2 <= bv_unsigned a1)%Z ->
  (bv_unsigned a1 + bv_unsigned a2 <= bv_unsigned sp - 2240 \/ bv_unsigned sp <= bv_unsigned a1)%Z ->
  (bv_unsigned a0 + bv_unsigned a2 <= lo \/ bv_unsigned sp <= bv_unsigned a0)%Z ->
  app_blk (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) ->
  app_blk (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a1) (bv_unsigned a1 + bv_unsigned a2) ->
  unpoisoned m (bv_unsigned a0) (bv_unsigned a0 + bv_unsigned a2) ->
  (bv_unsigned a2 <= 2^40)%Z ->
  (RLO1 <= bv_unsigned a1 /\ bv_unsigned a1 + bv_unsigned a2 <= RHI1 /\ RLO1 mod 64 = 0 /\ RHI1 mod 64 = 0 /\ 0 <= RLO1 /\ RHI1 <= KEND)%Z ->
  (RLO2 <= bv_unsigned a0 /\ bv_unsigned a0 + bv_unsigned a2 <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at segs m (shad RLO1) (shad RHI1 - shad RLO1) -> wr_at segs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng RNG img_lo (img_hi - img_lo) -> rng RNG lo (bv_unsigned sp - lo) ->
  rng RNG (bv_unsigned a1) (bv_unsigned a2) -> rng RNG (bv_unsigned a0) (bv_unsigned a2) ->
  rng RNG (shad RLO1) (shad RHI1 - shad RLO1) -> rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  evtF segs RNG (memcpy_i_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc a0 a1 a2 src lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof using segs img_lo img_hi za d_52 d_244 s__ZN6__asan10AsanInitedEv s___sanitizer_internal_memcpy c_440 d_448
  s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE d_628
  s__ZN6__asan23IsInterceptorSuppressedEPKc c_644 c_660
  s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
  s___asan_region_is_poisoned d_1384 s__ZN6__asan18ReportGenericErrorEmmmmbmjb L_92ab8 L_92ebc L_9f1f8 L_a19f8 L_a26d8
  L_133528 c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_284_m2s_rip d_808_rip d_288_m2s_rip d_156_miz_rip d_160_miz_rip ZCA
  ZOK ZNI ZRG_d_52 ZRG_d_244 ZRG_d_448 ZRO_d_1384 ZRG_d_1384 ZRG_L_92ab8 ZRG_L_92ebc ZRG_L_9f1f8 ZRG_L_a19f8 ZRG_L_a26d8
  ZRG_L_133528 ZCA_memcpy ZOK_memcpy ZCA_rip ZOK_rip ZB_rip ZIMG. ltac2:(PinC.pin_clear [@segs; @img_lo; @img_hi; @za;
  @d_52; @d_244; @s__ZN6__asan10AsanInitedEv; @s___sanitizer_internal_memcpy; @c_440; @d_448;
  @s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
  @s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; @d_628;
  @s__ZN6__asan23IsInterceptorSuppressedEPKc; @c_644; @c_660;
  @s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE;
  @s___asan_region_is_poisoned; @d_1384; @s__ZN6__asan18ReportGenericErrorEmmmmbmjb; @L_92ab8; @L_92ebc; @L_9f1f8;
  @L_a19f8; @L_a26d8; @L_133528; @c_228_rip; @s__ZN11__sanitizer11mem_is_zeroEPKcm_rip; @d_772_rip; @d_776_rip;
  @s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip; @d_284_m2s_rip; @d_808_rip; @d_288_m2s_rip; @d_156_miz_rip;
  @d_160_miz_rip; @ZCA; @ZOK; @ZNI; @ZRG_d_52; @ZRG_d_244; @ZRG_d_448; @ZRO_d_1384; @ZRG_d_1384; @ZRG_L_92ab8;
  @ZRG_L_92ebc; @ZRG_L_9f1f8; @ZRG_L_a19f8; @ZRG_L_a26d8; @ZRG_L_133528; @ZCA_memcpy; @ZOK_memcpy; @ZCA_rip; @ZOK_rip;
  @ZB_rip; @ZIMG; @m; @RNG; @sp; @RSTK; @SRC; @DST; @SEP; @SEPS; @SEPD; @R1; @R2; @LO; @KLO; @NSZ]). zport_use. intros.
  eapply memcpy_i_body; eassumption. Qed.
End CANSEC1.
End ZPORT.

(** The contract [memcpy_c] of ___interceptor_memcpy over the family's symbol record [SY]: the walk with the record's
    fields, the image's extent 0x10000 .. 0x5f7000 (from [IMG]; [NI]: nothing of the image above it) and the code
    facts at the record's addresses: [CODE] for the interceptor, [CODE_memcpy] for memcpy, [CODE_rip], [CODE_m2s],
    [CODE_miz] for __asan_region_is_poisoned and its two callees (MemToShadow's copy at PoisonShadow + 1276).  The walk
    reads the cells after asan_inited (replace_intrin_cached, kHighMemEnd, kMidMemBeg, kMidMemEnd) at offsets; the
    record's equation facts give them.  [d_<n>] are read-only data the code loads (no symbol). *)
Lemma imc_zimg : (0 <= 0x10000 /\ 0x10000 + (0x5f7000 - 0x10000) <= 0x7fff8000)%Z.
Proof. split; apply Z.leb_le; reflexivity. Qed.

Theorem memcpy_c_w {rc : runConstT} (segs : list Segment) (SY : AsanS.t)
    (d_628 d_1384 d_772 d_776 d_808 d_284 d_288 d_156 d_160 : Z)
    (CODE : code_ok segs (AsanS.s____interceptor_memcpy SY)
      (__interceptor_memcpy_items (AsanS.g__ZN6__asan21replace_intrin_cachedE SY)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x10) (AsanS.s__ZN14__interception11real_memcpyE SY)
         (AsanS.s__ZN6__asan10AsanInitedEv SY) (AsanS.s___sanitizer_internal_memcpy SY)
         (AsanS.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv SY)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY)
         (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
         (AsanS.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE SY) d_628
         (AsanS.s__ZN6__asan23IsInterceptorSuppressedEPKc SY)
         (AsanS.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv SY)
         (AsanS.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE SY)
         (AsanS.s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE
            SY)
         (AsanS.s___asan_region_is_poisoned SY) d_1384 (AsanS.s__ZN6__asan18ReportGenericErrorEmmmmbmjb SY)))
    (CODE_memcpy : code_ok segs (AsanS.s_memcpy SY) MemcpyShared.memcpy_items)
    (CODE_rip : code_ok segs (AsanS.s___asan_region_is_poisoned SY)
      (RipPShared.__asan_region_is_poisoned_items (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x10)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x18)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x20)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x28)
         (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276) (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x8) d_772 d_776
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY) d_808))
    (CODE_m2s : code_ok segs (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276)
      (M2sPShared.m2s_items (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x10)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x18)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x20)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x28)
         (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY + 0x8) d_284 d_288
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)))
    (CODE_miz : code_ok segs (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY)
      (MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items d_156 d_160
         (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)))
    (RO_d_1384 : ro_bytes_b segs d_1384 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true)
    (RG_d_1384 : (0x10000 <= d_1384 /\ d_1384 + 0x1000 <= 0x5f7000)%Z)
    (NI : forall s1 s2 : Z, (0x5f7000 <= s1)%Z -> no_image segs s1 s2)
    (IMG : (AsanS.img_hi segs - AsanS.img_lo segs =? 0x5e7000)%Z = true) :
  ___interceptor_memcpy_c.memcpy.memcpy_c segs SY.
Proof.
  pose proof (proj1 (Z.eqb_eq _ _) IMG) as EI.
  pose proof (AsanS.s__ZN6__asan11kHighMemEndE_rng SY) as RK.
  rewrite <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan11kHighMemEndE SY) in RK.
  unfold ___interceptor_memcpy_c.memcpy.memcpy_c. rewrite EI.
  rewrite <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan10kMidMemBegE SY),
    <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan10kMidMemEndE SY),
    <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan11kHighMemEndE SY),
    <- (AsanS.s__ZN6__asanL11asan_initedE_eq_s__ZN6__asan21replace_intrin_cachedE SY).
  rewrite <- (Z.add_0_r (AsanS.s____interceptor_memcpy SY)).
  exact (memcpy_i_spec segs 0x10000 0x5f7000 (AsanS.s____interceptor_memcpy SY)
    (AsanS.g__ZN6__asan21replace_intrin_cachedE SY) (AsanS.s__ZN14__interception11real_memcpyE SY)
    (AsanS.s__ZN6__asan10AsanInitedEv SY) (AsanS.s___sanitizer_internal_memcpy SY)
    (AsanS.s__ZN11__sanitizer10StackTrace12GetCurrentPcEv SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE SY)
    (AsanS.s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj SY)
    (AsanS.s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE SY) d_628
    (AsanS.s__ZN6__asan23IsInterceptorSuppressedEPKc SY) (AsanS.s__ZN6__asan31HaveStackTraceBasedSuppressionsEv SY)
    (AsanS.s__ZN6__asan22IsStackTraceSuppressedEPKN11__sanitizer10StackTraceE SY)
    (AsanS.s__ZN6__asan39ReportStringFunctionMemoryRangesOverlapEPKcS1_mS1_mPN11__sanitizer18BufferedStackTraceE SY)
    (AsanS.s___asan_region_is_poisoned SY) d_1384 (AsanS.s__ZN6__asan18ReportGenericErrorEmmmmbmjb SY)
    (AsanS.s_memcpy SY) (AsanS.s_memset SY) (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE SY)
    (AsanS.s___asan_shadow_memory_dynamic_address SY) (AsanS.s__ZN6__asanL11asan_initedE SY)
    (AsanS.s__ZN11__sanitizer21common_flags_dont_useE SY) (AsanS.s__ZN6__asan12PoisonShadowEmmh SY + 1276)
    (AsanS.s__ZN11__sanitizer11mem_is_zeroEPKcm SY) d_772 d_776 (AsanS.s__ZN11__sanitizer11CheckFailedEPKciS1_yy SY)
    d_284 d_808 d_288 d_156 d_160 (proj1 CODE) (proj2 CODE) NI (AsanS.g__ZN6__asan21replace_intrin_cachedE_rng SY)
    (AsanS.s__ZN14__interception11real_memcpyE_rng SY) (AsanS.g__ZN11__sanitizer21common_flags_dont_useE_rng SY)
    RO_d_1384 RG_d_1384 (AsanS.s_memcpy_rng SY) (AsanS.s_memset_rng SY)
    (AsanS.s__ZN6__asan28asan_flags_dont_use_directlyE_rng SY) (AsanS.s___asan_shadow_memory_dynamic_address_rng SY)
    (AsanS.s__ZN6__asanL11asan_initedE_rng SY) (AsanS.s__ZN11__sanitizer21common_flags_dont_useE_rng SY)
    (proj1 CODE_memcpy) (proj2 CODE_memcpy) (proj1 CODE_rip) (proj2 CODE_rip)
    (conj RK (conj (proj1 CODE_m2s) (conj (proj2 CODE_m2s) (conj (proj1 CODE_miz) (proj2 CODE_miz))))) imc_zimg).
Qed.
