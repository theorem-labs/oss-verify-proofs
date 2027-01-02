(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: read_i_spec of I_read.v restated for any image and code address (1 function
   stepped by the shared step from code hypotheses; 37 per-build addresses as section variables with range facts), from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/I_read.v (lines 22-322: its definitions,
   tactics and lemmas, read_i_spec among them);
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/RtCells.v (lines 21-23, 25-27, 30:
   rt_got, rt_shbase, rt_inited, rt_layout, rt_real_read), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; the calls of
   TriPShared, SysPShared, RipPShared give their image range and data addresses by unification with the facts passed and
   the range fact by lia; the Requires of the files that load the ASan image (AsanW/AImg, AsanW/RtCells,
   AsanW/F_syscalls, AsanW/F_tryinit, AsanW/F_rip) dropped, so that this file loads no image; imported at their places:
   the modules AImg, F_syscalls of AsanW/KitCore (which hold the names this file used from them); required there:
   Prog/AGen (which they loaded, for the same effects); a Local alias for the tactic ipost, renamed in SysStepF. *)
(* Modified by Theorem Labs, 2026-12: 14 Local redefinitions of tactics from Stdlib's Zify and PreOmega and from
   asan_agrees_alloc_forced_only's Lib/Step.v and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   a qualified name of a module of another merged file starts with that file's name; lines that got too long are broken;
   1 comment is reworded; 1 comment is removed. *)
(* IrdPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypotheses
   hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import ITree Nodes Decode SysStep.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import StrFun.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Import SysStepF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.AsanW Require Import ShadowTac.
Import AsanW.KitCore.F_syscalls.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import LiaTier0U.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps
  SymPort SymAmo SymAmoAdd SymStep1.
Import OffsetPair OffsetLo CodeAt SymStep SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymPort SymAmo SymAmoAdd SymStep1.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require Import SymData SymCall SymRet SymZc SymZb SymAcc SymStore
  SymShadow.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require TriPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require SysPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require M2sPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require MizPShared.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require RipPShared.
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
Import Exc.
Local Ltac ipost segs := asan_agrees_alloc_forced_only.LibA.SysStepF.ipost_SysStepF segs.
Open Scope bv_scope.
Definition __interceptor_read_items (s__ZN6__asan18TryAsanInitFromRtlEv d_52 d_116 c_248 d_256 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned d_360 s__ZN6__asan23IsInterceptorSuppressedEPKc c_384 c_480 d_568 s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z) : list item := [IW 0x81010113; IW 0x7e113423; IW 0x7e813023; IW 0x7c913c23; IW 0x7d213823; IW 0x7d313423; IW 0x7d413023;
   IW 0x7f010413; IW 0xfa010113; IW 0x00060913; IW 0x00058493; IW 0x00050993;
   IJ 1 s__ZN6__asan18TryAsanInitFromRtlEv; IA 11 d_52; IL (load_word 3 13 11) d_52 4; IW 0x00050a13;
   IW 0x00098513; IW 0x00048593; IW 0x00090613; IW 0x000680e7; IW 0x060a0063; IW 0x04a05e63; IW 0xfff4c593;
   IW 0x80040a13; IW 0xfb8a0a13; IW 0x06a5e863; IW 0xfbf50593; IW 0xfc000613; IW 0x0cc5ee63; IA 11 d_116;
   IL (load_word 3 11 11) d_116 4; IW 0x00a486b3; IW 0x0005b603; IW 0x0034d593; IW 0xfff68693; IW 0x0036d713;
   IW 0x00b605b3; IW 0x00e60633; IW 0xff85f713; IW 0xff867793; IW 0x00073703; IW 0x0007b783; IW 0x00e7e733;
   IW 0x14071663; IW 0x06010113; IW 0x7e813083; IW 0x7e013403; IW 0x7d813483; IW 0x7d013903; IW 0x7c813983;
   IW 0x7c013a03; IW 0x7f010113; IW 0x00008067; IW 0x80040593; IW 0xfc858593; IW 0x80040613; IW 0xfb860613;
   IW 0x7ff60993; IW 0x0009b4a3; IW 0x00ba3023; IW 0x000a3423; IW 0x00050913; IJ 1 c_248; IW 0x00050593;
   IA 10 d_256; IL (load_word 3 10 10) d_256 4; IW 0x02154703; IW 0x0089b4a3; IW 0x80040513; IW 0xfb850513;
   IW 0x0ff00793; IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj;
   IW 0x80040613; IW 0xfb860613; IW 0x00048513; IW 0x00090593;
   IJ 1 s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE; IW 0x00090513;
   IW 0xfbf90593; IW 0xfc000613; IW 0xf2c5f6e3; IW 0x00050913; IW 0x00048513; IW 0x00090593;
   IJ 1 s___asan_region_is_poisoned; IW 0x00050493; IW 0x00090513; IW 0xf40486e3; IA 10 d_360;
   IL (addi_word 10 10) d_360 4; IJ 1 s__ZN6__asan23IsInterceptorSuppressedEPKc; IW 0x00050593; IW 0x00090513;
   IW 0xf2059ae3; IJ 1 c_384; IW 0x0a050663; IW 0x80040513; IW 0xfc850513; IW 0x80040593; IW 0xfb858593;
   IW 0x7ff58993; IW 0x0009b4a3; IW 0x00aa3023; IW 0x000a3423; IJ 1 c_248; IW 0x00050593; IA 10 d_256;
   IL (load_word 3 10 10) d_256 4; IW 0x02154703; IW 0x0089b4a3; IW 0x80040513; IW 0xfb850513; IW 0x0ff00793;
   IW 0x00040613; IW 0x00000693; IJ 1 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj; IW 0x80040513;
   IW 0xfb850513; IJ 1 c_480; IW 0x00050593; IW 0x00040993; IW 0x00090513; IW 0xec0590e3; IW 0x0400006f;
   IW 0x00060703; IW 0x0076f693; IW 0x00e037b3; IW 0x00e6a6b3; IW 0x0016c693; IW 0x00d7f6b3; IW 0x00c5fa63;
   IW 0x0005c703; IW 0x00158593; IW 0x00d766b3; IW 0xfec59ae3; IW 0x0ff6f593; IW 0xe80584e3; IW 0xf21ff06f;
   IW 0x00040993; IJ 1 c_248; IA 11 d_568; IL (load_word 3 11 11) d_568 4; IW 0x00ba3023; IW 0x80040613;
   IW 0xfb860613; IW 0x00100713; IW 0x00098593; IW 0x00048693; IW 0x00090793; IW 0x00000813; IW 0x00000893;
   IJ 1 s__ZN6__asan18ReportGenericErrorEmmmmbmjb; IW 0x00090513; IW 0xe45ff06f].
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT.
Variable segs : list Segment.
Variable za : Z.
Variable s__ZN6__asan18TryAsanInitFromRtlEv : Z.
Variable d_52 : Z.
Variable c_248 : Z.
Variable d_256 : Z.
Variable s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj : Z.
Variable s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE : Z.
Variable s___asan_region_is_poisoned : Z.
Variable d_360 : Z.
Variable s__ZN6__asan23IsInterceptorSuppressedEPKc : Z.
Variable c_384 : Z.
Variable c_480 : Z.
Variable d_568 : Z.
Variable s__ZN6__asan18ReportGenericErrorEmmmmbmjb : Z.
Variable L_981bc : Z.
Variable L_9f1f8 : Z.
Variable L_a19f8 : Z.
Variable L_a26d8 : Z.
Variable L_a2c00 : Z.
Variable L_133528 : Z.
Variable L_5c4050 : Z.
Variable L_5d4050 : Z.
Variable c_128_tri : Z.
Variable za_sret_read : Z.
Variable za_open_read : Z.
Variable za_scp_read : Z.
Variable za_sccp_read : Z.
Variable za_errl_read : Z.
Variable za_aioc_read : Z.
Variable c_224_open_read : Z.
Variable got_ssp_read : Z.
Variable ssp_guard_read : Z.
Variable c_228_rip : Z.
Variable s__ZN11__sanitizer11mem_is_zeroEPKcm_rip : Z.
Variable d_772_rip : Z.
Variable d_776_rip : Z.
Variable s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip : Z.
Variable d_284_m2s_rip : Z.
Hypothesis ZCA : code_at segs za (fill za (__interceptor_read_items s__ZN6__asan18TryAsanInitFromRtlEv d_52 (d_256 + 0x10) c_248 d_256 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned d_360 s__ZN6__asan23IsInterceptorSuppressedEPKc c_384 c_480 d_568 s__ZN6__asan18ReportGenericErrorEmmmmbmjb)).
Hypothesis ZOK : items_okb za 0 (__interceptor_read_items s__ZN6__asan18TryAsanInitFromRtlEv d_52 (d_256 + 0x10) c_248 d_256 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned d_360 s__ZN6__asan23IsInterceptorSuppressedEPKc c_384 c_480 d_568 s__ZN6__asan18ReportGenericErrorEmmmmbmjb) = true.
Hypothesis ZNI : forall s1 s2 : Z, (0x5f7000 <= s1)%Z -> no_image segs s1 s2.
Hypothesis ZRG_d_52 : (0x10000 <= d_52 /\ d_52 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_d_256 : (0x10000 <= d_256 /\ d_256 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRO_d_568 : ro_bytes_b segs d_568 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true.
Hypothesis ZRG_d_568 : (0x10000 <= d_568 /\ d_568 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_981bc : (0x10000 <= L_981bc /\ L_981bc + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_9f1f8 : (0x10000 <= L_9f1f8 /\ L_9f1f8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a19f8 : (0x10000 <= L_a19f8 /\ L_a19f8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a26d8 : (0x10000 <= L_a26d8 /\ L_a26d8 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_a2c00 : (0x10000 <= L_a2c00 /\ L_a2c00 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_133528 : (0x10000 <= L_133528 /\ L_133528 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_5c4050 : (0x10000 <= L_5c4050 /\ L_5c4050 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZRG_L_5d4050 : (0x10000 <= L_5d4050 /\ L_5d4050 + 0x1000 <= 0x5f7000)%Z.
Hypothesis ZOD_0 : (d_52 + 0x8 <= L_a2c00)%Z.
Hypothesis ZOD_1 : (d_256 + 0x30 <= L_a2c00)%Z.
Hypothesis ZOD_2 : (L_a19f8 + 0x8 <= L_a2c00)%Z.
Hypothesis ZOD_3 : (L_a26d8 + 0x20 <= L_a2c00)%Z.
Hypothesis ZOD_4 : (L_a2c00 + 0x4 <= L_5c4050)%Z.
Hypothesis ZCA_tri : code_at segs s__ZN6__asan18TryAsanInitFromRtlEv (fill s__ZN6__asan18TryAsanInitFromRtlEv (TriPShared._ZN6__asan18TryAsanInitFromRtlEv_items L_a26d8 c_128_tri)).
Hypothesis ZOK_tri : items_okb s__ZN6__asan18TryAsanInitFromRtlEv 0 (TriPShared._ZN6__asan18TryAsanInitFromRtlEv_items L_a26d8 c_128_tri) = true.
Hypothesis ZCA_read : code_at segs L_981bc (fill L_981bc (SysPShared.read_items za_scp_read za_sret_read)).
Hypothesis ZOK_read : items_okb L_981bc 0 (SysPShared.read_items za_scp_read za_sret_read) = true.
Hypothesis ZB_read : zbundle ((code_at segs za_sret_read (fill za_sret_read (SysPShared.__syscall_ret_items za_errl_read))) /\ (items_okb za_sret_read 0 (SysPShared.__syscall_ret_items za_errl_read) = true) /\ (code_at segs (L_981bc - 0xe0) (fill (L_981bc - 0xe0) (SysPShared.close_items za_aioc_read za_scp_read za_sret_read))) /\ (items_okb (L_981bc - 0xe0) 0 (SysPShared.close_items za_aioc_read za_scp_read za_sret_read) = true) /\ (code_at segs za_open_read (fill za_open_read (SysPShared.open_items got_ssp_read za_scp_read za_sret_read c_224_open_read))) /\ (items_okb za_open_read 0 (SysPShared.open_items got_ssp_read za_scp_read za_sret_read c_224_open_read) = true) /\ (code_at segs za_scp_read (fill za_scp_read (SysPShared.syscall_cp_items za_sccp_read))) /\ (items_okb za_scp_read 0 (SysPShared.syscall_cp_items za_sccp_read) = true) /\ (code_at segs za_sccp_read (fill za_sccp_read SysPShared.sccp_items)) /\ (items_okb za_sccp_read 0 SysPShared.sccp_items = true) /\ (code_at segs za_errl_read (fill za_errl_read SysPShared.errno_location_items)) /\ (items_okb za_errl_read 0 SysPShared.errno_location_items = true) /\ (code_at segs za_aioc_read (fill za_aioc_read SysPShared.aio_close_items)) /\ (items_okb za_aioc_read 0 SysPShared.aio_close_items = true) /\ ((0x10000 <= got_ssp_read /\ got_ssp_read + 0x1000 <= 0x5f7000)%Z) /\ ((0x10000 <= ssp_guard_read /\ ssp_guard_read + 0x1000 <= 0x5f7000)%Z) /\ ((got_ssp_read + 0x8 <= ssp_guard_read)%Z)).
Hypothesis ZCA_rip : code_at segs s___asan_region_is_poisoned (fill s___asan_region_is_poisoned (RipPShared.__asan_region_is_poisoned_items (d_256 + 0x10) (d_256 + 0x18) (d_256 + 0x20) (d_256 + 0x28) c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_256 + 0x8) d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip 0x1535e)).
Hypothesis ZOK_rip : items_okb s___asan_region_is_poisoned 0 (RipPShared.__asan_region_is_poisoned_items (d_256 + 0x10) (d_256 + 0x18) (d_256 + 0x20) (d_256 + 0x28) c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_256 + 0x8) d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip 0x1535e) = true.
Hypothesis ZB_rip : zbundle (((0x10000 <= (L_a26d8 + 0x8) /\ (L_a26d8 + 0x8) + 0x1000 <= 0x5f7000)%Z) /\ (code_at segs c_228_rip (fill c_228_rip (M2sPShared.m2s_items (d_256 + 0x10) (d_256 + 0x18) (d_256 + 0x20) (d_256 + 0x28) (d_256 + 0x8) d_284_m2s_rip 0x16f3a s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb c_228_rip 0 (M2sPShared.m2s_items (d_256 + 0x10) (d_256 + 0x18) (d_256 + 0x20) (d_256 + 0x28) (d_256 + 0x8) d_284_m2s_rip 0x16f3a s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true) /\ (code_at segs s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (fill s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items 0x134c6 0x183fe s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb s__ZN11__sanitizer11mem_is_zeroEPKcm_rip 0 (MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items 0x134c6 0x183fe s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true)).
Definition zc_tri := @TriPShared.tryinit_spec segs _ _ s__ZN6__asan18TryAsanInitFromRtlEv L_a26d8 c_128_tri ZCA_tri
  ZOK_tri ZRG_L_a26d8 ltac:(lia).
Definition zc_read := ltac:(let H := fresh "H" in pose proof (@SysPShared.read_spec segs _ _ za_sret_read L_981bc
  (L_981bc - 0xe0) za_open_read za_scp_read za_sccp_read za_errl_read za_aioc_read c_224_open_read got_ssp_read
  ssp_guard_read (proj1 ZB_read) (proj1 (proj2 ZB_read)) ZCA_read ZOK_read (proj1 (proj2 (proj2 ZB_read))) (proj1 (proj2
  (proj2 (proj2 ZB_read)))) (proj1 (proj2 (proj2 (proj2 (proj2 ZB_read))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2
  ZB_read)))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZB_read))))))) (proj1 (proj2 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 ZB_read)))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZB_read)))))))))
  (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZB_read)))))))))) (proj1 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZB_read))))))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 (proj2 (proj2 ZB_read)))))))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 (proj2 ZB_read))))))))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 (proj2 ZB_read)))))))))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZB_read))))))))))))))) (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZB_read)))))))))))))))) (proj2 (proj2 (proj2 (proj2
  (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 ZB_read))))))))))))))))
  ltac:(lia)) as H; zc_norm H; exact H).
Definition zc_rip := ltac:(let H := fresh "H" in pose proof (@RipPShared.rip_spec segs _ _ s___asan_region_is_poisoned
  c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
  0x1535e d_256 L_9f1f8 L_a19f8 (L_a26d8 + 0x8) L_133528 d_284_m2s_rip _ _ _ ZCA_rip ZOK_rip ZRG_d_256 ZRG_L_9f1f8
  ZRG_L_a19f8 (proj1 ZB_rip) ZRG_L_133528 (proj1 (proj2 ZB_rip)) (proj1 (proj2 (proj2 ZB_rip))) (proj1 (proj2 (proj2
  (proj2 ZB_rip)))) (proj2 (proj2 (proj2 (proj2 ZB_rip)))) ltac:(lia)) as H; zc_norm H; exact H).
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, s__ZN6__asan18TryAsanInitFromRtlEv, d_52, c_248, d_256, s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj, s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE, s___asan_region_is_poisoned, d_360, s__ZN6__asan23IsInterceptorSuppressedEPKc, c_384, c_480, d_568, s__ZN6__asan18ReportGenericErrorEmmmmbmjb, L_981bc, L_9f1f8, L_a19f8, L_a26d8, L_a2c00, L_133528, L_5c4050, L_5d4050, c_128_tri, za_sret_read, za_open_read, za_scp_read, za_sccp_read, za_errl_read, za_aioc_read, c_224_open_read, got_ssp_read, ssp_guard_read, c_228_rip, s__ZN11__sanitizer11mem_is_zeroEPKcm_rip, d_772_rip, d_776_rip, s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip, d_284_m2s_rip, ZCA, ZOK, ZNI, ZRG_d_52, ZRG_d_256, ZRO_d_568, ZRG_d_568, ZRG_L_981bc, ZRG_L_9f1f8, ZRG_L_a19f8, ZRG_L_a26d8, ZRG_L_a2c00, ZRG_L_133528, ZRG_L_5c4050, ZRG_L_5d4050, ZOD_0, ZOD_1, ZOD_2, ZOD_3, ZOD_4, ZCA_tri, ZOK_tri, ZCA_read, ZOK_read, ZB_read, ZCA_rip, ZOK_rip, ZB_rip) as ZU; clear ZU.
Local Ltac zstep ::= try ret_norm; pcnorm; first [ sstep8c ZCA ZOK | sym_ro d_568 0xaaaaaaaaaaaaaaaa%Z ZRO_d_568; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __interceptor_read_items : simpl never.
Local Arguments TriPShared._ZN6__asan18TryAsanInitFromRtlEv_items : simpl never.
Local Arguments SysPShared.read_items : simpl never.
Local Arguments SysPShared.__syscall_ret_items : simpl never.
Local Arguments SysPShared.close_items : simpl never.
Local Arguments SysPShared.open_items : simpl never.
Local Arguments SysPShared.syscall_cp_items : simpl never.
Local Arguments SysPShared.sccp_items : simpl never.
Local Arguments SysPShared.errno_location_items : simpl never.
Local Arguments SysPShared.aio_close_items : simpl never.
Local Arguments RipPShared.__asan_region_is_poisoned_items : simpl never.
Local Arguments M2sPShared.m2s_items : simpl never.
Local Arguments MizPShared._ZN11__sanitizer11mem_is_zeroEPKcm_items : simpl never.
Local Ltac StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | sym_ro d_568 0xaaaaaaaaaaaaaaaa%Z ZRO_d_568; sstep8_1 ZCA ZOK ].
Local Notation rt_got m :=
  (rw_cells segs m d_256 [C8 (Z_to_bv 64 L_133528); C8 (Z_to_bv 64 L_9f1f8); C8 (Z_to_bv 64 L_a19f8);
                              C8 (Z_to_bv 64 (L_a26d8 + 0x10)); C8 (Z_to_bv 64 (L_a26d8 + 0x18)); C8 (Z_to_bv 64 (L_a26d8 + 0x8))]).
Local Notation rt_shbase m := (rw_cells segs m L_a19f8 [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_inited m := (rw_cells segs m L_a26d8 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Notation rt_layout m := (rw_cells segs m (L_a26d8 + 0x8) [C8 (Z_to_bv 64 0x7fffffffffff); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Notation rt_real_read m := (rw_cells segs m d_52 [C8 (Z_to_bv 64 L_981bc)]).
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.
Local Ltac acc_hint ::= first [ acc_zrg | acc_hint_shadow2 ].
Local Ltac addr_eq_tac ::= addr_eq_tac_fast.

Section CANSEC1. Context {rc : runConstT}.
Definition read_i_post (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (B : Z) (n : nat) (junk : list byte) (errv : word) (lo : Z) (m : word -> option byte)
    (a : read_ans) (RNG' : footprint) : machine_state -> Prop :=
  fun ms' => RNG' = RNG /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (read_ret a) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom segs)
    /\ munch [(bv_unsigned sp - 2208, bv_unsigned sp); (B, B + Z.of_nat n); (errno_addr tp, errno_addr tp + 4)]%Z m m'
    /\ wmono segs m m' /\ mem_inv segs m'
    /\ stk segs m' lo (bv_unsigned sp)
    /\ match a with
       | RdErr e => rw_cells segs m' B [CB n junk]
                    /\ rw_cells segs m' (errno_addr tp) [C4 (Z_to_bv 64 e)] /\ (1 <= e <= 4095)%Z
       | RdData bs => rw_cells segs m' B [CB (length bs) bs; CB (n - length bs) (skipn (length bs) junk)]
                      /\ rw_cells segs m' (errno_addr tp) [C4 errv] /\ (length bs <= n)%nat
       end.

Section Proofs.
  Variables (RNG : footprint)
            (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
            (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z)
            (fd count : Z) (junk : list byte) (errv : word) (RLO2 RHI2 : Z).
  Notation B := (bv_unsigned a1).
  Notation W := [(bv_unsigned sp + -2208, bv_unsigned sp); (bv_unsigned a1, bv_unsigned a1 + count); (errno_addr tp, errno_addr tp + 4)]%Z.
  Hypothesis MI : mem_inv segs m.
  Hypothesis ST : stk segs m lo (bv_unsigned sp).
  Hypothesis LO : (lo <= bv_unsigned sp - 2208)%Z.
  Hypothesis KLO : (KHIGH <= lo)%Z.
  Hypothesis GOT : rt_got m.
  Hypothesis SHB : rt_shbase m.
  Hypothesis INI : rt_inited m.
  Hypothesis LAY : rt_layout m.
  Hypothesis REAL : rt_real_read m.
  Hypothesis DST : rw_cells segs m B [CB (Z.to_nat count) junk].
  Hypothesis ERR : rw_cells segs m (errno_addr tp) [C4 errv].
  Hypothesis A0 : a0 = Z_to_bv 64 fd.
  Hypothesis A2 : a2 = Z_to_bv 64 count.
  Hypothesis FD : (3 <= fd < 2^32)%Z.
  Hypothesis CNT : (1 <= count <= 16777216)%Z.
  Hypothesis BHI : (0x5f7000 <= B \/ (L_5c4050 <= B /\ B + count <= L_5d4050 /\ B + count <= errno_addr tp))%Z.
  Hypothesis SEPD : (B + count <= lo)%Z.
  Hypothesis SEPE : (L_a2c00 <= errno_addr tp /\ errno_addr tp + 4 <= 0x5f7000)%Z.
  Hypothesis TP : (164 <= bv_unsigned tp)%Z.
  Hypothesis APPD : app_blk B (B + count).
  Hypothesis UDST : unpoisoned m B (B + count).
  Hypothesis R2 : (RLO2 <= B /\ B + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z.
  Hypothesis WR2 : wr_at segs m (shad RLO2) (shad RHI2 - shad RLO2).
  Hypothesis RI : rng_aimg RNG.
  Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
  Hypothesis RERR : rng RNG (errno_addr tp) 4.
  Hypothesis RD : rng RNG B count.
  Hypothesis RSH2 : rng RNG (shad RLO2) (shad RHI2 - shad RLO2).

  Notation POST := (read_i_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m).

  Definition INV2 (bs : list byte) (mc : word -> option byte) : Prop :=
    rw_cells segs mc (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra]
    /\ stk segs mc lo (bv_unsigned sp + -2128)
    /\ stk segs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -48)
    /\ munch W m mc
    /\ wmono segs m mc /\ mem_inv segs mc
    /\ rt_got mc /\ rt_shbase mc /\ rt_inited mc /\ rt_layout mc /\ rt_real_read mc
    /\ unpoisoned mc B (B + count)
    /\ wr_at segs mc (shad RLO2) (shad RHI2 - shad RLO2)
    /\ rw_cells segs mc B [CB (length bs) bs; CB (Z.to_nat count - length bs) (skipn (length bs) junk)]
    /\ rw_cells segs mc (errno_addr tp) [C4 errv]
    /\ (length bs <= Z.to_nat count)%nat.

  Definition BND : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ KHIGH <= lo /\ 1 <= count <= 16777216
     /\ L_5c4050 <= B /\ (0x5f7000 <= B \/ B + count <= L_5d4050 /\ B + count <= errno_addr tp) /\ B + count <= lo /\ B + count + 8 <= KEND
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad B /\ shad (B + count - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr B 3 < 2^44
     /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO2 <= B /\ B + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0
     /\ L_a2c00 <= errno_addr tp /\ errno_addr tp + 4 <= 0x5f7000)%Z.

  Lemma BND_ok : BND.
  Proof.
    unfold BND. destruct ST as (L0 & _). destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R2 as R2'. unfold sf_hide in R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF.
    Z.div_mod_to_equations. nia.
  Qed.

  Ltac acc_facts Bf ::= pose proof BND_ok as Bf; unfold BND, KHIGH, KEND in Bf.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ 17594333495296 <= lo /\ 1 <= count <= 16777216 /\ L_5c4050 <= B /\ (0x5f7000 <= B \/ B + count <= L_5d4050 /\ B + count <= errno_addr tp) /\ B + count <= lo
     /\ B + count + 8 <= 2^47 /\ 0 <= Z.shiftr B 3 < 2^44
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad B /\ shad (B + count - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296
     /\ L_a2c00 <= errno_addr tp /\ errno_addr tp + 4 <= 0x5f7000)%Z.
  Lemma BL_ok : BL. Proof. pose proof BND_ok as Bf. unfold BND, KHIGH, KEND in Bf. unfold BL. lia. Qed.

  Ltac inv_open H :=
    destruct H as (FR & ST1 & STP & MU1 & WM1 & MI1 & GOT1 & SHB1 & INI1 & LAY1 & REAL1 & UD1 & WR21 & BUF1 & ERR1 & LENB).

  Ltac prep IV :=
    pose proof IV as IV0; inv_open IV;
    let Bl := fresh "BL" in pose proof BL_ok as Bl; unfold BL in Bl;
    assert (RSTK' : rng RNG (bv_unsigned sp + -2208) 2208) by (eapply rng_sub'; [exact RSTK| lia]);
    change (?P) with (sf_hide P) in DST; change (?P) with (sf_hide P) in ERR; change (?P) with (sf_hide P) in R2;
    change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.

  Lemma inv2_of : forall bs mc,
    rw_cells segs mc (bv_unsigned sp + -48) [C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra] ->
    stk segs mc lo (bv_unsigned sp + -2128) ->
    stk segs mc (bv_unsigned sp + -2128) (bv_unsigned sp + -48) ->
    munch W m mc -> wmono segs m mc -> mem_inv segs mc ->
    rt_got mc -> rt_shbase mc -> rt_inited mc -> rt_layout mc -> rt_real_read mc ->
    rw_cells segs mc B [CB (length bs) bs; CB (Z.to_nat count - length bs) (skipn (length bs) junk)] ->
    rw_cells segs mc (errno_addr tp) [C4 errv] -> (length bs <= Z.to_nat count)%nat ->
    INV2 bs mc.
  Proof.
    intros bs mc FR ST1 STP MU1 WM1 MI1 G1 G3 G4 G5 G6 BUF1 ERR1 LENB. pose proof BND_ok as Bf. unfold BND, KHIGH, KEND in Bf.
    split; [exact FR|]. repeat (split; [assumption|]).
    assert (SS : (shad (B + count - 1) + 1 <= 17594333495296 /\ 2147450880 <= shad B /\
                  (B + count <= shad B \/ shad (B + count - 1) + 1 <= B))%Z).
    { pose proof APPD as [_ AD]. unfold KLOW, KHIGH, KEND in AD. rewrite !shad_div. unfold ASHOFF. Z.div_mod_to_equations. lia. }
    split. { eapply unpoisoned_munch; [exact UDST | exact MU1 |]. cbn [disjoint_from]. lia. }
    split. { eapply wr_at_transport; eassumption. }
    repeat (split; [assumption|]). assumption.
  Qed.

  Lemma LX : forall bs mc x1 x5 x6 x7 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x28 x29 x30 x31,
    INV2 bs mc ->
    evtF segs RNG (POST (RdData bs) RNG)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp x9 (Z_to_bv 64 (Z.of_nat (length bs))) x11 x12 x13 x14 x15 x16 x17
               x18 x19 x20 s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0xb0)) fc None mc (seg_rom segs)).
  Proof.
    intros until x31. intros IV. prep IV.
    do 9 zstep.
    pose proof (stk_merge segs _ _ _ _ ST1 STP ltac:(lia)) as ST1'. clear ST1 STP.
    release_frame FR ST1' (bv_unsigned sp). unfold read_i_post. rewrite (Z2Nat.id count) by lia. finish.
  Qed.

  Lemma LSL : forall bs mc (k : nat) (c : Z) x1 x5 x6 x7 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31,
    INV2 bs mc -> (1 <= Z.of_nat (length bs) <= 64)%Z ->
    Z.to_nat (shad (B + Z.of_nat (length bs) - 1) - c) = k -> (shad B <= c < shad (B + Z.of_nat (length bs) - 1))%Z ->
    evtF segs RNG (POST (RdData bs) RNG)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp a1 (Z_to_bv 64 (Z.of_nat (length bs)))
               (Z_to_bv 64 c) (Z_to_bv 64 (2147450880 + Z.shiftr (B + Z.of_nat (length bs) + -1) 3)) (Z_to_bv 64 0) x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 (bv_unsigned sp + -2120)) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x214)) fc None mc (seg_rom segs)).
  Proof.
    intros until x31. intros IV N1 Hk Hc. prep IV.
    pose proof (shad_mono (B + Z.of_nat (length bs) - 1) (B + count - 1) ltac:(lia)) as SM.
    revert c x14 Hk Hc. induction k as [|k IH]; intros c x14 Hk Hc; [exfalso; lia|].
    assert (SL : (shad (B + Z.of_nat (length bs) - 1) = 2147450880 + Z.shiftr (B + Z.of_nat (length bs) + -1) 3)%Z)
      by (unfold shad, ASHOFF; f_equal; f_equal; lia).
    pose proof (unpoisoned_full_rd segs mc B (B + count) c UD1 ltac:(lia)
                  ltac:(rewrite !shad_div in Hc; unfold ASHOFF in *; Z.div_mod_to_equations; lia)) as RDc.
    zstep. cbv beta. zsimp. zstep. zstep. fold_lits. zstep. if_cases K; zify_cond K.
    - apply IH; lia.
    - zstep. zstep. if_cases K'; zify_cond K'. 2:{ exfalso. clear - K'. cbv in K'. lia. }
      eapply LX; eassumption.
  Qed.

  Lemma LSS : forall bs mc x1 x5 x6 x7 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31,
    INV2 bs mc -> (1 <= Z.of_nat (length bs) <= 64)%Z ->
    evtF segs RNG (POST (RdData bs) RNG)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp a1 (Z_to_bv 64 (Z.of_nat (length bs)))
               (Z_to_bv 64 (2147450880 + Z.shiftr B 3)) (Z_to_bv 64 (2147450880 + Z.shiftr (B + Z.of_nat (length bs) + -1) 3))
               (Z_to_bv 64 (B + Z.of_nat (length bs) + -1)) x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 (bv_unsigned sp + -2120)) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x1f8)) fc None mc (seg_rom segs)).
  Proof.
    intros until x31. intros IV N1. prep IV.
    pose proof (shad_mono (B + Z.of_nat (length bs) - 1) (B + count - 1) ltac:(lia)) as SM.
    pose proof (shad_mono B (B + Z.of_nat (length bs) - 1) ltac:(lia)) as SM2.
    destruct (unpoisoned_check_rd segs mc B (B + count) (B + Z.of_nat (length bs) + -1) 1 UD1 ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(Z.div_mod_to_equations; lia)) as (b2 & RD2 & CK2).
    unfold shad, ASHOFF in RD2. pose proof (sval_range b2) as SR2.
    zstep. rewrite sxb_sval. do 5 zstep.
    rewrite land7_mod. rewrite (aip_zero ((B + Z.of_nat (length bs) + -1) mod 8) (sval b2)) by (Z.div_mod_to_equations; lia).
    zstep. if_cases K6; zify_cond K6.
    - zstep. zstep. if_cases K7; zify_cond K7. 2:{ exfalso. clear - K7. cbv in K7. lia. }
      eapply LX; eassumption.
    - eapply LSL; [exact IV0 | assumption | reflexivity |].
      unfold shad, ASHOFF in K6 |- *. rewrite !Z.shiftr_div_pow2 in K6 |- * by lia. change (2^3)%Z with 8%Z in K6 |- *.
      Z.div_mod_to_equations; lia.
  Qed.

  Lemma LC : forall bs mc x1 x5 x6 x7 x11 x12 x13 x14 x15 x16 x17 x18 x19 x28 x29 x30 x31,
    INV2 bs mc ->
    evtF segs RNG (POST (RdData bs) RNG)
      (MS (mkR x1 (Z_to_bv 64 (bv_unsigned sp + -2128)) gp tp x5 x6 x7 sp a1 (Z_to_bv 64 (Z.of_nat (length bs)))
               x11 x12 x13 x14 x15 x16 x17
               x18 x19 (Z_to_bv 64 1) s5 s6 s7 s8 s9 s10 s11 x28 x29 x30 x31)
          F (Z_to_bv 64 (za + 0x50)) fc None mc (seg_rom segs)).
  Proof.
    intros until x31. intros IV. prep IV.
    assert (Rr : (0 <= Z.of_nat (length bs) <= count)%Z) by lia.
    zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
    zstep. if_cases KZ; zify_lts KZ.
    { eapply LX; eassumption. }
    assert (R1' : (1 <= Z.of_nat (length bs))%Z) by lia.
    zstep. rewrite zb_lxor_ones by lia. zstep. zstep. zstep. if_cases K1; zify_cond K1. { exfalso. lia. }
    zstep. zstep. zstep. if_cases K2; zify_cond K2.
    -
      do 4 zstep.
      unfold sf_hide in DST.
      pose proof (shad_mono (B + Z.of_nat (length bs) - 1) (B + count - 1) ltac:(lia)) as SM.
      call_entry ZCA_rip; call_sp zc_rip;
        [ exact MI1 | exact ST1 | lia | unfold KHIGH; lia | exact GOT1 | exact SHB1 | exact LAY1
        | zsimp; eapply app_blk_sub; [exact APPD | lia | lia | lia]
        | zsimp; eapply unpoisoned_sub; [exact UD1 | lia | lia]
        | zsimp; lia
        | eapply rng_sub'; [exact RSTK | lia] | ].
      do 3 zstep. if_cases K4; zify_cond K4. 2:{ exfalso. clear -K4. cbv in K4. lia. }
      eapply LX; eapply inv2_of; eassumption.
    -
      assert (N1 : (Z.of_nat (length bs) <= 64)%Z) by (clear - K2 Rr R1' BL0; Z.div_mod_to_equations; lia).
      do 11 zstep.
      change 18446744073709551608%Z with (2^64 - 2^3)%Z. rewrite !land_align_down by lia. zsimp.
      unfold sf_hide in R2.
      destruct (shadow_probe8 segs mc RLO2 RHI2 B WR21 ltac:(apply ZNI; pose proof BND_ok as Bf; unfold BND in Bf; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w1 P1].
      destruct (shadow_probe8 segs mc RLO2 RHI2 (B + Z.of_nat (length bs) + -1) WR21
                  ltac:(apply ZNI; pose proof BND_ok as Bf; unfold BND in Bf; lia)
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(unfold KEND in R2; lia)) as [w2 P2].
      unfold ASHOFF in P1, P2.
      do 4 zstep. if_cases K5; zify_cond K5.
      + eapply LSS; [eassumption | lia].
      + eapply LX; eassumption.
  Qed.

  Lemma read_i_body :
    implA segs RNG (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
          (epostF (read_i_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
  Proof.
    pose proof (munch_refl W m) as MU. pose proof (wmono_refl segs m) as WM.
    pose proof BL_ok as BL0. unfold BL in BL0.
    assert (RSTK' : rng RNG (bv_unsigned sp + -2208) 2208) by (eapply rng_sub'; [exact RSTK| lia]).
    assert (LO' : (lo <= bv_unsigned sp - 2128)%Z) by lia.
    change (?P) with (sf_hide P) in R2; change (?P) with (sf_hide P) in LO; change (?P) with (sf_hide P) in KLO.
    pose proof ST as ST0. change (?P) with (sf_hide P) in ST. change (?P) with (sf_hide P) in WR2.
    pose proof DST as DST0. change (?P) with (sf_hide P) in DST. pose proof ERR as ERR0. change (?P) with (sf_hide P) in ERR.
    rewrite A0, A2.
    iprefix.
    carve_frame 48%nat ST0.
    destruct (stk_split segs _ lo (bv_unsigned sp + -2128) (bv_unsigned sp + -48) ST0 ltac:(lia)) as [ST0' STP]. clear ST0. rename ST0' into ST0.
    do 9 zstep. do 3 zstep. zstep.
    call_entry ZCA_tri; call_sp zc_tri; [ assumption | exact ST0 | lia | unfold KHIGH; lia | assumption | eapply rng_sub'; [exact RSTK | lia] | ].
    do 6 zstep. zstep.
    name_sp sp (-2128)%Z.
    Local Ltac usp := match goal with H : bv_unsigned _ = (bv_unsigned sp + -2128)%Z |- _ => rewrite H end.
    call_entry ZCA_read; icallk zc_read;
      [ usp; eassumption | eassumption | eassumption | assumption | reflexivity | reflexivity | lia | lia | lia | lia | lia | lia | lia | lia
      | usp; eapply rng_sub'; [exact RSTK | lia] | ].
    ipost segs. unname_sp.
    lazymatch goal with P : context [match ?a with RdErr _ => _ | RdData _ => _ end] |- _ => rename P into RP end.
    destruct ans as [e|bs]; cbn [read_ret SysPShared.read_ret].
    -
      destruct RP as (BUFe & ERRe & He).
      zstep. if_cases K0; zify_cond K0. { exfalso. clear - K0. cbv in K0. lia. }
      zstep. if_cases KZ; zify_lts KZ. 2:{ exfalso. clear - KZ. lia. }
      do 9 zstep.
      lazymatch goal with ST2 : stk segs _ lo _, SP2 : stk segs _ (bv_unsigned sp + -2128)%Z _ |- _ =>
        pose proof (stk_merge segs _ _ _ _ ST2 SP2 ltac:(lia)) as ST2'; clear ST2 SP2; release_frame FR ST2' (bv_unsigned sp) end.
      unfold read_i_post. rewrite (Z2Nat.id count) by lia. finish; lia.
    -
      destruct RP as (BUF1 & ERR1 & LENB).
      ret_norm; eapply LC. eapply inv2_of; try eassumption.
  Qed.
End Proofs.

Lemma read_i_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (fd count : Z) (junk : list byte) (errv : word) (RLO2 RHI2 : Z),
  mem_inv segs m ->
  stk segs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - 2208)%Z -> (KHIGH <= lo)%Z ->
  rt_got m -> rt_shbase m -> rt_inited m -> rt_layout m -> rt_real_read m ->
  rw_cells segs m (bv_unsigned a1) [CB (Z.to_nat count) junk] ->
  rw_cells segs m (errno_addr tp) [C4 errv] ->
  a0 = Z_to_bv 64 fd -> a2 = Z_to_bv 64 count ->
  (3 <= fd < 2^32)%Z -> (1 <= count <= 16777216)%Z ->
  (0x5f7000 <= bv_unsigned a1 \/ (L_5c4050 <= bv_unsigned a1 /\ bv_unsigned a1 + count <= L_5d4050 /\ bv_unsigned a1 + count <= errno_addr tp))%Z -> (bv_unsigned a1 + count <= lo)%Z ->
  (L_a2c00 <= errno_addr tp /\ errno_addr tp + 4 <= 0x5f7000)%Z -> (164 <= bv_unsigned tp)%Z ->
  app_blk (bv_unsigned a1) (bv_unsigned a1 + count) ->
  unpoisoned m (bv_unsigned a1) (bv_unsigned a1 + count) ->
  (RLO2 <= bv_unsigned a1 /\ bv_unsigned a1 + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0 /\ 0 <= RLO2 /\ RHI2 <= KEND)%Z ->
  wr_at segs m (shad RLO2) (shad RHI2 - shad RLO2) ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG (errno_addr tp) 4 -> rng RNG (bv_unsigned a1) count ->
  rng RNG (shad RLO2) (shad RHI2 - shad RLO2) ->
  implA segs RNG (enode (NRead fd (bv_unsigned a1) count) (dec_read (bv_unsigned a1) count))
        (epostF (read_i_post RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (bv_unsigned a1) (Z.to_nat count) junk errv lo m))
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 (za + 0x0)) fc None m (seg_rom segs)).
Proof. zport_use. intros. eapply read_i_body; eassumption. Qed.
End CANSEC1.
End ZPORT.
