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
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/zshared/IrdPShared.v, SHA-256
   b254e36e8b4f3b9d77782cd7cabe3f2a473388ec9f8cf52d2c7283c49a5e8ee5; the end of the image is a variable or a field, not
   a number; addresses of read-only data became variables that each build's file fills; without its lists of instruction
   words, which have a file of their own; a name that holds an address says this target's symbol and offset; names of
   files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: with text from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/C7_2_general.v, SHA-256
   4b555005ac902bb4e23f8cbd8290ff06fd6474d0d981ecdb6de493f37a903265; loads and names of other files brought up to date.
   *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/zshared/IrdPShared.v,
   SHA-256 1fe17d6224b8d40fc0b10576f31e4f23747a06dd3e68ee4bb9afa63fcdd34f6c; with the module paths of this target. *)
(* IrdPShared.v (shared walk): the proofs hold for any image [segs] and base address [za] where the code hypotheses
   hold; zstep is the shared step. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ImgTop.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  StrFun.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Import Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF.
Import NodesAAndSysStepF.SysStepF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require KitCore.
Import AsanW.KitCore.AImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require
  AFreeModelAnd4More.
Import AFreeModelAnd4More.ShadowTac.
Import AsanW.KitCore.F_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw.
Import STRW_memsetAndRunDraw.RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Import WalkAndLiaTier0U.LiaTier0U.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SymStepAndSymAcc
  SharedWalkSteps SymAmoAddAnd5More SymAmo.
Import OffsetPairAnd3More.OffsetPair OffsetPairAnd3More.OffsetLo OffsetPairAnd3More.CodeAt SymStepAndSymAcc.SymStep
  SharedWalkSteps.SymLo SharedWalkSteps.SymFast SharedWalkSteps.SymStep2
  SymAmoAddAnd5More.SymPort SymAmo SymAmoAddAnd5More.SymAmoAdd SymAmoAddAnd5More.SymStep1.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.A.Prog Require AGen.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require KitCore.
Import zshared.KitCore.ZAKitQ zshared.KitCore.ZAKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SymPlainAnd3More SymRet SymZc
  SymShadowAnd2More.
Import SymPlainAnd3More.SymData SymPlainAnd3More.SymCall SymRet SymZc OffsetPairAnd3More.SymZb SymStepAndSymAcc.SymAcc
  SymAmoAddAnd5More.SymStore SymShadowAnd2More.SymShadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require MizPSharedAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require SysPShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require M2sPShared.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require ImsPSharedAndRipPShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require P3CodeAnd17More.
Export P3CodeAnd17More.IrdPSharedCode.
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
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Stdlib.micromega.Lia.lia ::= lia_tier0u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.tlia ::=
  tlia_u.
Local Ltac OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.StoreFast.lia3 ::=
  lia3_u.
Import ListNotations.
Import Exc.
Local Ltac ipost segs := NodesAAndSysStepF.SysStepF.ipost_SysStepF segs.
Open Scope bv_scope.
Local Ltac SharedWalkSteps.SymLd.ld_rng ::= first [ rng_zrg | assumption | match goal with H : rng _ _ _ |- _ => eapply
  rng_sub'; [exact H | lia] end ].
Local Ltac StepFAndExecF.StepF.solve_rng ::= solve_rng_sym.
Local Ltac StepFAndExecF.StepF.post_call segs m ::= post_call_sym segs m.
Local Ltac StoreFast.transport_chunks_with segs m a bs n Hn Ha Hl ::= transport_chunks_with_sym segs m a bs n Hn Ha Hl.
Section ZPORT. Context {ZT : imgTopT}.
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
Variable s_read : Z.
Variable s__ZN6__asan28asan_flags_dont_use_directlyE : Z.
Variable s___asan_shadow_memory_dynamic_address : Z.
Variable s__ZN6__asanL11asan_initedE : Z.
Variable s__ZN11__sanitizerL26internal_alloc_placeholderE : Z.
Variable s__ZN11__sanitizer21common_flags_dont_useE : Z.
Variable s_read_stage : Z.
Variable s_target_run_initialized : Z.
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
Variable d_msg_rip : Z.
Variable d_msg_m2s : Z.
Variable d_file_miz : Z.
Variable d_msg_miz : Z.
Hypothesis ZCA : code_at segs za (fill za (__interceptor_read_items s__ZN6__asan18TryAsanInitFromRtlEv d_52 (d_256 + 0x10) c_248 d_256 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned d_360 s__ZN6__asan23IsInterceptorSuppressedEPKc c_384 c_480 d_568 s__ZN6__asan18ReportGenericErrorEmmmmbmjb)).
Hypothesis ZOK : items_okb za 0 (__interceptor_read_items s__ZN6__asan18TryAsanInitFromRtlEv d_52 (d_256 + 0x10) c_248 d_256 s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE s___asan_region_is_poisoned d_360 s__ZN6__asan23IsInterceptorSuppressedEPKc c_384 c_480 d_568 s__ZN6__asan18ReportGenericErrorEmmmmbmjb) = true.
Hypothesis ZNI : forall s1 s2 : Z, (img_top <= s1)%Z -> no_image segs s1 s2.
Hypothesis ZRG_d_52 : (0x10000 <= d_52 /\ d_52 + 0x1000 <= img_top)%Z.
Hypothesis ZRG_d_256 : (0x10000 <= d_256 /\ d_256 + 0x1000 <= img_top)%Z.
Hypothesis ZRO_d_568 : ro_bytes_b segs d_568 (cbytes (C8 (Z_to_bv 64 0xaaaaaaaaaaaaaaaa%Z))) = true.
Hypothesis ZRG_d_568 : (0x10000 <= d_568 /\ d_568 + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_read : (0x10000 <= s_read /\ s_read + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE : (0x10000 <= s__ZN6__asan28asan_flags_dont_use_directlyE /\
  s__ZN6__asan28asan_flags_dont_use_directlyE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s___asan_shadow_memory_dynamic_address : (0x10000 <= s___asan_shadow_memory_dynamic_address /\
  s___asan_shadow_memory_dynamic_address + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN6__asanL11asan_initedE : (0x10000 <= s__ZN6__asanL11asan_initedE /\ s__ZN6__asanL11asan_initedE +
  0x1000 <= img_top)%Z.
Hypothesis ZRG_s__ZN11__sanitizerL26internal_alloc_placeholderE : (0x10000 <=
  s__ZN11__sanitizerL26internal_alloc_placeholderE /\ s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x1000 <=
  img_top)%Z.
Hypothesis ZRG_s__ZN11__sanitizer21common_flags_dont_useE : (0x10000 <= s__ZN11__sanitizer21common_flags_dont_useE /\
  s__ZN11__sanitizer21common_flags_dont_useE + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_read_stage : (0x10000 <= s_read_stage /\ s_read_stage + 0x1000 <= img_top)%Z.
Hypothesis ZRG_s_target_run_initialized : (0x10000 <= s_target_run_initialized /\ s_target_run_initialized + 0x1000 <=
  img_top)%Z.
Hypothesis ZOD_0 : (d_52 + 0x8 <= s__ZN11__sanitizerL26internal_alloc_placeholderE)%Z.
Hypothesis ZOD_1 : (d_256 + 0x30 <= s__ZN11__sanitizerL26internal_alloc_placeholderE)%Z.
Hypothesis ZOD_2 : (s___asan_shadow_memory_dynamic_address + 0x8 <= s__ZN11__sanitizerL26internal_alloc_placeholderE)%Z.
Hypothesis ZOD_3 : (s__ZN6__asanL11asan_initedE + 0x20 <= s__ZN11__sanitizerL26internal_alloc_placeholderE)%Z.
Hypothesis ZOD_4 : (s__ZN11__sanitizerL26internal_alloc_placeholderE + 0x4 <= s_read_stage)%Z.
Hypothesis ZCA_tri : code_at segs s__ZN6__asan18TryAsanInitFromRtlEv (fill s__ZN6__asan18TryAsanInitFromRtlEv
  (P3CodeAnd17More.TriPSharedCode._ZN6__asan18TryAsanInitFromRtlEv_items s__ZN6__asanL11asan_initedE c_128_tri)).
Hypothesis ZOK_tri : items_okb s__ZN6__asan18TryAsanInitFromRtlEv 0
  (P3CodeAnd17More.TriPSharedCode._ZN6__asan18TryAsanInitFromRtlEv_items s__ZN6__asanL11asan_initedE c_128_tri) = true.
Hypothesis ZCA_read : code_at segs s_read (fill s_read (P9CodeAnd13More.SysPSharedCode.read_items za_scp_read
  za_sret_read)).
Hypothesis ZOK_read : items_okb s_read 0 (P9CodeAnd13More.SysPSharedCode.read_items za_scp_read za_sret_read) = true.
Hypothesis ZB_read : zbundle ((code_at segs za_sret_read (fill za_sret_read
  (P9CodeAnd13More.SysPSharedCode.__syscall_ret_items
  za_errl_read))) /\ (items_okb za_sret_read 0 (P9CodeAnd13More.SysPSharedCode.__syscall_ret_items za_errl_read) = true)
    /\ (code_at
  segs (s_read - 0xe0) (fill (s_read - 0xe0) (P9CodeAnd13More.SysPSharedCode.close_items za_aioc_read za_scp_read
    za_sret_read))) /\
  (items_okb (s_read - 0xe0) 0 (P9CodeAnd13More.SysPSharedCode.close_items za_aioc_read za_scp_read za_sret_read) =
    true) /\ (code_at
  segs za_open_read (fill za_open_read (P9CodeAnd13More.SysPSharedCode.open_items got_ssp_read za_scp_read za_sret_read
  c_224_open_read))) /\ (items_okb za_open_read 0 (P9CodeAnd13More.SysPSharedCode.open_items got_ssp_read za_scp_read
    za_sret_read
  c_224_open_read) = true) /\ (code_at segs za_scp_read (fill za_scp_read
    (P9CodeAnd13More.SysPSharedCode.syscall_cp_items
  za_sccp_read))) /\ (items_okb za_scp_read 0 (P9CodeAnd13More.SysPSharedCode.syscall_cp_items za_sccp_read) = true) /\
    (code_at segs
  za_sccp_read (fill za_sccp_read P9CodeAnd13More.SysPSharedCode.sccp_items)) /\ (items_okb za_sccp_read 0
    P9CodeAnd13More.SysPSharedCode.sccp_items =
  true) /\ (code_at segs za_errl_read (fill za_errl_read P9CodeAnd13More.SysPSharedCode.errno_location_items)) /\
    (items_okb
  za_errl_read 0 P9CodeAnd13More.SysPSharedCode.errno_location_items = true) /\ (code_at segs za_aioc_read (fill
    za_aioc_read
  P9CodeAnd13More.SysPSharedCode.aio_close_items)) /\ (items_okb za_aioc_read 0
    P9CodeAnd13More.SysPSharedCode.aio_close_items = true) /\ ((0x10000 <=
  got_ssp_read /\ got_ssp_read + 0x1000 <= img_top)%Z) /\ ((0x10000 <= ssp_guard_read /\ ssp_guard_read + 0x1000 <=
  img_top)%Z) /\ ((got_ssp_read + 0x8 <= ssp_guard_read)%Z)).
Hypothesis ZCA_rip : code_at segs s___asan_region_is_poisoned (fill s___asan_region_is_poisoned
  (P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items (d_256 + 0x10) (d_256 + 0x18) (d_256 + 0x20) (d_256 +
    0x28) c_228_rip
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_256 + 0x8) d_772_rip d_776_rip
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_msg_rip)).
Hypothesis ZOK_rip : items_okb s___asan_region_is_poisoned 0
  (P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items (d_256 +
  0x10) (d_256 + 0x18) (d_256 + 0x20) (d_256 + 0x28) c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (d_256 + 0x8)
  d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip d_msg_rip) = true.
Hypothesis ZB_rip : zbundle (((0x10000 <= (s__ZN6__asanL11asan_initedE + 0x8) /\ (s__ZN6__asanL11asan_initedE + 0x8) +
  0x1000 <= img_top)%Z) /\ (code_at segs
  c_228_rip (fill c_228_rip (P3CodeAnd17More.M2sPSharedCode.m2s_items (d_256 + 0x10) (d_256 + 0x18) (d_256 + 0x20)
    (d_256 + 0x28) (d_256
  + 0x8) d_284_m2s_rip d_msg_m2s s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb c_228_rip 0
  (P3CodeAnd17More.M2sPSharedCode.m2s_items (d_256 + 0x10) (d_256 + 0x18) (d_256 + 0x20) (d_256 + 0x28) (d_256 + 0x8)
    d_284_m2s_rip
  d_msg_m2s s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true) /\ (code_at segs
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip (fill s__ZN11__sanitizer11mem_is_zeroEPKcm_rip
  (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_file_miz d_msg_miz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip))) /\ (items_okb s__ZN11__sanitizer11mem_is_zeroEPKcm_rip 0
  (P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items d_file_miz d_msg_miz
  s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip) = true)).
Definition zc_tri := @MizPSharedAnd2More.TriPShared.tryinit_spec segs _ _ s__ZN6__asan18TryAsanInitFromRtlEv
  s__ZN6__asanL11asan_initedE
  c_128_tri ZCA_tri
  ZOK_tri ZRG_s__ZN6__asanL11asan_initedE ltac:(lia).
Definition zc_read := ltac:(let H := fresh "H" in pose proof (@SysPShared.read_spec segs _ _ za_sret_read s_read
  (s_read - 0xe0) za_open_read za_scp_read za_sccp_read za_errl_read za_aioc_read c_224_open_read got_ssp_read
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
Definition zc_rip := ltac:(let H := fresh "H" in pose proof (@ImsPSharedAndRipPShared.RipPShared.rip_spec segs _ _
  s___asan_region_is_poisoned
  c_228_rip s__ZN11__sanitizer11mem_is_zeroEPKcm_rip d_772_rip d_776_rip s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip
  d_msg_rip d_256 s__ZN6__asan28asan_flags_dont_use_directlyE s___asan_shadow_memory_dynamic_address
    (s__ZN6__asanL11asan_initedE + 0x8) s__ZN11__sanitizer21common_flags_dont_useE d_284_m2s_rip _ _ _ ZCA_rip ZOK_rip
    ZRG_d_256 ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE
  ZRG_s___asan_shadow_memory_dynamic_address (proj1 ZB_rip) ZRG_s__ZN11__sanitizer21common_flags_dont_useE (proj1 (proj2
    ZB_rip)) (proj1 (proj2 (proj2 ZB_rip))) (proj1 (proj2 (proj2
  (proj2 ZB_rip)))) (proj2 (proj2 (proj2 (proj2 ZB_rip)))) ltac:(lia)) as H; zc_norm H; exact H).
Local Ltac zport_use := let ZU := fresh "ZU" in pose proof (segs, za, s__ZN6__asan18TryAsanInitFromRtlEv, d_52, c_248,
  d_256, s__ZN11__sanitizer18BufferedStackTrace10UnwindImplEmmPvbj,
  s__ZN6__asan32ReportStringFunctionSizeOverflowEmmPN11__sanitizer18BufferedStackTraceE, s___asan_region_is_poisoned,
  d_360, s__ZN6__asan23IsInterceptorSuppressedEPKc, c_384, c_480, d_568, s__ZN6__asan18ReportGenericErrorEmmmmbmjb,
  s_read, s__ZN6__asan28asan_flags_dont_use_directlyE, s___asan_shadow_memory_dynamic_address,
    s__ZN6__asanL11asan_initedE, s__ZN11__sanitizerL26internal_alloc_placeholderE,
    s__ZN11__sanitizer21common_flags_dont_useE, s_read_stage, s_target_run_initialized, c_128_tri, za_sret_read,
    za_open_read,
  za_scp_read, za_sccp_read, za_errl_read, za_aioc_read, c_224_open_read, got_ssp_read, ssp_guard_read, c_228_rip,
  s__ZN11__sanitizer11mem_is_zeroEPKcm_rip, d_772_rip, d_776_rip, s__ZN11__sanitizer11CheckFailedEPKciS1_yy_rip,
  d_284_m2s_rip, d_msg_rip, d_msg_m2s, d_file_miz, d_msg_miz, ZCA, ZOK, ZNI, ZRG_d_52, ZRG_d_256, ZRO_d_568, ZRG_d_568,
  ZRG_s_read, ZRG_s__ZN6__asan28asan_flags_dont_use_directlyE, ZRG_s___asan_shadow_memory_dynamic_address,
    ZRG_s__ZN6__asanL11asan_initedE, ZRG_s__ZN11__sanitizerL26internal_alloc_placeholderE,
    ZRG_s__ZN11__sanitizer21common_flags_dont_useE, ZRG_s_read_stage, ZRG_s_target_run_initialized, ZOD_0,
  ZOD_1, ZOD_2, ZOD_3, ZOD_4, ZCA_tri, ZOK_tri, ZCA_read, ZOK_read, ZB_read, ZCA_rip, ZOK_rip, ZB_rip) as ZU; clear ZU.
Local Ltac zstep ::= try ret_norm; pcnorm; first [ sstep8c ZCA ZOK | sym_ro d_568 0xaaaaaaaaaaaaaaaa%Z ZRO_d_568; sstep8c ZCA ZOK ].
Local Ltac StrwF.cur_mem_addr ::= sym_cur_mem_addr ZCA.
Local Ltac if_cases H ::=
  lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:H; pcnorm end.
Local Arguments code_at : simpl never.
Local Arguments fill : simpl never.
Local Arguments items_okb : simpl never.
Local Arguments __interceptor_read_items : simpl never.
Local Arguments P3CodeAnd17More.TriPSharedCode._ZN6__asan18TryAsanInitFromRtlEv_items : simpl never.
Local Arguments P9CodeAnd13More.SysPSharedCode.read_items : simpl never.
Local Arguments P9CodeAnd13More.SysPSharedCode.__syscall_ret_items : simpl never.
Local Arguments P9CodeAnd13More.SysPSharedCode.close_items : simpl never.
Local Arguments P9CodeAnd13More.SysPSharedCode.open_items : simpl never.
Local Arguments P9CodeAnd13More.SysPSharedCode.syscall_cp_items : simpl never.
Local Arguments P9CodeAnd13More.SysPSharedCode.sccp_items : simpl never.
Local Arguments P9CodeAnd13More.SysPSharedCode.errno_location_items : simpl never.
Local Arguments P9CodeAnd13More.SysPSharedCode.aio_close_items : simpl never.
Local Arguments P3CodeAnd17More.RipPSharedCode.__asan_region_is_poisoned_items : simpl never.
Local Arguments P3CodeAnd17More.M2sPSharedCode.m2s_items : simpl never.
Local Arguments P3CodeAnd17More.MizPSharedCode._ZN11__sanitizer11mem_is_zeroEPKcm_items : simpl never.
Local Ltac StepFAndExecF.StepF.step ::= pcnorm; first [ sstep8_1 ZCA ZOK | sym_ro d_568 0xaaaaaaaaaaaaaaaa%Z ZRO_d_568;
  sstep8_1 ZCA ZOK ].
Local Notation rt_got m :=
  (rw_cells segs m d_256 [C8 (Z_to_bv 64 s__ZN11__sanitizer21common_flags_dont_useE); C8 (Z_to_bv 64
    s__ZN6__asan28asan_flags_dont_use_directlyE); C8 (Z_to_bv 64 s___asan_shadow_memory_dynamic_address);
                              C8 (Z_to_bv 64 (s__ZN6__asanL11asan_initedE + 0x10)); C8 (Z_to_bv 64
                                (s__ZN6__asanL11asan_initedE + 0x18)); C8 (Z_to_bv 64 (s__ZN6__asanL11asan_initedE +
                                0x8))]).
Local Notation rt_shbase m := (rw_cells segs m s___asan_shadow_memory_dynamic_address [C8 (Z_to_bv 64 0x7fff8000)]).
Local Notation rt_inited m := (rw_cells segs m s__ZN6__asanL11asan_initedE [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]).
Local Notation rt_layout m := (rw_cells segs m (s__ZN6__asanL11asan_initedE + 0x8) [C8 (Z_to_bv 64 0x7fffffffffff); C8
  (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]).
Local Notation rt_real_read m := (rw_cells segs m d_52 [C8 (Z_to_bv 64 s_read)]).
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
  Hypothesis BHI : (img_top <= B \/ (s_read_stage <= B /\ B + count <= s_target_run_initialized /\ B + count <=
    errno_addr tp))%Z.
  Hypothesis SEPD : (B + count <= lo)%Z.
  Hypothesis SEPE : (s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <=
    img_top)%Z.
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
     /\ s_read_stage <= B /\ (img_top <= B \/ B + count <= s_target_run_initialized /\ B + count <= errno_addr tp) /\ B
       + count <= lo /\ B +
       count + 8 <= KEND
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad B /\ shad (B + count - 1) + 1 <= shad RHI2 /\ shad RHI2 <= KHIGH
     /\ 0 <= Z.shiftr B 3 < 2^44
     /\ shad RLO2 mod 8 = 0 /\ shad RHI2 mod 8 = 0
     /\ RLO2 <= B /\ B + count <= RHI2 /\ RLO2 mod 64 = 0 /\ RHI2 mod 64 = 0
     /\ s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <= img_top)%Z.

  Lemma BND_ok : BND.
  Proof.
    unfold BND. destruct ST as (L0 & _). destruct APPD as [LED AD]. unfold KLOW, KHIGH, KEND in *.
    pose proof R2 as R2'. unfold sf_hide in R2'.
    rewrite !shad_div, !Z.shiftr_div_pow2 by lia. unfold ASHOFF.
    Z.div_mod_to_equations. nia.
  Qed.

  Ltac acc_facts Bf ::= pose proof BND_ok as Bf; unfold BND, KHIGH, KEND in Bf.

  Definition BL : Prop :=
    (0 <= lo /\ lo <= bv_unsigned sp - 2208 /\ 17594333495296 <= lo /\ 1 <= count <= 16777216 /\ s_read_stage <= B /\
      (img_top <= B \/ B + count <= s_target_run_initialized /\ B + count <= errno_addr tp) /\ B + count <= lo
     /\ B + count + 8 <= 2^47 /\ 0 <= Z.shiftr B 3 < 2^44
     /\ 2147450880 <= shad RLO2 /\ shad RLO2 <= shad B /\ shad (B + count - 1) + 1 <= shad RHI2 /\ shad RHI2 <= 17594333495296
     /\ s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <= img_top)%Z.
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
  (img_top <= bv_unsigned a1 \/ (s_read_stage <= bv_unsigned a1 /\ bv_unsigned a1 + count <= s_target_run_initialized /\
    bv_unsigned a1 +
    count <= errno_addr tp))%Z -> (bv_unsigned a1 + count <= lo)%Z ->
  (s__ZN11__sanitizerL26internal_alloc_placeholderE <= errno_addr tp /\ errno_addr tp + 4 <= img_top)%Z -> (164 <=
    bv_unsigned tp)%Z ->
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
