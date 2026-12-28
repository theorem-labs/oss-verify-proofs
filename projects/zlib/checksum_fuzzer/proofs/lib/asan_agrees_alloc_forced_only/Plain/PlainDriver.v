(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 22 section lemmas;
   address numerals written as their Symbols.v names (parse-only abbreviations, so each term is today's). *)
(* Modified by Theorem Labs, 2026-12: 15 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v and LibA/StepF.v, so its proofs run the
   same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 29 section lemmas;
   Section RUN, the 5 lemmas before it and those 29 section lemmas removed (zshared/P12tM.v and zshared/P12w.v hold
   renamed, adapted copies of most of them); the unused Ltacs rpc and clia removed; ptarget_run_proof's proof changed:
   it applies target_run's closing theorem in zshared/P12tM.v (walk in zshared/P12w.v) to the plain build's record, by
   the Module L_target_run. *)
(* Modified by Theorem Labs, 2026-12: 2 Local redefinitions of tactics from Stdlib's Zify, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; a qualified name
   that could also mean another module has more of its path in front; lines that got too long are broken; 2 comments are
   removed in the modules RDriver_ctx (1), RF_target_run (1); a new comment says what the modules hold; the proofs are
   the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RDriver_ctx.v,
   sha256 70642fe142c36d0e75046876d3d5ce71087a272b2b36e6e7324a5dbc7e77c3fc;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RF_target_run.v,
   sha256 7d2792b7775e267e8f58e21c67de1118211b2f1bf92a2c85f96799ee4bf83bf2. *)
(* 2 modules, each named after the file that it was; other files name them PlainDriver.<module>. What they hold:
   - target_run in the plain build, and definitions and lemmas for the walks of target_run and of main: RDriver_ctx,
     RF_target_run. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation NArith.NArith.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem Riscv.Instr
  Riscv.Decode Riscv.DecodeC.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Image
  MachineStepsAndNumberGoals SysStep ITree Nodes Decode Arr FP InitMem MonadX Bytes RunConst.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require DrvAgree Startup_kit
  SharedWalkLemmas Amo_tac Keeps F_fmt_fp_lib Printf_fmts.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain Require PImg F_syscalls StdioFiles
  Startup Exit RMallocRep RMallocTree RMalloc_iface Harness_iface RDriver_iface RDriver_kit RunDraw F_memcpy
  F_printf_iface Stdio_iface Stdio_kit F_atexit RDriver_facts RMalloc_ifaceP.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Malloc Require MallocBlocks MallocTree
  MallocHINV Malloc_iface.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim STree Malloc Monad
  Stdio Driver Prog ProgramModel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P12w P12tM.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog Require HeapS memcpy_c atexit_c.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Link Require Rec_Plain.

Module RDriver_ctx.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Image
  MachineStepsAndNumberGoals.ZBridge
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP InitMem.
Import DrvAgree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.Startup_kit
  SharedWalkLemmas.STRW_tac.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.F_syscalls
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Startup
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Exit.
Import MallocBlocks MallocTree MallocHINV Malloc_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RMalloc_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Harness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RDriver_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RDriver_kit.
Import Prelim STree Malloc OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  Driver Prog.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Local Ltac is_concrete_map R ::= is_concrete_map_of_tac R.
Local Ltac map_cbv_get ::= map_cbv_get_of_tac.
Local Ltac map_cbv_set ::= map_cbv_set_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store ::= F_malloc_fast.mem_after_store_of_f_malloc_fast.
Local Ltac MachineStepsAndNumberGoals.Step.mem_after_store_opt ::= mem_after_store_opt_of_tac.
Local Ltac solve_load ::= solve_load_of_tac.
Local Ltac MachineStepsAndNumberGoals.Step.step_core segs R F pc fc rv m ro ::= step_core_of_stepfast segs R F pc fc rv
  m ro.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_of_tac segs m a bs.
Local Ltac MachineStepsAndNumberGoals.Step.zstep ::= zstep_of_stepfast.
Local Ltac zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= StepF.step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= StepF.zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Open Scope mspec_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Ltac rpc := apply ret_pc_even; [lia| reflexivity].

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).
Section CANSEC1. Context {rc : runConstT} {rl : runLaunchT}.
Section CTX.
  Variables (sp0 : word) (argv envp : list (list byte)) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 Symbols.Plain.s_crc_table_p2ac).
  Notation tpv := (Z_to_bv 64 RATP).

  Definition LO : Z := usp0 - 6144513.

  Definition MFRAME (mm : mem) (j8 : list byte) (s7v s6v s5v s4v : word) : Prop :=
    rw_cells psegs mm (usp0 + -128)
      [CB 8 j8; C8 s7v; C8 s6v; C8 s5v; C8 s4v; C8 (Z_to_bv 64 (envp_addr sp0 argv)); C8 (Z_to_bv 64 PMAIN);
       C8 (Z_to_bv 64 (argc argv)); C8 (Z_to_bv 64 (usp0 + 8)); C8 (Z_to_bv 64 PSTAGE2_RET)].

  Definition RSTAT (mm : mem) : Prop :=
    rw_cells psegs mm Symbols.Plain.Sec.s_bss_p10088
      [C8 (Z_to_bv 64 Symbols.Plain.Sec.s_bss_p10088); C8 (Z_to_bv 64 Symbols.Plain.Sec.s_bss_p10088);
      C8 (Z_to_bv 64 Symbols.Plain.Sec.s_bss_p10088); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 TID)]
    /\ rw_cells psegs mm Symbols.Plain.s_exit_exit_lock [C4 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm 0x1e788 [C8 (Z_to_bv 64 Symbols.Plain.s_stderr); C8 (Z_to_bv 64 Symbols.Plain.s___fini)]
    /\ rw_cells psegs mm Symbols.Plain.s___fini [C8 (Z_to_bv 64 Symbols.Plain.s___do_fini)]
    /\ rw_cells psegs mm Symbols.Plain.s___do_fini___finalized [C1 (Z_to_bv 8 0)]
    /\ rw_cells psegs mm 0x1e730 [C8 (Z_to_bv 64 Symbols.Plain.s___cxa_finalize); C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm Symbols.Plain.s___dso_handle [C8 (Z_to_bv 64 Symbols.Plain.s___dso_handle)]
    /\ rw_cells psegs mm Symbols.Plain.Sec.s_bss_p30810 [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm Symbols.Plain.s___stdin_used [C8 (Z_to_bv 64 0)]
    /\ rw_cells psegs mm Symbols.Plain.s___stdout_used [C8 (Z_to_bv 64 Symbols.Plain.s___stdout_FILE)]
    /\ rw_cells psegs mm Symbols.Plain.s___stderr_used [C8 (Z_to_bv 64 0x1f7c0)]
    /\ rw_cells psegs mm 0x1e740 [C8 (Z_to_bv 64 Symbols.Plain.s_stderr)]
    /\ rw_cells psegs mm Symbols.Plain.s_stderr [C8 (Z_to_bv 64 0x1f7c0)].

  Definition rstat_addr (a : Z) : Prop :=
    (Symbols.Plain.Sec.s_bss_p10088 <= a < 0x2fa5c)
      \/ (Symbols.Plain.s_exit_exit_lock <= a < Symbols.Plain.s___stack_chk_guard) \/ (0x1e788 <= a < 0x1e798)
      \/ (Symbols.Plain.s___fini <= a < 0x1e6f0)
    \/ (Symbols.Plain.s___do_fini___finalized <= a < 0x1f9f9) \/ (0x1e730 <= a < 0x1e740)
      \/ (Symbols.Plain.s___stdin_used <= a < 0x501b8) \/ (Symbols.Plain.Sec.s_bss_p30810 <= a < 0x501c8)
    \/ (Symbols.Plain.s___stdout_used <= a < 0x1f9a0) \/ (Symbols.Plain.s___stderr_used <= a < 0x1f8b0)
      \/ (0x1e740 <= a < 0x1e748) \/ (Symbols.Plain.s_stderr <= a < Symbols.Plain.Sec.s_got)
    \/ (Symbols.Plain.s___dso_handle <= a < 0x1f7a0) .

  Ltac tr AG HP A := eapply rw_cells_magree; [exact AG| exact A| intros a Ha; apply HP; unfold rstat_addr; cbn in Ha; lia].

  Lemma RSTAT_agree : forall (P : Z -> Prop) m m', magree psegs P m m' -> (forall a, rstat_addr a -> P a) -> RSTAT m -> RSTAT m'.
  Proof using TID. ltac2:(PinC.pin_clear [@TID]).
    intros P m m' AG HP (A1 & A2 & A3 & A4 & A5 & A6 & A6b & A7 & A8 & A9 & A10 & A11 & A12). unfold RSTAT.
    split; [tr AG HP A1|]. split; [tr AG HP A2|]. split; [tr AG HP A3|]. split; [tr AG HP A4|].
    split; [tr AG HP A5|]. split; [tr AG HP A6|]. split; [tr AG HP A6b|]. split; [tr AG HP A7|]. split; [tr AG HP A8|].
    split; [tr AG HP A9|]. split; [tr AG HP A10|]. split; [tr AG HP A11| tr AG HP A12].
  Qed.

  Lemma RSTAT_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> RSTAT m -> RSTAT m'.
  Proof using TID. ltac2:(PinC.pin_clear [@TID]).
    intros LB SP m m' HP. apply (RSTAT_agree _ _ _ HP). intros a Ha. right; left.
    unfold rstat_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
  Qed.

  Lemma RSTAT_drv_pres : forall LB SP m m', pdrv_pres LB SP m m' -> RSTAT m -> RSTAT m'.
  Proof using TID. ltac2:(PinC.pin_clear [@TID]).
    intros LB SP m m' HP. apply (RSTAT_agree _ _ _ (pdrv_pres_agree _ _ _ _ HP)). intros a Ha. split.
    - right; left. unfold rstat_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
    - unfold rstat_addr, pstdout_ivs, PINIT_FLAG, PATX in *. cbn. lia.
  Qed.

  Lemma RSTAT_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, rstat_addr a -> outside W a) -> RSTAT m -> RSTAT m'.
  Proof using TID. ltac2:(PinC.pin_clear [@TID]).
    intros W m m' MU WM HW. apply (RSTAT_agree _ _ _ (magree_of_munch _ _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha.
  Qed.
End CTX.


Definition stdout_addr (a : Z) : Prop := (Symbols.Plain.s___stdout_FILE <= a < 0x1f998)
  \/ (Symbols.Plain.Sec.s_bss_p30828 <= a < 0x505d8).
Definition stderr_addr (a : Z) : Prop := 0x1f7c0 <= a < 0x1f8a8.
Definition trun0_addr (a : Z) : Prop :=
  (PINIT_FLAG <= a < PINIT_FLAG + 5) \/ (PGOT_FUZZ_INIT <= a < PGOT_FUZZ_INIT + 8)
  \/ atx_addr a.

Lemma stdout_file_agree : forall (P : Z -> Prop) m m' so,
  magree psegs P m m' -> (forall a, stdout_addr a -> P a) -> stdout_file m so -> stdout_file m' so.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' so AG HP (flags & mode & tail & bufbytes & F1 & F2 & F3 & F4 & F5 & F6).
  exists flags, mode, tail, bufbytes. split; [| split; [exact F2| split; [| split; [exact F4| split; [exact F5| exact F6]]]]].
  - eapply rw_cells_magree; [exact AG| exact F1|]. intros a Ha. apply HP. left. cbn in Ha. lia.
  - eapply rw_cells_magree; [exact AG| exact F3|]. intros a Ha. apply HP. right. cbn in Ha. lia.
Qed.

Lemma stderr_file0_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, stderr_addr a -> P a) -> stderr_file0 m -> stderr_file0 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP H. unfold stderr_file0 in *.
  eapply rw_cells_magree; [exact AG| exact H|]. intros a Ha. apply HP. unfold stderr_addr. cbn in Ha. lia.
Qed.

Lemma trun_cells0_agree : forall (P : Z -> Prop) m m',
  magree psegs P m m' -> (forall a, trun0_addr a -> P a) -> trun_cells0 m -> trun_cells0 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP (A1 & A2 & A4). unfold trun_cells0.
  Ltac tr2 AG HP A := eapply rw_cells_magree; [exact AG| exact A| intros a Ha; apply HP; unfold trun0_addr; cbn in Ha; lia].
  split; [tr2 AG HP A1|]. split; [tr2 AG HP A2|].
  eapply atx_cells0_agree; [exact AG| | exact A4]. intros a Ha. apply HP. unfold trun0_addr. right; right. exact Ha.
Qed.

Lemma stdout_file_heap_pres : forall LB SP m m' so, rheap_pres LB SP m m' -> stdout_file m so -> stdout_file m' so.
Proof using . ltac2:(PinC.pin_clear []).
  intros LB SP m m' so HP. apply (stdout_file_agree _ _ _ _ HP). intros a Ha. right; left.
  unfold stdout_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma stderr_file0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> stderr_file0 m -> stderr_file0 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros LB SP m m' HP. apply (stderr_file0_agree _ _ _ HP). intros a Ha. right; left.
  unfold stderr_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma stderr_file0_drv_pres : forall LB SP m m', pdrv_pres LB SP m m' -> stderr_file0 m -> stderr_file0 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros LB SP m m' HP. apply (stderr_file0_agree _ _ _ (pdrv_pres_agree _ _ _ _ HP)). intros a Ha. split.
  - right; left. unfold stderr_addr, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
  - unfold stderr_addr, pstdout_ivs, PINIT_FLAG, PATX in *. cbn. lia.
Qed.
Lemma trun_cells0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> trun_cells0 m -> trun_cells0 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros LB SP m m' HP. apply (trun_cells0_agree _ _ _ HP). intros a Ha. right; left.
  unfold trun0_addr, atx_addr, PATX, PATX_N, PAEF_INCB, PINIT_FLAG, PGOT_FUZZ_INIT,
    ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma stdout_file_munch : forall W m m' so, munch W m m' -> wmono psegs m m' -> (forall a, stdout_addr a -> outside W a) -> stdout_file m so -> stdout_file m' so.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' so MU WM HW. apply (stdout_file_agree _ _ _ _ (magree_of_munch _
  _ _ _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma stderr_file0_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, stderr_addr a -> outside W a) -> stderr_file0 m -> stderr_file0 m'.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' MU WM HW. apply (stderr_file0_agree _ _ _ (magree_of_munch _ _ _
  _ MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma trun_cells0_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, trun0_addr a -> outside W a) -> trun_cells0 m -> trun_cells0 m'.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' MU WM HW. apply (trun_cells0_agree _ _ _ (magree_of_munch _ _ _ _
  MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.

Lemma atx_cellsR_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> atx_cellsR m -> atx_cellsR m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros LB SP m m' HP. apply (atx_cellsR_agree _ _ _ HP). intros a Ha. right; left.
  unfold atx_addr, PATX, PATX_N, PAEF_INCB, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.
Lemma atx_cellsR_munch : forall W m m', munch W m m' -> wmono psegs m m' -> (forall a, atx_addr a -> outside W a) -> atx_cellsR m -> atx_cellsR m'.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' MU WM HW. apply (atx_cellsR_agree _ _ _ (magree_of_munch _ _ _ _
  MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma atx_cells0_heap_pres : forall LB SP m m', rheap_pres LB SP m m' -> atx_cells0 m -> atx_cells0 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros LB SP m m' HP. apply (atx_cells0_agree _ _ _ HP). intros a Ha. right; left.
  unfold atx_addr, PATX, PATX_N, PAEF_INCB, ralloc_static, RLIBC, RCTX, RERRNO, RSSP_GUARD, RGOT_SSP in *. lia.
Qed.

Section EXITS.
  Variables (sp0 : word) (argv envp : list (list byte)) (TID : Z).
  Notation usp0 := (bv_unsigned sp0).
  Notation gpv := (Z_to_bv 64 Symbols.Plain.s_crc_table_p2ac).
  Notation tpv := (Z_to_bv 64 RATP).
  Hypothesis VSP : dvalid_sp sp0 argv envp.
  Hypothesis HT : 0 < TID < 4194304.

  Lemma sp_facts : 0x7fff80000000 <= usp0 <= 0x800000000000 /\ usp0 mod 16 = 0 /\ ATOP <= LO sp0
    /\ LO sp0 + 6144513 = usp0 /\ Symbols.Plain.Seg.top <= LO sp0.
  Proof using rc rl sp0 argv envp VSP. ltac2:(PinC.pin_clear [@rc; @rl; @sp0; @argv; @envp; @VSP]). destruct VSP as ((A
    & B & C) & HATOP & _). unfold LO, sp_window_lo, sp_window_hi, stack_max_size in *. repeat split; lia. Qed.
  Lemma sp_atop : ATOP <= LO sp0.
  Proof using rc rl sp0 argv envp VSP. ltac2:(PinC.pin_clear [@rc; @rl; @sp0; @argv; @envp; @VSP]). destruct VSP as (_ &
    HATOP & _). unfold LO. lia. Qed.

  Lemma pat_exit_intro : forall (code : Z) (s : PState) (LB : list block) (SP : Z) (ra t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    stk psegs m lo SP -> lo <= SP - 176 -> Symbols.Plain.Seg.top <= lo -> 0 <= SP < 2^47 ->
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    atx_cells0 m \/ atx_cellsR m ->
    pat_exit code s (MS (mkR ra (Z_to_bv 64 SP) gpv tpv t0 t1 t2 s0 s1 (Z_to_bv 64 code) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                        F (Z_to_bv 64 PEXIT) fc None m (seg_rom psegs)).
  Proof using rc TID HT. ltac2:(PinC.pin_clear [@rc; @TID; @HT]).
    intros until lo. intros ST LOS LOLO SPR (TD & EXL & GF & FA & FIN & GCX & DSO & OFL & SIN & SOU & SEU & _ & _) HP SOF SEF MI ATX.
    destruct (RHEAP_libc_head _ _ _ HP) as (cdt & thr & sec & tm1 & LC).
    pose proof (RHEAP_ssp _ _ _ HP) as [G1 G2].
    unfold pat_exit. do 33 eexists. exists m, lo, TID, (Z_to_bv 64 Symbols.Plain.Sec.s_bss_p10088),
      (Z_to_bv 64 Symbols.Plain.Sec.s_bss_p10088), (Z_to_bv 64 Symbols.Plain.Sec.s_bss_p10088), (Z_to_bv 64 0), CAN.
    exists cdt, thr, sec, tm1.
    split; [reflexivity|]. rewrite !unsigned_lit by lia. split; [exact ST|]. split; [exact TD|]. split; [exact EXL|]. split; [exact GF|]. split; [exact FA|].
    split; [exact FIN|]. split; [exact GCX|]. split; [exact DSO|]. split; [exact LC|]. split; [exact ATX|]. split; [exact OFL|]. split; [exact SIN|]. split; [exact SOU|]. split; [exact SEU|].
    split; [exact SOF|]. split; [exact SEF|]. split; [exact G1|]. split; [exact G2|]. split; [exact MI|].
    split; [reflexivity|]. split; [reflexivity|]. split; [exact HT|]. split; [lia|]. split; [lia|]. rewrite ?unsigned_lit by lia. lia.
  Qed.

  Lemma main_return : forall (code : Z) (s : PState) (LB : list block) (x1 t0 t1 t2 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (j8 : list byte) (s7v s6v s5v s4v : word) (F : bvmap 5 word) (fc : bv 32) (m : mem),
    MFRAME sp0 argv m j8 s7v s6v s5v s4v ->
    stk psegs m (LO sp0) (usp0 + -128) ->
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    atx_cells0 m \/ atx_cellsR m ->
    evt psegs (pat_exit code s)
      (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 (Z_to_bv 64 code) s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x13f4c) fc None m (seg_rom psegs)).
  Proof using rc rl sp0 argv envp TID VSP HT. ltac2:(PinC.pin_clear [@rc; @rl; @sp0; @argv; @envp; @TID; @VSP; @HT]).
    intros until m. intros FR ST RS HP SOF SEF MI ATX. pose proof sp_facts as SF. unfold LO in *. unfold MFRAME, PMAIN, PSTAGE2_RET in FR.
    do 11 zstep. release_frame FR ST (usp0 + -48). zstep.
    replace (ret_pc (Z_to_bv 64 Symbols.Plain.s_libc_start_main_stage2_p44)) with
      (Z_to_bv 64 Symbols.Plain.s_libc_start_main_stage2_p44) by (symmetry; rpc).
    zstep.
    apply evt_done. eapply pat_exit_intro; [exact ST| lia| lia| lia| exact RS| exact HP| exact SOF| exact SEF| exact MI| exact ATX].
  Qed.

  Lemma exit2_tail : forall (s : PState) (LB : list block) (x1 t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : mem),
    stk psegs m (LO sp0) (usp0 + -128) ->
    RSTAT TID m -> RHEAP s LB m -> stdout_file m (ps_so s) -> stderr_file m -> mem_inv psegs m ->
    atx_cells0 m \/ atx_cellsR m ->
    evt psegs (pat_exit 2 s)
      (MS (mkR x1 (Z_to_bv 64 (usp0 + -128)) gpv tpv t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 0x13fd8) fc None m (seg_rom psegs)).
  Proof using rc rl sp0 argv envp TID VSP HT. ltac2:(PinC.pin_clear [@rc; @rl; @sp0; @argv; @envp; @TID; @VSP; @HT]).
    intros until m. intros ST RS HP SOF SEF MI ATX. pose proof sp_facts as SF. unfold LO in *.
    zstep. zstep.
    apply evt_done. eapply pat_exit_intro; [exact ST| lia| lia| lia| exact RS| exact HP| exact SOF| exact SEF| exact MI| exact ATX].
  Qed.
End EXITS.
End CANSEC1.
End RDriver_ctx.

Module RF_target_run.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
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
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode Arr FP MonadX.
Import DrvAgree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.Startup_kit
  SharedWalkLemmas.STRW_tac Amo_tac Keeps F_fmt_fp_lib Printf_fmts.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.PImg
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.F_syscalls
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.F_memcpy
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Exit
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.F_printf_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Stdio_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Stdio_kit
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.F_atexit.
Import MallocBlocks MallocTree MallocHINV Malloc_iface.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RMallocRep
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RMallocTree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RMalloc_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.Harness_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RDriver_iface
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RDriver_facts
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RDriver_kit PlainDriver.RDriver_ctx.
Import Prelim STree Malloc OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio
  Driver ProgramModel.Adapter ProgramModel.Harness Prog.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Plain.RunDraw.
Import ListNotations.
Import ITree.Exc.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Open Scope Z_scope.
Open Scope mspec_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.


Import ZArithSel.
Import Stdlib.NArith.NArith.
Import Bytes RunConst.
Import CodeAt.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.Prog.HeapS.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).

Module L_target_run.
Lemma code : code_ok psegs (HeapS.s_target_run Rec_Plain.rec)
  (P12w.target_run_items (HeapS.s_target_run_initialized Rec_Plain.rec) (HeapS.s_malloc Rec_Plain.rec)
    (HeapS.s_memcpy Rec_Plain.rec) (HeapS.s_oft_exit_guard Rec_Plain.rec) (HeapS.s_atexit Rec_Plain.rec)
    (HeapS.s_LLVMFuzzerTestOneInput Rec_Plain.rec) (HeapS.s_emit_printf Rec_Plain.rec) (HeapS.s_free Rec_Plain.rec)
    (HeapS.x_got Rec_Plain.rec + 72) (HeapS.s_oft_argc Rec_Plain.rec)).
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Lemma ord : (((Symbols.Plain.s_read + 0x954) <=? HeapS.x_got Rec_Plain.rec + 72) &&
  ((HeapS.x_got Rec_Plain.rec + 80 <=? HeapS.g___stack_chk_guard Rec_Plain.rec) &&
  ((HeapS.g___stack_chk_guard Rec_Plain.rec + 8 <=? HeapS.s_oft_argc Rec_Plain.rec + 24) &&
  ((HeapS.s_oft_argc Rec_Plain.rec + 256 <=? HeapS.s___stdout_FILE Rec_Plain.rec) &&
  ((HeapS.s___stdout_FILE Rec_Plain.rec + 232 <=? HeapS.s_target_run_initialized Rec_Plain.rec) &&
  ((HeapS.s_target_run_initialized Rec_Plain.rec + 4 =? HeapS.s_oft_in_callback Rec_Plain.rec) &&
  ((HeapS.s_target_run_initialized Rec_Plain.rec + 16 <=? HeapS.s____environ Rec_Plain.rec + 44) &&
  ((HeapS.s____environ Rec_Plain.rec + 48 <=? HeapS.s_finished_atexit Rec_Plain.rec) &&
  ((HeapS.s_finished_atexit Rec_Plain.rec + 544 <=? HeapS.s___stack_chk_guard Rec_Plain.rec) &&
  ((HeapS.s___stack_chk_guard Rec_Plain.rec + 8 <=? HeapS.s___libc Rec_Plain.rec) &&
  ((HeapS.s___libc Rec_Plain.rec + 16 <=? HeapS.s___malloc_context Rec_Plain.rec) &&
  ((HeapS.s___malloc_context Rec_Plain.rec + 928 <=? HeapS.s_ofl_lock Rec_Plain.rec + 32) &&
  ((HeapS.s_ofl_lock Rec_Plain.rec + 1056 <=? Symbols.Plain.Seg.top) &&
  ((Symbols.Plain.Seg.top <=? 0x7fff7f800000) && (0x10000 <=? (Symbols.Plain.s_read + 0x954))))))))))))))))%Z = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aln : Z.eqb (HeapS.s_target_run_initialized Rec_Plain.rec mod 16) 0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mc : lib.Prog.memcpy_c.rmemcpy.rmemcpy_c psegs Rec_Plain.rec.
Proof.
  unfold lib.Prog.memcpy_c.rmemcpy.rmemcpy_c. intros until junk. intros SRC LEN DST SEP MI -> -> -> Hn HA HS.
  pose proof (rw_cells_bound _ _ _ _ DST) as B. cbn [cells_size csize Nat.add] in B.
  pose proof (bytes_at_bound _ _ _ _ SRC) as B2.
  assert (EA : bv_unsigned (Z_to_bv 64 A) = A) by (apply unsigned_lit; lia).
  assert (ES : bv_unsigned (Z_to_bv 64 S) = S) by (apply unsigned_lit; lia).
  assert (En : bv_unsigned (Z_to_bv 64 n) = n) by (apply unsigned_lit; lia).
  eapply evt_mono. { eapply memcpy_spec; [| | | | exact MI]; rewrite ?EA, ?ES, ?En; [exact SRC | exact LEN | exact DST
    | lia]. }
  intros ms' PO. unfold memcpy_post in PO. rewrite EA, ES, En in PO. exact PO.
Qed.
Section CANSEC1. Context {rcT : runConstT}.
Lemma atx : atexit_c.atexit_guard_spec_F_atexit.atexit_guard_spec_F_atexit_c psegs Rec_Plain.rec Symbols.Plain.Seg.top.
Proof. exact atexit_guard_spec. Qed.
Lemma kwa : forall LB iv, ATOP <= fst iv -> rclient_write_ok LB iv.
Proof. intros LB iv H. unfold rclient_write_ok. left. exact H. Qed.
Lemma kws : forall LB iv, (Symbols.Plain.s_read + 0x954) <= fst iv /\ snd iv <= Symbols.Plain.Seg.top
  /\ (snd iv <= HeapS.s___libc Rec_Plain.rec \/ HeapS.s___malloc_context Rec_Plain.rec + 928 <= fst iv)
  /\ (snd iv <= HeapS.s___stack_chk_guard Rec_Plain.rec \/ HeapS.s___stack_chk_guard Rec_Plain.rec + 8 <= fst iv)
  /\ (snd iv <= HeapS.g___stack_chk_guard Rec_Plain.rec \/ HeapS.g___stack_chk_guard Rec_Plain.rec + 8 <= fst iv) ->
  rclient_write_ok LB iv.
Proof. intros LB iv H. unfold rclient_write_ok. right; left. exact H. Qed.
Lemma kwb : forall LB iv, (exists b, In b LB /\ blk_addr b <= fst iv /\ snd iv <= blk_addr b + blk_size b) ->
  rclient_write_ok LB iv.
Proof. intros LB iv H. unfold rclient_write_ok. right; right. exact H. Qed.
End CANSEC1.
End L_target_run.

Section CANSEC1. Context {rcT : runConstT}.
Theorem ptarget_run_proof :
  rmalloc_stmt -> rfree_stmt -> fuzz_one_stmt -> emit_printf_stmt ps_so set_so_ps -> fwritex_stdout_stmt ->
  ptarget_run_stmt.
Proof.
  intros MALLOC FREE FUZZ EMIT FWXO.
  exact (P12tM.tg_cw psegs Rec_Plain.rec (Symbols.Plain.s___EH_FRAME_LIST_END__ + 0x7e8) (Symbols.Plain.s_read + 0x954)
           (Symbols.Plain.Sec.s_got + 0x900) (Symbols.Plain.Seg.top - (Symbols.Plain.Sec.s_got + 0x900))
           Symbols.Plain.Seg.top MALLOC FREE
           rfree_null_spec FUZZ EMIT FWXO L_target_run.atx L_target_run.mc L_target_run.code L_target_run.ord
           L_target_run.aln rclient_write_ok L_target_run.kwa L_target_run.kws L_target_run.kwb
           RMalloc_ifaceP.RHEAP_frame_proof RMalloc_ifaceP.RHEAP_block_range_proof
           RMalloc_ifaceP.RHEAP_blocks_nodup_proof RMalloc_ifaceP.RHEAP_blocks_disjoint_proof RHEAP_ssp
           RHEAP_libc_head rauxv_ok_frame lb_remove_head).
Qed.
End CANSEC1.
End RF_target_run.
