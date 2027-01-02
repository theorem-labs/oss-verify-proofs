(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 11
   section lemmas; 5 definitions and lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3
   section lemmas; aexit_prefix_spec proved by one exact of the ASan top aexit_top of exit's walks (zshared/P5w.v) over
   this build's names; addresses that Symbols.v names written as those names; in aexit_spec, the range side goal of
   ret_pc_even, with no variable and no evar, closed by a boolean computation over its numerals, not by lia. *)
(* Modified by Theorem Labs, 2026-12: 16 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 2 files joined in one, each now a module with its old name; the Require lines
   stand once at the top; the Import lines name the merged file in front of a module that is in one; a qualified name of
   a module of another merged file starts with that file's name; lines that got too long are broken; 2 comments are
   removed in the modules AF_atexit (1), AExit (1); a new comment says what the modules hold; the proofs are the
   sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AF_atexit.v,
   sha256 130850ddffb38eb17c5915e39695f7ed7e487cb72b849d6c5543e24fa41929db;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AExit.v,
   sha256 51eb6776594d3ed221e6cb57c075fa2438abc35d93b3f3b4df2ee50b9645527c. *)
(* 2 modules, each named after the file that it was; other files name them BothExit.<module>. What they hold:
   - the exit path of the ASan+UBSan build: AExit;
   - the table of musl's atexit in memory in the ASan+UBSan build, and the statement about __funcs_on_exit:
     AF_atexit. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.State LinuxProcessSem.Specs LinuxProcessSem.Run Riscv.Prelude
  Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Tac Arr Bytes ITree Nodes
  Decode SysStep RegsEquiv InitMem.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common Require DrvAgree RunDraw
  F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.LibA Require Shadow ITreeA SysStepF
  StrwF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW Require BImg ABase RtCells
  F_syscalls StdioFiles Stdio_kit MonadF.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require ZArithSel Symbols.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Prelim Monad Stdio Driver.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.zshared Require CodeAt P5w.

Module AF_atexit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Tac Arr Bytes ITree
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep RegsEquiv InitMem.
Import DrvAgree.
Import Shadow ITreeA SysStepF.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.ABase
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.RtCells
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
Definition AFUNCS_ON_EXIT : Z := 0x89210.
Definition AATX_CALL : Z := 0x893a0.
Definition AAEF_GUARD : Z := 0x80424.
Definition AAEF_INCB : Z := 0x5d4154.
Definition AATX : Z := 0x5f4ae0.
Definition AATX_N : Z := 544.
Definition ALOCK_FN : Z := 0x934d8.
Definition AUNLOCK_FN : Z := 0x93760.
Definition ALIBC : Z := 0x5f4d20.
Definition ACOV_HOOK : Z := 0x6fa5c.
Definition ACOV_FLAG : Z := 0x1339a0.

Definition atx_cells1 (m : amem) : Prop :=
     rw_cells bsegs m AATX [C1 (Z_to_bv 8 0)]
  /\ rw_cells bsegs m (AATX + 4) [C4 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m (AATX + 8) [C4 (Z_to_bv 64 1)]
  /\ rw_cells bsegs m (AATX + 16) [C8 (Z_to_bv 64 (AATX + 24))]
  /\ rw_cells bsegs m (AATX + 24) [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m (AATX + 32) [C8 (Z_to_bv 64 AATX_CALL)]
  /\ rw_cells bsegs m (AATX + 288) [C8 (Z_to_bv 64 ACOV_HOOK)].

Definition atx_cells2 (m : amem) : Prop :=
     rw_cells bsegs m AATX [C1 (Z_to_bv 8 0)]
  /\ rw_cells bsegs m (AATX + 4) [C4 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m (AATX + 8) [C4 (Z_to_bv 64 2)]
  /\ rw_cells bsegs m (AATX + 16) [C8 (Z_to_bv 64 (AATX + 24))]
  /\ rw_cells bsegs m (AATX + 24) [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m (AATX + 32) [C8 (Z_to_bv 64 AATX_CALL)]
  /\ rw_cells bsegs m (AATX + 288) [C8 (Z_to_bv 64 ACOV_HOOK)]
  /\ rw_cells bsegs m (AATX + 40) [C8 (Z_to_bv 64 AATX_CALL)]
  /\ rw_cells bsegs m (AATX + 296) [C8 (Z_to_bv 64 AAEF_GUARD)].

Definition atx_cellsR (m : amem) : Prop := atx_cells2 m /\ rw_cells bsegs m AAEF_INCB [C1 (Z_to_bv 8 0)].

Definition atx_exit (m : amem) : Prop := atx_cells1 m \/ atx_cellsR m.

Definition atx_addr (a : Z) : Prop := (AATX <= a < AATX + AATX_N) \/ (AAEF_INCB <= a < AAEF_INCB + 1).
Definition atx_addrA (a : Z) : Prop := AATX <= a < AATX + AATX_N.

Local Ltac tr AG HP H := eapply rw_cells_magree; [exact AG| exact H| intros a Ha; apply HP; cbn in Ha; lia].
Lemma atx_cells1_agree : forall (P : Z -> Prop) m m', magree bsegs P m m' -> (forall a, atx_addrA a -> P a) -> atx_cells1 m -> atx_cells1 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP H. unfold atx_cells1, atx_addrA, AATX, AATX_N in *. destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
  split; [tr AG HP A1|]. split; [tr AG HP A2|]. split; [tr AG HP A3|]. split; [tr AG HP A4|]. split; [tr AG HP A5|]. split; [tr AG HP A6| tr AG HP A7].
Qed.
Lemma atx_cells2_agree : forall (P : Z -> Prop) m m', magree bsegs P m m' -> (forall a, atx_addrA a -> P a) -> atx_cells2 m -> atx_cells2 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP H. unfold atx_cells2, atx_addrA, AATX, AATX_N in *. destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  split; [tr AG HP A1|]. split; [tr AG HP A2|]. split; [tr AG HP A3|]. split; [tr AG HP A4|]. split; [tr AG HP A5|]. split; [tr AG HP A6|].
  split; [tr AG HP A7|]. split; [tr AG HP A8| tr AG HP A9].
Qed.
Lemma atx_cellsR_agree : forall (P : Z -> Prop) m m', magree bsegs P m m' -> (forall a, atx_addr a -> P a) -> atx_cellsR m -> atx_cellsR m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP [H C]. split.
  - eapply atx_cells2_agree; [exact AG| | exact H]. intros a Ha. apply HP. left. exact Ha.
  - eapply rw_cells_magree; [exact AG| exact C| intros a Ha; apply HP; right; unfold AAEF_INCB in *; cbn in Ha; lia].
Qed.
Lemma atx_exit_agree : forall (P : Z -> Prop) m m', magree bsegs P m m' -> (forall a, atx_addr a -> P a) -> atx_exit m -> atx_exit m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP [H|H].
  - left. eapply atx_cells1_agree; [exact AG| | exact H]. intros a Ha. apply HP. left. exact Ha.
  - right. eapply atx_cellsR_agree; [exact AG| exact HP| exact H].
Qed.
Lemma atx_cells1_munch : forall W m m', munch W m m' -> wmono bsegs m m' -> (forall a, atx_addrA a -> outside W a) -> atx_cells1 m -> atx_cells1 m'.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' MU WM HW. apply (atx_cells1_agree _ _ _ (magree_of_munch _ _ _ _
  MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma atx_cellsR_munch : forall W m m', munch W m m' -> wmono bsegs m m' -> (forall a, atx_addr a -> outside W a) -> atx_cellsR m -> atx_cellsR m'.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' MU WM HW. apply (atx_cellsR_agree _ _ _ (magree_of_munch _ _ _ _
  MU WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma atx_exit_munch : forall W m m', munch W m m' -> wmono bsegs m m' -> (forall a, atx_addr a -> outside W a) -> atx_exit m -> atx_exit m'.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' MU WM HW. apply (atx_exit_agree _ _ _ (magree_of_munch _ _ _ _ MU
  WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma atx_exit_of_cells1 : forall m, atx_cells1 m -> atx_exit m.  Proof using . ltac2:(PinC.pin_clear []). intros m H;
  left; exact H. Qed.
Lemma atx_exit_of_cellsR : forall m, atx_cellsR m -> atx_exit m.  Proof using . ltac2:(PinC.pin_clear []). intros m H;
  right; exact H. Qed.

Definition atx_cells1w (m : amem) : Prop :=
  atx_cells1 m /\ rw_cells bsegs m (AATX + 40) [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m (AATX + 296) [C8 (Z_to_bv 64 0)].



Definition funcs_on_exitA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (AATX, AATX + 24)] m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).

Definition funcs_on_exit_specA_stmt : Prop :=
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (cdt thr sec : byte) (tm1 : word),
    stk bsegs m lo (bv_unsigned sp) ->
    atx_exit m ->
    rw_cells bsegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    rw_cells bsegs m ACOV_FLAG [C1 (Z_to_bv 8 0)] ->
    mem_inv bsegs m ->
    (lo <= bv_unsigned sp - 48)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG ->
    evtF bsegs RNG (funcs_on_exitA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AFUNCS_ON_EXIT) fc None m (seg_rom bsegs)).
End CANSEC1.
End AF_atexit.

Module AExit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.Decode
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib.SysStep.
Import Prelim OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Spec.Monad Stdio Driver.
Import Shadow ITreeA.
Import F_fmt_fp_lib.
Import BImg OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.Stdio_kit
  OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF.
Import BothExit.AF_atexit.
Import StrwF SysStepF.
Import OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Common.RunDraw.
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
Local Ltac zs_idioms ::= SFModel.zs_idioms_sf.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ITree.Exc.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.
Definition RSTDIN : Z := 0x9e068.
Definition stdin_cells : list cell :=
  [C4 (Z_to_bv 64 9); C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stdio_close); C8 z64; C8 z64;
   C8 z64; C8 z64; C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stdio_read); C8 z64;
   C8 (Z_to_bv 64 Symbols.AsanUbsan.s___stdio_seek); C8 (Z_to_bv 64 0x5f55a8); C8 (Z_to_bv 64 1024); C8 z64; C8 z64;
   C4 z64; C4 z64; C8 z64; C4 z64; C4 (Z_to_bv 64 0xffffffff)].

Section StdioExitStatement2.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Definition stdio_exit_spec_stmt2 : Prop :=
    forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (s : St) (guard : word)
           (cdt thr sec : byte) (tm1 : word),
      stk bsegs m lo (bv_unsigned sp) ->
      rw_cells bsegs m Symbols.AsanUbsan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
      rw_cells bsegs m 0x5f5188 [C8 z64] ->
      rw_cells bsegs m Symbols.AsanUbsan.s___stdin_used [C8 (Z_to_bv 64 RSTDIN)] ->
      rw_cells bsegs m RSTDIN stdin_cells ->
      rw_cells bsegs m Symbols.AsanUbsan.s___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] ->
      rw_cells bsegs m Symbols.AsanUbsan.s___stderr_used [C8 (Z_to_bv 64 RSTDERR)] ->
      stdout_file m (get_so s) -> stderr_file m ->
      rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells bsegs m ssp_guard [C8 guard] ->
      mem_inv bsegs m ->
      tp = Z_to_bv 64 RTP ->
      (lo <= bv_unsigned sp - 160)%Z -> (GLOBALS_TOP <= lo)%Z ->
      rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> rng0 RNG ->
      (bv_unsigned sp < 2^47)%Z ->
      implAM RNG (stdout_exit_flush get_so set_so) s
            (stdio_exit_post set_so ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo guard m s)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 Symbols.AsanUbsan.s___stdio_exit) fc None m (seg_rom bsegs)).
End StdioExitStatement2.

End CANSEC1.
Ltac sort_lits :=
  repeat (match goal with H : rw_cells bsegs _ (Zpos ?p) _ |- _ =>
            tryif (match goal with H' : rw_cells bsegs _ (Zpos ?p') _ |- _ =>
                     lazymatch eval vm_compute in (Z.ltb (Zpos p') (Zpos p)) with true => idtac | false => fail end end)
            then fail
            else (move H at bottom; lazymatch type of H with ?T => change T with (sf_hide T) in H end)
          end); sf_unhide.
Ltac hstep := sort_lits; zstep; fix_lit_store.
Ltac hyp_by_addr :=
  lazymatch goal with
  | |- rw_cells _ _ ?A _ => match goal with H : rw_cells _ _ A _ |- _ => exact H end
  | |- bytes_at _ _ ?A _ => match goal with H : bytes_at _ _ A _ |- _ => exact H end
  | |- stk _ _ _ _ => match goal with H : stk _ _ _ _ |- _ => exact H end
  | |- mem_inv _ _ => match goal with H : mem_inv _ _ |- _ => exact H end
  end.
Ltac astep := hstep; try (first [if_true | if_false]).
Ltac at_pc p := lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 ?q) _ _ _ _) => constr_eq q p end.
Ltac steps_to p := repeat (tryif at_pc p then fail else astep).

Section CANSEC2. Context {rc : runConstT}.
Lemma a_Exit_specM : forall {St : Type} RNG (s : St) (code : Z) (Q : Empty_set -> St -> machine_state -> Prop)
    ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem),
  mem_inv bsegs m ->
  a0 = Z_to_bv 64 code ->
  implAM RNG (msys (NExit code) dec_exit) s Q
       (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
           F (Z_to_bv 64 Symbols.AsanUbsan.s__Exit) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until m. intros MI ->.
  apply implAM_sys; [exact I|]. do 2 zstep. step_ecall.
  split; [ at_nodeA_solve | intros rsp a H; cbn in H; discriminate H ].
Qed.

Definition MDTOR_DEPTH : Z := 1024.
Definition MDTOR_W : list (Z * Z) :=
  [(Symbols.AsanUbsan.s____asan_globals_registered, 0x9e448); (Symbols.AsanUbsan.Sec.s_bss_pf70, 0x9f3b8);
   (0x7fffc1a4, 0x7fffc1fc); (0x7fffc1fc, 0x7fffc530); (0x8000bc30, 0x8000bc88)]%Z.

Definition module_dtor_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 1024, bv_unsigned sp); (Symbols.AsanUbsan.s____asan_globals_registered, 0x9e448);
              (Symbols.AsanUbsan.Sec.s_bss_pf70, 0x9f3b8); (0x7fffc1a4, 0x7fffc1fc); (0x7fffc1fc, 0x7fffc530);
              (0x8000bc30, 0x8000bc88)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp).

Definition module_dtor_stmt (PRE : mem -> Prop) : Prop :=
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : mem) (lo : Z),
    PRE m ->
    stk bsegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - MDTOR_DEPTH) -> (KHIGH <= lo) ->
    mem_inv bsegs m ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W ->
    evtF bsegs RNG (module_dtor_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.AsanUbsan.s_asan_module_dtor) fc None m (seg_rom bsegs)).

Definition AEXIT_W1 (sp : Z) : list (Z * Z) :=
  [(sp - 48 - MDTOR_DEPTH, sp); (Symbols.AsanUbsan.s_exit_exit_lock, 0x5f4d04);
   (Symbols.AsanUbsan.s_finished_atexit, 0x5f4af8); (Symbols.AsanUbsan.s___do_fini___finalized, 0x9e491)]%Z.
Definition AEXIT_W (sp : Z) : list (Z * Z) := AEXIT_W1 sp ++ MDTOR_W.

Definition aexit_prefix_post (sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo code t : Z) (ra : word) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR (Z_to_bv 64 0x89460) (Z_to_bv 64 (bv_unsigned sp + -16)) gp (Z_to_bv 64 RTP) t0 t1 t2 (Z_to_bv 64 code) s1
                 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.AsanUbsan.s___stdio_exit) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 48 - 1024, bv_unsigned sp); (Symbols.AsanUbsan.s_exit_exit_lock, 0x5f4d04);
              (Symbols.AsanUbsan.s_finished_atexit, 0x5f4af8); (Symbols.AsanUbsan.s___do_fini___finalized, 0x9e491);
              (Symbols.AsanUbsan.s____asan_globals_registered, 0x9e448); (Symbols.AsanUbsan.Sec.s_bss_pf70, 0x9f3b8);
              (0x7fffc1a4, 0x7fffc1fc); (0x7fffc1fc, 0x7fffc530); (0x8000bc30, 0x8000bc88)]%Z m m'
    /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp + -16)
    /\ rw_cells bsegs m' (bv_unsigned sp + -16) [C8 s0; C8 ra]
    /\ rw_cells bsegs m' 0x5d49e8 [C4 (Z_to_bv 64 t)]
    /\ rw_cells bsegs m' Symbols.AsanUbsan.s_exit_exit_lock [C4 (Z_to_bv 64 t)]
    /\ rw_cells bsegs m' Symbols.AsanUbsan.s___do_fini___finalized [C1 (Z_to_bv 8 1)].

Section Prefix.
  Variable PRE : mem -> Prop.
  Hypothesis MDTOR : module_dtor_stmt PRE.
  Hypothesis PRE_frame : forall sp m m', PRE m -> (KHIGH <= sp - 48 - MDTOR_DEPTH)%Z -> munch (AEXIT_W1 sp) m m' -> wmono bsegs m m' -> PRE m'.
  Hypothesis FOE : funcs_on_exit_specA_stmt.

  Ltac nlit := try rewrite !sx32_lit by lia; try rewrite !swrap32_small by lia; try rewrite !Z.add_0_r.
  Lemma aexit_prefix_spec : forall RNG ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : mem) (lo : Z) (code t : Z) (cdt thr sec : byte) (tm1 dso : word),
    PRE m ->
    stk bsegs m lo (bv_unsigned sp) ->
    rw_cells bsegs m 0x5d49e8 [C4 (Z_to_bv 64 t)] ->
    rw_cells bsegs m Symbols.AsanUbsan.s_exit_exit_lock [C4 z64] ->
    rw_cells bsegs m Symbols.AsanUbsan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    atx_exit m ->
    rw_cells bsegs m Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)] ->
    rw_cells bsegs m 0x9a590 [C8 (Z_to_bv 64 0x99370); C8 (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_fini_array)] ->
    rw_cells bsegs m Symbols.AsanUbsan.Sec.s_fini_array
      [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_asan_module_dtor); C8 (Z_to_bv 64 Symbols.AsanUbsan.s___do_fini)] ->
    rw_cells bsegs m Symbols.AsanUbsan.s___do_fini___finalized [C1 (Z_to_bv 8 0)] ->
    rw_cells bsegs m 0x998a8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s___cxa_finalize); C8 z64] ->
    rw_cells bsegs m Symbols.AsanUbsan.s___dso_handle [C8 dso] ->
    mem_inv bsegs m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 48 - MDTOR_DEPTH)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W ->
    evtF bsegs RNG (aexit_prefix_post sp gp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo code t ra m)
        (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 Symbols.AsanUbsan.s_exit) fc None m (seg_rom bsegs)).
  Proof using PRE MDTOR PRE_frame FOE.
    (* k1 to k6: the bounds of MDTOR_W's last three windows. *)
    exact (P5w.aexit_top bsegs Symbols.AsanUbsan.s_exit Symbols.AsanUbsan.s____environ
      Symbols.AsanUbsan.s_exit_exit_lock Symbols.AsanUbsan.s___funcs_on_exit Symbols.AsanUbsan.s___libc_exit_fini
      Symbols.AsanUbsan.s___stdio_exit Symbols.AsanUbsan.s__Exit Symbols.AsanUbsan.s___libc
      Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE Symbols.AsanUbsan.s_finished_atexit
      Symbols.AsanUbsan.s_oft_in_callback (Symbols.AsanUbsan.Sec.s_got + 0xd18) Symbols.AsanUbsan.s__ZL7preinit
      Symbols.AsanUbsan.Sec.s_fini_array Symbols.AsanUbsan.s_asan_module_dtor Symbols.AsanUbsan.s___do_fini
      Symbols.AsanUbsan.s___do_fini___finalized (Symbols.AsanUbsan.Sec.s_got + 0x30) Symbols.AsanUbsan.s___cxa_finalize
      Symbols.AsanUbsan.s___dso_handle Symbols.AsanUbsan.s____asan_globals_registered
      Symbols.AsanUbsan.s___do_init___initialized Symbols.AsanUbsan.s_allow_after_dynamic_init
      (fst (nth 2 MDTOR_W (0, 0))) (snd (nth 2 MDTOR_W (0, 0))) (fst (nth 3 MDTOR_W (0, 0)))
      (snd (nth 3 MDTOR_W (0, 0))) (fst (nth 4 MDTOR_W (0, 0))) (snd (nth 4 MDTOR_W (0, 0)))
      (Symbols.AsanUbsan.Sec.s_got + 0xd20) (Symbols.AsanUbsan.s_call + 4) (Symbols.AsanUbsan.Sec.s_got + 0x38)
      (Symbols.AsanUbsan.Sec.s_rodata + 0x15fd0) AATX_N atx_addr atx_exit funcs_on_exitA_post funcs_on_exit_specA_stmt
      eq_refl atx_exit_munch eq_refl eq_refl ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
      ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
      ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
      ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity)
      ltac:(apply CodeAt.code_okb_sound; vm_compute; reflexivity) ltac:(vm_compute; reflexivity) PRE MDTOR PRE_frame
      FOE).
  Qed.
End Prefix.

Section ExitProof.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Variable PRE : mem -> Prop.
  Hypothesis MDTOR : module_dtor_stmt PRE.
  Hypothesis PRE_frame : forall sp m m', PRE m -> (KHIGH <= sp - 48 - MDTOR_DEPTH)%Z -> munch (AEXIT_W1 sp) m m' -> wmono bsegs m m' -> PRE m'.
  Hypothesis FOE : funcs_on_exit_specA_stmt.
  Hypothesis stdio_exit_spec : stdio_exit_spec_stmt2 get_so set_so.

  Lemma aexit_spec : forall RNG (s : St) (Q : Empty_set -> St -> machine_state -> Prop)
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : mem) (lo : Z) (code t : Z) (cdt thr sec : byte) (tm1 dso guard : word),
    PRE m ->
    stk bsegs m lo (bv_unsigned sp) ->
    rw_cells bsegs m 0x5d49e8 [C4 (Z_to_bv 64 t)] ->
    rw_cells bsegs m Symbols.AsanUbsan.s_exit_exit_lock [C4 z64] ->
    rw_cells bsegs m Symbols.AsanUbsan.s___libc [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    atx_exit m ->
    rw_cells bsegs m Symbols.AsanUbsan.s__ZN8__sancov12_GLOBAL__N_119pc_guard_controllerE [C1 (Z_to_bv 8 0)] ->
    rw_cells bsegs m 0x9a590 [C8 (Z_to_bv 64 0x99370); C8 (Z_to_bv 64 Symbols.AsanUbsan.Sec.s_fini_array)] ->
    rw_cells bsegs m Symbols.AsanUbsan.Sec.s_fini_array
      [C8 (Z_to_bv 64 Symbols.AsanUbsan.s_asan_module_dtor); C8 (Z_to_bv 64 Symbols.AsanUbsan.s___do_fini)] ->
    rw_cells bsegs m Symbols.AsanUbsan.s___do_fini___finalized [C1 (Z_to_bv 8 0)] ->
    rw_cells bsegs m 0x998a8 [C8 (Z_to_bv 64 Symbols.AsanUbsan.s___cxa_finalize); C8 z64] ->
    rw_cells bsegs m Symbols.AsanUbsan.s___dso_handle [C8 dso] ->
    rw_cells bsegs m 0x5f5188 [C8 z64] ->
    rw_cells bsegs m Symbols.AsanUbsan.s___stdin_used [C8 (Z_to_bv 64 RSTDIN)] ->
    rw_cells bsegs m RSTDIN stdin_cells ->
    rw_cells bsegs m Symbols.AsanUbsan.s___stdout_used [C8 (Z_to_bv 64 RSTDOUT)] ->
    rw_cells bsegs m Symbols.AsanUbsan.s___stderr_used [C8 (Z_to_bv 64 RSTDERR)] ->
    stdout_file m (get_so s) -> stderr_file m ->
    rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells bsegs m ssp_guard [C8 guard] ->
    mem_inv bsegs m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < 4194304)%Z -> (lo <= bv_unsigned sp - 48 - MDTOR_DEPTH)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG -> Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W -> rng0 RNG ->
    (bv_unsigned sp < 2^47)%Z ->
    implAM RNG (Driver.exit_model (io_S get_so set_so) code) s Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 Symbols.AsanUbsan.s_exit) fc None m (seg_rom bsegs)).
  Proof using St get_so set_so PRE MDTOR PRE_frame FOE stdio_exit_spec. ltac2:(PinC.pin_clear [@St; @get_so; @set_so;
    @PRE; @MDTOR; @PRE_frame; @FOE; @stdio_exit_spec]).
    intros until guard. intros HPRE ST TID EXL LIBC ATX COV GF FA FINZ GCX DSO OFL SIN SINF SOU SEU SOF SEF GG GU MI -> -> Ht LO KH RSTK RIMG RW RG0 SP47.
    pose proof KH as KH'. unfold KHIGH in KH'. unfold MDTOR_DEPTH in LO.
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    destruct SOF as (flg & mode & tail & bufb & SOF1 & SOF2 & SOF3 & SOF4 & SOF5 & SOF6).
    destruct SEF as (flg' & mode' & ee & wend' & tail' & SEF1).
    unfold file_cells in SOF1, SEF1. unfold got_ssp, ssp_guard in GG, GU. unfold RSTDIN, stdin_cells in SIN, SINF.
    unfold Driver.exit_model.
    eapply (implAM_bind RNG _ _ s
              (fun _ _ ms' => exists sp' gp' tp' x5 x6 x7 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 m',
                 ms' = MS (mkR (Z_to_bv 64 0x89460) sp' gp' tp' x5 x6 x7 (Z_to_bv 64 code) x9 x10 x11 x12 x13 x14 x15 x16 x17
                               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                          F (Z_to_bv 64 0x89460) fc None m' (seg_rom bsegs) /\ mem_inv bsegs m')).
    -
      change (io_exit (io_S get_so set_so)) with (stdout_exit_flush get_so set_so).
      apply implAM_from_evt.
      call (aexit_prefix_spec PRE MDTOR PRE_frame FOE RNG);
        try first [ exact HPRE | eassumption | reflexivity | unfold MDTOR_DEPTH; lia | exact KH | exact RW ].
      all: try (lazymatch goal with |- rng _ _ _ => first [exact RSTK | exact RIMG] end).
      name_sp sp (-16)%Z.
      pose proof stdio_exit_spec as SE. unfold stdio_exit_spec_stmt2, got_ssp, ssp_guard, GLOBALS_TOP, RSTDIN, stdin_cells in SE.
      apply evtF_done. eapply implAM_mono; [eapply (SE RNG)|].
      all: lazymatch goal with
           | |- forall _, _ =>
               intros [] s' ms' PO; cbn [fst snd] in PO; unfold stdio_exit_post in PO;
               destruct_exs PO; destruct PO as (E & PO); subst ms'; cbn [fst snd];
               replace (ret_pc (Z_to_bv 64 0x89460)) with (Z_to_bv 64 0x89460) by (symmetry; apply ret_pc_even;
                 [split; [apply (proj1 (Z.leb_le _ _)) | apply (proj1 (Z.ltb_lt _ _))]; reflexivity | reflexivity]);
               do 30 eexists; split; [cbv delta [mkR]; reflexivity | destruct PO as (_ & _ & MIq & _); exact MIq]
           | |- stdout_file _ _ => exists flg, mode, tail, bufb; exact (conj SOF1 (conj SOF2 (conj SOF3 (conj SOF4 (conj SOF5 SOF6)))))
           | |- stderr_file _ => exists flg', mode', ee, wend', tail'; exact SEF1
           | |- rng _ _ _ => unname_sp; first [ eapply rng_sub'; [exact RSTK | lia] | exact RIMG ]
           | |- rng0 _ => exact RG0
           | |- _ => unname_sp; first [ hyp_by_addr | reflexivity | lia | assumption ]
           end.
    -
      clear SOF1 SOF2 SOF3 SOF4 SOF5 SOF6 SEF1.
      intros [] s' ms' PO. destruct_exs PO. destruct PO as [-> MI']. 
      apply implAM_from_evt. zstep. zstep. apply evtF_done.
      apply a_Exit_specM; [exact MI' | reflexivity].
  Qed.
End ExitProof.
End CANSEC2.
End AExit.
