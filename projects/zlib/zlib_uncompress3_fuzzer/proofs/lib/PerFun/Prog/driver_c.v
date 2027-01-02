(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: restated over the image's segments and the family's symbol record, from projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/StdioFiles.v (lines 16-18, 20-25, 27-32, 34-48, 50-52, 58, 60-71, 73-92: z64, RTP, GLOBALS_TOP, file_cells, RSTDOUT and 9 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_syscalls.v (lines 206-207: got_ssp, ssp_guard); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Exit.v (lines 18, 116-117, 119-143: rsegs, exit_spec with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Startup_A.v (line 25: RTD); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/F_atexit.v (lines 18, 20, 23-26, 32-35, 37-40, 42: mem, PATX_CALL, PAEF_GUARD, PAEF_INCB, PATX and 3 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Startup.v (lines 22, 25, 28-30, 32-33, 37-38, 40-89, 112-114, 116, 118, 120-124, 127, 153, 155-158: rsegs, pentry, usp0, pcrt_written, pimg and 8 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Startup_B.v (lines 151-152: canary_bytes, canary_of); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Harness_iface.v (lines 20, 22-23, 26, 28, 30-31, 37-50, 52-71: mem, PFUZZ_ENTRY, HARNESS_STACK, harness_cells, stderr_file0 and 2 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RMalloc_iface.v (lines 24, 74-78: rclient_range with its section's context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/RDriver_iface.v (lines 22, 24, 27, 30, 32-34, 37, 40-63, 67-69, 71-78, 108-111, 113-114, 116-117, 119-121, 139-152, 154-172: mem, PEXIT, PTARGET_RUN, PFUZZ_INIT, PGOT_FUZZ_INIT and 11 more with their sections' context); projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PImg.v (line 107: PREAD_STAGE), at theorem-labs/oss-verify-proofs@07c9dc0b0c67; MallocCtrl Required here, which it loaded through MallocBlocks, MallocHINV, MallocRep and malloc_c before. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken; 2 comments are reworded. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/checksum_fuzzer/proofs/lib/Prog/driver_c.v, SHA-256
   d83083633fb4ce0addd23c192bad3052bba673065eb2aac7aa926cf7d758dc70 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/Harness_iface.v, SHA-256
   f422ea3f6e1cc99b5c3dfdb0becc9c3e0f5bf2e55ad1d77282c9d566618dd6f7; offsets and lengths of one binary became fields of
   the record, or went to the build's own file; the harness's contract: a model with choices, a static buffer that a
   call may change; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: one item that nothing uses left out; loads and names of other files brought up to
   date. *)
(* Modified by Theorem Labs, 2026-12: made from projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/Prog/driver_c.v,
   SHA-256 c7e41d322c30af6d470d8d457d9b5bab2ba9fc1aca04ca47863f381b627b5133; with the module paths of this target. *)
(** * Driver-level statements, musl heap family

    Module [driver] holds the statements about the driver (startup to main, main, target_run, the fuzz entry, exit
    and __stdio_exit) over the image's segments [segs], the family's symbol record [SY], the numbers [k1] to [k7]
    ([k1] to [k5] are the malloc contract's, [k6] is the end of .bss, [k7] the depth of the stack range below the
    initial sp), the image's entry point [ipc] and its program headers [phdrs], each sentence once.  A statement that
    the builds' files prove as a lemma <lemma> is the definition [<lemma>_stmt] here; the others have the builds'
    names.  RHEAP and the heap representation are the malloc contract's (malloc_c.rmalloc), named here by notations.
    Framework: OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase MemImageType.
From Stdlib Require Import ZArith.
From Stdlib Require Import NArith.
From Stdlib Require Import List.
From Stdlib Require Import Lia.
From Stdlib Require Import Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.LinuxProcessSem Require Import RiscvSemantics.
From LinuxProcessSemantics.LinuxProcessSem Require Import MemImageType.
From LinuxProcessSemantics.LinuxProcessSem Require Import State.
From LinuxProcessSemantics.LinuxProcessSem Require Import Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From LinuxProcessSemantics.Riscv Require Import Instr.
From LinuxProcessSemantics.Riscv Require Import Decode.
From LinuxProcessSemantics.Riscv Require Import DecodeC.
From LinuxProcessSemantics.Riscv Require Import Sem.
From LinuxProcessSemantics.Riscv Require Import Fpu.
From LinuxProcessSemantics.LinuxProcessSem.Sys.Fs Require Import Namei.
From LinuxProcessSemantics.LinuxProcessSem Require Import StackLayout.
From LinuxProcessSemantics.LinuxProcessSem Require Import Specs.
From stdpp Require Import gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Tac.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import ITree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Nodes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import Decode.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import Prelim.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require StdioAnd5More.
Import StdioAnd5More.Monad.
Import StdioAnd5More.Stdio.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  SysStepAndMonadX.
Import SysStepAndMonadX.SysStep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More.
Import RegsEquivAnd2More.RegsEquiv.
Import StdioAnd5More.Driver.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More.
Import SFW1_lemmasAnd2More.DrvAgree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require Import
  RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import RunConst.
Import RegsEquivAnd2More.Image.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More.
Import MemAnd3More.FP.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require MallocCtrl.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  Malloc_ifaceAnd2More.
Import Malloc_ifaceAnd2More.MallocBlocks.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Import Prog.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  MallocRep.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  WalkAndLiaTier0U.
Import WalkAndLiaTier0U.Walk.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require Import
  SFModel.
Import Malloc_ifaceAnd2More.MallocHINV.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require Import
  ProgDeps.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
Import MemAnd3More.Mem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import CkWord.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require Import HeapS.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require RSimAnd8More
  CRSimAnd7More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require malloc_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require AD_main_C_generalAnd6More
  driver_c_generalAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require malloc_c_data.
Import ListNotations.
Import ITree.Exc.
Local Coercion zw : Z >-> bv.
(* a parameter that stands for a nat numeral (a byte count) *)
Local Coercion Z.to_nat : Z >-> nat.

Module driver.
Import AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface
  driver_c_generalAnd3More.driver_c_general.driver driver_c_generalAnd3More.driver_c_general.driver_2.
(* The contract of the builds Plain and Ubsan. *)
Section Img.
Context (segs : list Segment) (SY : HeapS.t) (k1 k2 k3 k4 k5 k6 k7 : Z) (ipc : N) (phdrs : PhdrInfo).
Notation RCTX := (malloc_c.rmalloc.RCTX SY).
Notation RGOT_SSP := (malloc_c.rmalloc.RGOT_SSP SY).
Notation RSSP_GUARD := (malloc_c.rmalloc.RSSP_GUARD SY).
Notation RHEAP := (malloc_c.rmalloc.RHEAP segs SY k1 k2 k3 k4).
Notation RLIBC := (malloc_c.rmalloc.RLIBC SY).
Notation RERRNO := (malloc_c_data.rmalloc.RERRNO SY).
Notation rauxv_ok := (malloc_c.rmalloc.rauxv_ok segs SY).
Notation RATP := (malloc_c_data.rmalloc.RATP SY).
Notation rclient_addr := (malloc_c.rmalloc.rclient_addr SY k2 k5).
Local Open Scope Z_scope.
Notation z64 := (Z_to_bv 64 0) (only parsing).
Local Open Scope Z_scope.
Notation RSTDOUT := (HeapS.s___stdout_FILE SY)%Z (only parsing).
Local Open Scope Z_scope.
Notation RSTDERR := (HeapS.s_oft_argc SY + 24)%Z%Z (only parsing).
Local Open Scope Z_scope.
Notation RSTDOUT_BUF := (HeapS.s_ofl_lock SY + 32)%Z%Z (only parsing).
Local Open Scope Z_scope.
Notation F_STDOUT_WRITE := (HeapS.s___stdout_write SY)%Z (only parsing).
Local Open Scope Z_scope.
Notation F_STDIO_WRITE := (HeapS.s___stdio_write SY)%Z (only parsing).
Local Open Scope Z_scope.
Notation RSTDERR_BUF := (HeapS.s_ofl_lock SY + 24)%Z%Z (only parsing).
Section B1.
  Local Open Scope Z_scope.
  Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
    [C4 flags; C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 (HeapS.s___stdio_close SY));
     C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 z64; C8 (Z_to_bv 64 wbase); C8 z64;
     C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 (HeapS.s___stdio_seek SY)); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
     C8 z64; C8 z64; C4 (Z_to_bv 64 fd); C4 z64; C8 z64; C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 z64;
     CB 80 tail].
  Definition stdout_file (m : word -> option byte) (so : stdout_st) : Prop :=
    exists (flags mode : word) (tail bufbytes : list byte),
      rw_cells segs m RSTDOUT
        (file_cells flags
           (if so_active so then RSTDOUT_BUF + 1024 else 0)%Z
           (if so_active so then RSTDOUT_BUF + zlength (so_buf so) else 0)%Z
           (if so_active so then RSTDOUT_BUF else 0)%Z
           (if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE)
           RSTDOUT_BUF 1024 1 mode
           (if so_lbf_nl so then 10 else 0xffffffff)%Z tail)
      /\ Z.land (bv_unsigned flags) 72 = 0%Z
      /\ rw_cells segs m RSTDOUT_BUF [CB 1024 bufbytes]
      /\ firstn (length (so_buf so)) bufbytes = to_bytes (so_buf so)
      /\ (zlength (so_buf so) <= 1024)%Z
      /\ (so_active so = false -> so_buf so = []).
  Definition stderr_file (m : word -> option byte) : Prop :=
    exists (flags mode : word) (e wend : Z) (tail : list byte),
      rw_cells segs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail).
  Definition GLOBALS_TOP : Z := k5.
End B1.
Section B2.
  Local Open Scope bv_scope.
  Definition got_ssp := (HeapS.g___stack_chk_guard SY)%Z.
  Definition ssp_guard := (HeapS.s___stack_chk_guard SY)%Z.
End B2.
Local Open Scope Z_scope.
Notation RTP := (HeapS.s____environ SY + 208)%Z%Z (only parsing).
Section B3.
  Local Open Scope Z_scope.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Definition stdio_exit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (guard : word) (m : word -> option byte) (s : St) : unit -> St -> machine_state -> Prop :=
    fun _ s' ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 so' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom segs)
      /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, (HeapS.s___stdout_used SY)); (RSTDOUT_BUF, k6)]%Z m m'
      /\ wmono segs m m' /\ mem_inv segs m'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ s' = set_so so' s
      /\ stdout_file m' so' /\ so_buf so' = []
      /\ stderr_file m'
      /\ rw_cells segs m' got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells segs m' ssp_guard [C8 guard].
  Definition stdio_exit_spec_stmt : Prop :=
    forall ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
           (F : bvmap 5 word) (fc : bv 32) (m : word -> option byte) (lo : Z) (s : St) (guard : word)
           (cdt thr sec : byte) (tm1 : word),
      stk segs m lo (bv_unsigned sp) ->
      rw_cells segs m (HeapS.s___libc SY) [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
      rw_cells segs m (HeapS.s_ofl_lock SY + 8)%Z [C8 z64] ->
      rw_cells segs m (HeapS.s___stdin_used SY) [C8 z64] ->
      rw_cells segs m (HeapS.s___stdout_used SY) [C8 (Z_to_bv 64 RSTDOUT)] ->
      rw_cells segs m (HeapS.s___stderr_used SY) [C8 (Z_to_bv 64 RSTDERR)] ->
      stdout_file m (get_so s) -> stderr_file m ->
      rw_cells segs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells segs m ssp_guard [C8 guard] ->
      mem_inv segs m ->
      tp = Z_to_bv 64 RTP ->
      (lo <= bv_unsigned sp - 160)%Z -> (GLOBALS_TOP <= lo)%Z ->
      (bv_unsigned sp < 2^47)%Z ->
      implM segs (stdout_exit_flush get_so set_so) s
            (stdio_exit_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo guard m s)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 (HeapS.s___stdio_exit SY)) fc None m (seg_rom segs)).
End B3.
Local Open Scope bv_scope.
Notation rsegs_1 := segs.
Local Open Scope bv_scope.
Notation RTD := (HeapS.s____environ SY + 8)%Z%Z (only parsing).
Local Open Scope bv_scope.
Local Open Scope Z_scope.
Notation mem_1 := (word -> option byte).
Section B4.
  Local Open Scope bv_scope.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition PATX : Z := (HeapS.s_finished_atexit SY).
  Definition atx_cells0 (m : mem_1) : Prop :=
    rw_cells segs m PATX [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                         C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0)]
    /\ rw_cells segs m (PATX + 288) [C8 (Z_to_bv 64 0)].
  Definition PATX_CALL : Z := (HeapS.s_call SY).
  Definition PAEF_GUARD : Z := (HeapS.s_oft_exit_guard SY).
  Definition atx_cellsA (m : mem_1) : Prop :=
    rw_cells segs m PATX [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C4 (Z_to_bv 64 0); C4 (Z_to_bv 64 1); C4 (Z_to_bv 64 0);
                         C8 (Z_to_bv 64 (PATX + 24)); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 PATX_CALL)]
    /\ rw_cells segs m (PATX + 288) [C8 (Z_to_bv 64 PAEF_GUARD)].
  Definition PAEF_INCB : Z := (HeapS.s_oft_in_callback SY).
  Definition atx_cellsR (m : mem_1) : Prop := atx_cellsA m /\ rw_cells segs m PAEF_INCB [C1 (Z_to_bv 8 0)].
End B4.
Section B5.
  Local Open Scope bv_scope.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Definition exit_spec_stmt : Prop :=
    forall (stdio_exit_spec : stdio_exit_spec_stmt get_so set_so),
    forall (s : St) (Q : Empty_set -> St -> machine_state -> Prop)
      ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
      (F : bvmap 5 word) fc (m : word -> option byte) (lo : Z) (code t : Z) (td0 td1 td2 td3 guard : word)
      (cdt thr sec : byte) (tm1 : word),
    stk rsegs_1 m lo (bv_unsigned sp) ->
    rw_cells rsegs_1 m RTD [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)] ->
    rw_cells rsegs_1 m (HeapS.s_exit_exit_lock SY) [C4 z64] ->
    rw_cells rsegs_1 m (HeapS.g_stderr SY) [C8 (Z_to_bv 64 (HeapS.s_stderr SY)); C8 (Z_to_bv 64 (HeapS.s___fini SY))] ->
    rw_cells rsegs_1 m (HeapS.s___fini SY) [C8 (Z_to_bv 64 (HeapS.s___do_fini SY))] ->
    rw_cells rsegs_1 m (HeapS.s___do_fini___finalized SY) [C1 (Z_to_bv 8 0)] ->
    rw_cells rsegs_1 m (HeapS.g___cxa_finalize SY) [C8 (Z_to_bv 64 (HeapS.s___cxa_finalize SY)); C8 z64] ->
    rw_cells rsegs_1 m (HeapS.s___dso_handle SY) [C8 (Z_to_bv 64 (HeapS.s___dso_handle SY))] ->
    rw_cells rsegs_1 m (HeapS.s___libc SY) [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    (atx_cells0 m \/ atx_cellsR m) ->
    rw_cells rsegs_1 m (HeapS.s_ofl_lock SY + 8)%Z [C8 z64] -> rw_cells rsegs_1 m (HeapS.s___stdin_used SY) [C8 z64] ->
    rw_cells rsegs_1 m (HeapS.s___stdout_used SY) [C8 (Z_to_bv 64 RSTDOUT)] -> rw_cells rsegs_1 m (HeapS.s___stderr_used SY) [C8 (Z_to_bv 64 RSTDERR)] ->
    stdout_file m (get_so s) -> stderr_file m ->
    rw_cells rsegs_1 m got_ssp [C8 (Z_to_bv 64 ssp_guard)] -> rw_cells rsegs_1 m ssp_guard [C8 guard] ->
    mem_inv rsegs_1 m ->
    tp = Z_to_bv 64 RTP -> a0 = Z_to_bv 64 code ->
    (0 < t < (2^22))%Z -> (lo <= bv_unsigned sp - 176)%Z -> (k5 <= lo)%Z ->
    (bv_unsigned sp < 2^47)%Z ->
    implM rsegs_1 (StdioAnd5More.Driver.exit_model (io_S get_so set_so) code) s Q
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 (HeapS.s_exit SY)) fc None m (seg_rom rsegs_1)).
End B5.
Local Open Scope bv_scope.
Notation rsegs_2 := segs.
Local Open Scope bv_scope.
Notation pentry := (Z_to_bv 64 (Z.of_N ipc)).
Section B6.
  Local Open Scope bv_scope.
  Context {rl : runLaunchT}.
  Variables (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (c : word).
  Notation usp0 := (bv_unsigned sp0).
  Definition pimg : list byte :=
    build_stack_bytes RL_la phdrs pentry sp0 RL_top argv envp RL_execfn uid RL_gid hw draw.
  Definition pcrt_written : list (Z * Z) :=
    [((HeapS.s___do_init___initialized SY), (HeapS.s___do_init___initialized SY + 1)%Z); ((HeapS.s____environ SY), (HeapS.s____environ SY + 8)%Z); ((HeapS.s____environ SY + 8)%Z, (HeapS.s___abort_lock SY - 56)%Z); ((HeapS.s___abort_lock SY - 48)%Z, (HeapS.s___abort_lock SY)); ((HeapS.s___stack_chk_guard SY), (HeapS.s___sysinfo SY)); ((HeapS.s___progname SY), (HeapS.s___malloc_lock SY))]%Z.
  Definition pat_main : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a3 a4 a5 a6 a7 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
                      (t P0 : Z) (pg : word) (m' : word -> option byte),
    ms' = MS (mkR (Z_to_bv 64 (HeapS.s_libc_start_main_stage2 SY + 68)%Z) (Z_to_bv 64 (usp0 + -48)) (Z_to_bv 64
      (HeapS.x_gp SY)) (Z_to_bv 64 (HeapS.s____environ SY + 208)%Z)
                 t0 t1 t2 (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (argc argv))
                 (Z_to_bv 64 (argc argv)) (Z_to_bv 64 (usp0 + 8)) (Z_to_bv 64 (envp_addr sp0 argv)) a3 a4 a5 a6 a7
                 (Z_to_bv 64 (HeapS.s_main SY)) (Z_to_bv 64 (envp_addr sp0 argv)) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             bvmap_empty (Z_to_bv 64 (HeapS.s_main SY)) (Z_to_bv 32 0) None m' (seg_rom rsegs_2)
    /\ mem_inv rsegs_2 m'
    /\ stk rsegs_2 m' (usp0 - k7) (usp0 + -48)
    /\ rw_cells rsegs_2 m' (HeapS.s____environ SY + 8)%Z [C8 (Z_to_bv 64 (HeapS.s____environ SY + 8)%Z); C8 (Z_to_bv 64 (HeapS.s____environ SY + 8)%Z); C8 (Z_to_bv 64 (HeapS.s____environ SY + 8)%Z); C8 z64; C4 (Z_to_bv 64 t)]
    /\ rw_cells rsegs_2 m' (HeapS.s____environ SY + 44)%Z [C4 z64]
    /\ rw_cells rsegs_2 m' (HeapS.s____environ SY + 48)%Z [C4 (Z_to_bv 64 2); CB 76 (repeat (Z_to_bv 8 0) 76); C8 (Z_to_bv 64 (HeapS.s____environ SY + 128)%Z);
                                 CB 24 (repeat (Z_to_bv 8 0) 24); C8 (Z_to_bv 64 (HeapS.s___libc SY + 56)%Z); CB 24 (repeat (Z_to_bv 8 0) 24); C8 c;
                                 C8 (Z_to_bv 64 (HeapS.s____environ SY + 224)%Z); CB 16 (repeat (Z_to_bv 8 0) 16); C8 z64; CB 112 (repeat (Z_to_bv 8 0) 112)]
    /\ rw_cells rsegs_2 m' (HeapS.s___libc SY) [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C1 (Z_to_bv 8 0); C4 z64]
    /\ rw_cells rsegs_2 m' (HeapS.s___libc SY + 8)%Z [C8 (Z_to_bv 64 (auxv_addr sp0 argv envp)); C8 z64; C8 (Z_to_bv 64 224); C8 (Z_to_bv 64 8); C8 z64;
                                 C8 (Z_to_bv 64 4096); CB 48 (repeat (Z_to_bv 8 0) 48)]
    /\ rw_cells rsegs_2 m' (HeapS.s___abort_lock SY - 56)%Z [C8 z64; C8 z64; C8 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 8); C8 z64]
    /\ rw_cells rsegs_2 m' (HeapS.s___sysinfo SY) [C8 z64]
    /\ rw_cells rsegs_2 m' (HeapS.s___progname SY) [C8 pg; C8 (Z_to_bv 64 P0)]
    /\ rw_cells rsegs_2 m' (HeapS.s___hwcap SY) [C8 hw]
    /\ rw_cells rsegs_2 m' (HeapS.s____environ SY) [C8 (Z_to_bv 64 (envp_addr sp0 argv))]
    /\ rw_cells rsegs_2 m' (HeapS.s___stdout_used SY + 8)%Z [C4 (Z_to_bv 64 (2^17))]
    /\ rw_cells rsegs_2 m' (HeapS.s___stack_chk_guard SY) [C8 c]
    /\ rw_cells rsegs_2 m' (HeapS.x_got SY + 8)%Z [C8 z64]
    /\ rw_cells rsegs_2 m' (HeapS.g_main SY) [C8 (Z_to_bv 64 (HeapS.s_main SY)); C8 (Z_to_bv 64 (HeapS.s__init SY)); C8 (Z_to_bv 64 (HeapS.s__fini SY)); C8 z64]
    /\ rw_cells rsegs_2 m' (HeapS.g___cxa_finalize SY) [C8 (Z_to_bv 64 (HeapS.s___cxa_finalize SY)); C8 z64]
    /\ rw_cells rsegs_2 m' (HeapS.x_got SY + 64)%Z [C8 (Z_to_bv 64 (HeapS.s_stderr SY))]
    /\ rw_cells rsegs_2 m' (HeapS.g____environ SY) [C8 (Z_to_bv 64 (HeapS.s____environ SY)); C8 (Z_to_bv 64 (HeapS.s___progname_full SY)); C8 (Z_to_bv 64 (HeapS.s___progname SY))]
    /\ rw_cells rsegs_2 m' (HeapS.x_got SY + 112)%Z [C8 (Z_to_bv 64 (HeapS.s___fini SY)); C8 (Z_to_bv 64 (HeapS.s___init SY))]
    /\ rw_cells rsegs_2 m' (HeapS.g___stack_chk_guard SY) [C8 (Z_to_bv 64 (HeapS.s___stack_chk_guard SY))]
    /\ rw_cells rsegs_2 m' (HeapS.g_stderr SY) [C8 (Z_to_bv 64 (HeapS.s_stderr SY)); C8 (Z_to_bv 64 (HeapS.s___fini SY))]
    /\ rw_cells rsegs_2 m' (HeapS.s___init SY) [C8 (Z_to_bv 64 (HeapS.s___do_init SY))]
    /\ rw_cells rsegs_2 m' (HeapS.s___fini SY) [C8 (Z_to_bv 64 (HeapS.s___do_fini SY))]
    /\ rw_cells rsegs_2 m' (HeapS.s_stderr SY) [C8 (Z_to_bv 64 (HeapS.s_oft_argc SY + 24)%Z)]
    /\ rw_cells rsegs_2 m' (HeapS.s___do_init___initialized SY) [C1 (Z_to_bv 8 1)]
    /\ rw_cells rsegs_2 m' (HeapS.s___do_fini___finalized SY) [C1 (Z_to_bv 8 0)]
    /\ rw_cells rsegs_2 m' (HeapS.s_exit_exit_lock SY) [C4 z64]
    /\ rw_cells rsegs_2 m' (HeapS.s___stdout_used SY) [C8 (Z_to_bv 64 (HeapS.s___stdout_FILE SY))]
    /\ rw_cells rsegs_2 m' (HeapS.s___stderr_used SY) [C8 (Z_to_bv 64 (HeapS.s_oft_argc SY + 24)%Z)]
    /\ rw_cells rsegs_2 m' (HeapS.s___stdin_used SY) [C8 z64]
    /\ rw_cells rsegs_2 m' (HeapS.s_ofl_lock SY + 8)%Z [C8 z64]
    /\ stdout_file m' stdout_init
    /\ stderr_file m'
    /\ bytes_at rsegs_2 m' usp0 pimg
    /\ wr_at rsegs_2 m' usp0 (Z.of_nat (length pimg))
    /\ nth_error (argv_ptrs RL_top argv envp RL_execfn) 0 = Some (Z_to_bv 64 P0)
    /\ (forall a : word, (k2 <= bv_unsigned a < k5)%Z -> outside pcrt_written (bv_unsigned a) -> m' a = None)
    /\ (0 < t < (2^22))%Z.
End B6.
Section B7.
  Local Open Scope bv_scope.
  Definition canary_bytes (cr : word) : list byte := firstn 1 (le8 cr) ++ [Z_to_bv 8 0] ++ skipn 2 (le8 cr).
  Definition canary_of (cr : word) : word := le_bytes_to_word (canary_bytes cr).
End B7.
Section B8.
  Local Open Scope bv_scope.
  Variables (sp0 brk0 mbase : word) (inp : ProcInput) (draw : EntryDraw).
  Notation argv := (in_argv inp).
  Notation envp := (in_envp inp).
  Notation rlr := (run_launch_of inp sp0 mbase draw).
  Notation uid := (in_uid inp).
  Notation hw := (in_hwcap inp).
  Definition pcanary : word := canary_of (Z_to_bv 64 (draw_canary draw)).
  Definition pstartup_spec_stmt : Prop :=
    forall (VSP : valid_sp sp0) (VARGV : valid_argv argv) (VLAUNCH : valid_launch inp) (LOK : entry_launch_ok_va Sv48 (mkEntry sp0 brk0 mbase draw) inp),
    impl rsegs_2 (at_node rsegs_2) (enode NSetTid dec_set_tid)
         (epost (fun _ => @pat_main rlr sp0 argv envp uid hw draw pcanary))
         (init_ms rsegs_2 ipc phdrs sp0 mbase draw inp).
End B8.
Local Open Scope Z_scope.
Notation mem_2 := (word -> option byte).
Section B9.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition rclient_range (LB : list block) (SP : Z) (A n : Z) : Prop :=
    SP <= A
    \/ (k2 <= A /\ A + n <= k5 /\ (A + n <= RLIBC \/ RCTX + 928 <= A) /\ (A + n <= RERRNO \/ RERRNO + 4 <= A)
        /\ (A + n <= RSSP_GUARD \/ RSSP_GUARD + 8 <= A) /\ (A + n <= RGOT_SSP \/ RGOT_SSP + 8 <= A))
    \/ (exists b, In b LB /\ blk_addr b <= A /\ A + n <= blk_addr b + blk_size b).
End B9.
Section B10.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition harness_cells (m : mem_2) : Prop := True.
  (** What a call of the harness keeps: as [rheap_pres], but for its static buffer of 256 * 1024 bytes. *)
  Definition hbuf_addr (a : Z) : Prop := HeapS.h_buf SY <= a < HeapS.h_buf SY + 256 * 1024.
  Definition harness_pres (LB : list block) (SP : Z) (m m' : mem_2) : Prop :=
    forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ hbuf_addr a ->
      m' (wa a) = m (wa a) /\ (wview segs m (wa a) <> None -> wview segs m' (wa a) <> None).
  Definition stderr_file0 (m : mem_2) : Prop :=
    rw_cells segs m RSTDERR (file_cells (Z_to_bv 64 5) 0 0 0 F_STDIO_WRITE RSTDERR_BUF 0 2 (wz 0) 0xffffffff (repeat (Z_to_bv 8 0) 80)).
  Definition PFUZZ_ENTRY : Z := (HeapS.s_LLVMFuzzerTestOneInput SY).
End B10.
Section B11.
  Local Open Scope Z_scope.
  Context {rc : runConstT}.
  Definition fuzz_one_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : PState) (LB : list block) (AB lo : Z) (m : mem_2)
      (r : Z) (s' : PState) : machine_state -> Prop :=
    fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F' : bvmap 5 word) (fc' : bv 32) (m' : mem_2) (errv' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom segs)
      /\ -2^31 <= r < 2^31
      /\ mem_inv segs m' /\ frm0 fc'
      /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (errno_addr tp) [C4 errv']
      /\ rauxv_ok m' AB
      /\ harness_pres LB (bv_unsigned sp) m m'
      /\ RHEAP s' LB m'
      /\ ps_so s' = ps_so s.
  Definition fuzz_one_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem_2)
           (s : PState) (LB : list block) (D : Z) (payload : list Z) (AB lo : Z) (errv : word),
      RHEAP s LB m ->
      bytes_at segs m D (map (Z_to_bv 8) payload) -> Forall (fun c => 0 <= c < 256) payload ->
      rclient_range LB (bv_unsigned sp) D (zlength payload) ->
      D mod 16 = 0 -> 0 < D -> D + zlength payload <= ATOP -> zlength payload < 2^26 ->
      harness_cells m -> stderr_file0 m ->
      rauxv_ok m AB -> bv_unsigned sp <= AB ->
      stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - HARNESS_STACK ->
      rw_cells segs m (errno_addr tp) [C4 errv] ->
      mem_inv segs m -> frm0 fc ->
      tp = wz RATP -> bv_unsigned sp mod 16 = 0 ->
      a0 = wz D -> a1 = wz (zlength payload) ->
      bv_unsigned ra mod 2 = 0 ->
      bv_unsigned sp <= 2^47 ->
      ((zlength payload = 0 /\ D = HeapS.s_target_run_initialized SY + 16)
       \/ exists b, In b LB /\ blk_addr b <= D /\ D + zlength payload <= blk_addr b + blk_size b) ->
      RSimAnd8More.CMonad.implMC segs (CRSimAnd7More.ProgC.fuzz_oneC payload) s
            (fuzz_one_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB AB lo m)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (wz PFUZZ_ENTRY) fc None m (seg_rom segs)).
End B11.
Local Open Scope Z_scope.
Notation mem_3 := (word -> option byte).
Section B12.
  Local Open Scope Z_scope.
  Definition PREAD_STAGE : Z := (HeapS.s_read_stage SY).
End B12.
Section B13.
  Local Open Scope Z_scope.
  Context {rc : runConstT} {rl : runLaunchT}.
  Definition PEXIT : Z := (HeapS.s_exit SY).
  Definition pat_exit (code : Z) (s : PState) (ms : machine_state) : Prop :=
    exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem_3) (lo t : Z) (td0 td1 td2 td3 guard : word)
           (cdt thr sec : byte) (tm1 : word),
      ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (Z_to_bv 64 PEXIT) fc None m (seg_rom segs)
      /\ stk segs m lo (bv_unsigned sp)
      /\ rw_cells segs m (HeapS.s____environ SY + 8)%Z [C8 td0; C8 td1; C8 td2; C8 td3; C4 (Z_to_bv 64 t)]
      /\ rw_cells segs m (HeapS.s_exit_exit_lock SY) [C4 (Z_to_bv 64 0)]
      /\ rw_cells segs m (HeapS.g_stderr SY) [C8 (Z_to_bv 64 (HeapS.s_stderr SY)); C8 (Z_to_bv 64 (HeapS.s___fini SY))]
      /\ rw_cells segs m (HeapS.s___fini SY) [C8 (Z_to_bv 64 (HeapS.s___do_fini SY))]
      /\ rw_cells segs m (HeapS.s___do_fini___finalized SY) [C1 (Z_to_bv 8 0)]
      /\ rw_cells segs m (HeapS.g___cxa_finalize SY) [C8 (Z_to_bv 64 (HeapS.s___cxa_finalize SY)); C8 (Z_to_bv 64 0)]
      /\ rw_cells segs m (HeapS.s___dso_handle SY) [C8 (Z_to_bv 64 (HeapS.s___dso_handle SY))]
      /\ rw_cells segs m (HeapS.s___libc SY) [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
      /\ (atx_cells0 m \/ atx_cellsR m)
      /\ rw_cells segs m (HeapS.s_ofl_lock SY + 8)%Z [C8 (Z_to_bv 64 0)] /\ rw_cells segs m (HeapS.s___stdin_used SY) [C8 (Z_to_bv 64 0)]
      /\ rw_cells segs m (HeapS.s___stdout_used SY) [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells segs m (HeapS.s___stderr_used SY) [C8 (Z_to_bv 64 RSTDERR)]
      /\ stdout_file m (ps_so s) /\ stderr_file m
      /\ rw_cells segs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells segs m ssp_guard [C8 guard]
      /\ mem_inv segs m
      /\ tp = Z_to_bv 64 RTP /\ a0 = Z_to_bv 64 code
      /\ 0 < t < (2^22) /\ lo <= bv_unsigned sp - 176 /\ k5 <= lo
      /\ bv_unsigned sp < 2^47.
  Definition dvalid_sp (sp0 : word) (argv envp : list (list byte)) : Prop :=
    valid_sp sp0 /\ ATOP = bv_unsigned sp0 - 8388608 /\ entry_stack_fits sp0 argv envp
    /\ InitMem.launch_ok RL_la sp0 RL_top argv envp RL_execfn.
  Definition pmain_stmt : Prop :=
    forall (sp0 : word) (argv envp : list (list byte)) (uid hw : word) (draw : EntryDraw) (ms : machine_state),
      dvalid_sp sp0 argv envp -> valid_argv argv -> valid_envp envp -> SECRET = InitMem.draw_secret draw ->
      pat_main sp0 argv envp uid hw draw CAN ms ->
      RSimAnd8More.CMonad.implMC segs
        (CRSimAnd7More.DriverC.main_model Prog.io raw_malloc raw_free PREAD_STAGE Prog.alloc_init
          CRSimAnd7More.ProgC.runC Prog.alloc_count (argv_Z
          argv))
        (ps_init (reservedZ segs) ATOP)
        (fun code s' ms' => pat_exit code s' ms') ms.
  Definition PINIT_FLAG : Z := (HeapS.s_target_run_initialized SY).
  Definition PGOT_FUZZ_INIT : Z := (HeapS.x_got SY + 72)%Z.
  Definition trun_cells0 (m : mem_3) : Prop :=
    rw_cells segs m PINIT_FLAG [C1 (Z_to_bv 8 0); CB 3 (repeat (Z_to_bv 8 0) 3); C1 (Z_to_bv 8 0)]
    /\ rw_cells segs m PGOT_FUZZ_INIT [C8 (wz PFUZZ_INIT)]
    /\ atx_cells0 m.
  Definition PTARGET_RUN_STACK : Z := 80 + HARNESS_STACK.
  Definition pstdout_ivs : list (Z * Z) :=
    [((HeapS.s___stdout_FILE SY), (HeapS.s___stdout_FILE SY) + 232); ((HeapS.s_ofl_lock SY + 32)%Z, (HeapS.s_ofl_lock SY
      + 32)%Z + 1024); (PINIT_FLAG, PINIT_FLAG + 5); (PATX, PATX + 544);
     (HeapS.h_buf SY, HeapS.h_buf SY + 256 * 1024)].
  Definition pdrv_pres (LB : list block) (SP : Z) (m m' : mem_3) : Prop :=
    forall a, 0 <= a < 2^64 -> rclient_addr LB SP a -> ~ rin_ivs pstdout_ivs a ->
      m' (wa a) = m (wa a) /\ (wview segs m (wa a) <> None -> wview segs m' (wa a) <> None).
  Definition ptarget_run_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : PState) (LB : list block) (AB lo : Z) (m : mem_3)
      (r : Z) (s' : PState) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F' fc' m' (errv' : word),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom segs)
      /\ 0 <= r <= 78
      /\ mem_inv segs m' /\ frm0 fc' /\ stk segs m' lo (bv_unsigned sp)
      /\ rw_cells segs m' (errno_addr tp) [C4 errv']
      /\ rauxv_ok m' AB
      /\ pdrv_pres LB (bv_unsigned sp) m m'
      /\ RHEAP s' LB m'
      /\ stdout_file m' (ps_so s')
      /\ atx_cellsR m'.
  Definition PTARGET_RUN : Z := (HeapS.s_target_run SY).
  Definition ptarget_run_stmt : Prop :=
    forall (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem_3)
           (s : PState) (LB : list block) (p : bptr) (A cap L : Z) (content : list Z) (AB lo : Z) (errv : word),
    RHEAP s LB m -> In (p, A, cap) LB ->
    bytes_at segs m A (zbytes content) -> Forall (fun c => 0 <= c < 256) content ->
    zlength content <= cap -> cap <= 2^26 -> 0 <= L -> 6 + L <= zlength content ->
    trun_cells0 m -> stderr_file0 m ->
    rauxv_ok m AB -> bv_unsigned sp <= AB -> AB <= 2^47 ->
    stk segs m lo (bv_unsigned sp) -> ATOP <= lo -> lo <= bv_unsigned sp - PTARGET_RUN_STACK ->
    rw_cells segs m (errno_addr tp) [C4 errv] ->
    mem_inv segs m -> frm0 fc ->
    stdout_file m (ps_so s) ->
    tp = wz RATP -> bv_unsigned sp mod 16 = 0 ->
    a0 = wz (A + 2) -> a1 = wz L -> a2 = wz (A + 6 + L) -> a3 = wz (zlength content - 6 - L) ->
    RSimAnd8More.CMonad.implMC segs (CRSimAnd7More.ProgC.runC (if 0 <? L then znth content 2 else 0) (skipn (Z.to_nat (6
      + L)) content)) s
          (ptarget_run_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 s LB AB lo m)
          (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
              F (wz PTARGET_RUN) fc None m (seg_rom segs)).
End B13.
End Img.
End driver.
