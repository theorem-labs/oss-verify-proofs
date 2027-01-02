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
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/Plain/PlainDriver.v, SHA-256
   ffbdb6a4036af31fbe2690e56499a505426a07cdacc9b0425f3966181e74f66e; asan_agrees_alloc_forced_only/Plain/PlainDriver.v
   for the plain program without the zlib patch: its image, the names and addresses of its functions and data; the
   module RDriver_ctx is gone (unused.tsv); without texts that nothing in this library uses; without the Import of a
   module that nothing uses; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: loads and names of other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/OrigPlain/PlainDriver.v, SHA-256
   04a31f383b33643d441f8187e906581243d3f648727b9673d0bf5c39131e4a0a; with the module paths of this target. *)
(* The text of asan_agrees_alloc_forced_only/Plain/PlainDriver.v
   for the plain program without the zlib patch: that program's image, names and addresses. *)
(* 1 module, named after the file that it was; other files name it PlainDriver.<module>. What it holds:
   - target_run in the plain build: RF_target_run. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool Sorting.Permutation NArith.NArith.
From stdpp Require gmap.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.StackLayout LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Fpu Riscv.Sem Riscv.Instr
  Riscv.Decode Riscv.DecodeC.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Tac
  RegsEquivAnd2More
  MachineStepsAndNumberGoals SysStepAndMonadX ITree Nodes Decode Arr MemAnd3More InitMem RunConst.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  SFW1_lemmasAnd2More Startup_kit SharedWalkLemmas Printf_piecesAnd4More F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain Require PImg
  F_syscallsAndStdioFiles Startup ExitAnd2More RMallocRepAnd2More RF_ntf_EAnd4More Harness_iface RDriver_iface
  RDriver_kitAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain Require RunDraw.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain Require F_memcpy
  F_printf_ifaceAnd5More F_atexit RMallocKit_A3And2More RMallocKit_A2And2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Malloc Require
  Malloc_ifaceAnd2More MallocTree.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim STree
  MallocAnd3More StdioAnd5More Prog ProgramModel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More P12w P12tM.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog Require HeapS memcpy_c atexit_c.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require Rec_OrigPlain.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain Require
  RMalloc_ifaceP_facts.

Module RF_target_run.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool Stdlib.Sorting.Permutation.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image
  MachineStepsAndNumberGoals.ZBridge
  SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP
    SysStepAndMonadX.MonadX.
Import SFW1_lemmasAnd2More.DrvAgree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common.Startup_kit
  SharedWalkLemmas.STRW_tac Printf_piecesAnd4More.Keeps F_fmt_fp_lib Printf_piecesAnd4More.Printf_fmts.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.PImg
  F_syscallsAndStdioFiles.F_syscalls
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.F_memcpy
  F_syscallsAndStdioFiles.StdioFiles
  ExitAnd2More.Exit
  F_printf_ifaceAnd5More.F_printf_iface
  F_printf_ifaceAnd5More.Stdio_iface
  F_printf_ifaceAnd5More.Stdio_kit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.F_atexit.
Import Malloc_ifaceAnd2More.MallocBlocks MallocTree Malloc_ifaceAnd2More.MallocHINV Malloc_ifaceAnd2More.Malloc_iface.
Import RMallocRepAnd2More.RMallocRep
  RMallocRepAnd2More.RMallocTree
  RF_ntf_EAnd4More.RMalloc_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.Harness_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.OrigPlain.RDriver_iface
  RMallocKit_A3And2More.RDriver_facts
  RDriver_kitAnd2More.RDriver_kit.
Import Prelim STree MallocAnd3More.Malloc StdioAnd5More.Monad
  StdioAnd5More.Stdio
  StdioAnd5More.Driver ProgramModel.Adapter Prog.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Plain.RunDraw.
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
Import MemAnd3More.Bytes RunConst.
Import OffsetPairAnd3More.CodeAt.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Prog.HeapS.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(StoreFast.tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(StoreFast.lia3_body).

Module L_target_run.
Lemma code : code_ok psegs (HeapS.s_target_run Rec_OrigPlain.rec)
  (P9CodeAnd13More.P12wCode.target_run_items (HeapS.s_target_run_initialized Rec_OrigPlain.rec) (HeapS.s_malloc
    Rec_OrigPlain.rec)
    (HeapS.s_memcpy Rec_OrigPlain.rec) (HeapS.s_oft_exit_guard Rec_OrigPlain.rec) (HeapS.s_atexit Rec_OrigPlain.rec)
    (HeapS.s_LLVMFuzzerTestOneInput Rec_OrigPlain.rec) (HeapS.s_emit_printf Rec_OrigPlain.rec) (HeapS.s_free
      Rec_OrigPlain.rec)
    (HeapS.x_got Rec_OrigPlain.rec + 72) (HeapS.s_oft_argc Rec_OrigPlain.rec)).
Proof. apply code_okb_sound. vm_compute. reflexivity. Qed.
Lemma ord : ((Symbols.OrigPlain.Seg.rw <=? HeapS.x_got Rec_OrigPlain.rec + 72) &&
  ((HeapS.x_got Rec_OrigPlain.rec + 80 <=? HeapS.g___stack_chk_guard Rec_OrigPlain.rec) &&
  ((HeapS.g___stack_chk_guard Rec_OrigPlain.rec + 8 <=? HeapS.s_oft_argc Rec_OrigPlain.rec + 24) &&
  ((HeapS.s_oft_argc Rec_OrigPlain.rec + 256 <=? HeapS.s___stdout_FILE Rec_OrigPlain.rec) &&
  ((HeapS.s___stdout_FILE Rec_OrigPlain.rec + 232 <=? HeapS.s_target_run_initialized Rec_OrigPlain.rec) &&
  ((HeapS.s_target_run_initialized Rec_OrigPlain.rec + 4 =? HeapS.s_oft_in_callback Rec_OrigPlain.rec) &&
  ((HeapS.s_target_run_initialized Rec_OrigPlain.rec + 16 <=? HeapS.s____environ Rec_OrigPlain.rec + 44) &&
  ((HeapS.s____environ Rec_OrigPlain.rec + 48 <=? HeapS.s_finished_atexit Rec_OrigPlain.rec) &&
  ((HeapS.s_finished_atexit Rec_OrigPlain.rec + 544 <=? HeapS.s___stack_chk_guard Rec_OrigPlain.rec) &&
  ((HeapS.s___stack_chk_guard Rec_OrigPlain.rec + 8 <=? HeapS.s___libc Rec_OrigPlain.rec) &&
  ((HeapS.s___libc Rec_OrigPlain.rec + 16 <=? HeapS.s___malloc_context Rec_OrigPlain.rec) &&
  ((HeapS.s___malloc_context Rec_OrigPlain.rec + 928 <=? HeapS.s_ofl_lock Rec_OrigPlain.rec + 32) &&
  ((HeapS.s_ofl_lock Rec_OrigPlain.rec + 1056 <=? Symbols.OrigPlain.Seg.top) &&
  ((Symbols.OrigPlain.Seg.top <=? 0x7fff7f800000) && (0x10000 <=? Symbols.OrigPlain.Seg.rw)))))))))))))))%Z = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ordh : ((HeapS.s_target_run_initialized Rec_OrigPlain.rec + 16 <=? HeapS.h_buf Rec_OrigPlain.rec) &&
  (HeapS.h_buf Rec_OrigPlain.rec + 0x40000 <=? HeapS.s____environ Rec_OrigPlain.rec + 8))%Z = true.
Proof. vm_compute. reflexivity. Qed.
Lemma aln : Z.eqb (HeapS.s_target_run_initialized Rec_OrigPlain.rec mod 16) 0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma mc : PerFun.Prog.memcpy_c.rmemcpy.rmemcpy_c psegs Rec_OrigPlain.rec.
Proof.
  unfold PerFun.Prog.memcpy_c.rmemcpy.rmemcpy_c. intros until junk. intros SRC LEN DST SEP MI -> -> -> Hn HA HS.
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
Lemma atx : atexit_c.atexit_guard_spec_F_atexit.atexit_guard_spec_F_atexit_c psegs Rec_OrigPlain.rec
  Symbols.OrigPlain.Seg.top.
Proof. exact atexit_guard_spec. Qed.
Lemma kwa : forall LB iv, ATOP <= fst iv -> rclient_write_ok LB iv.
Proof. intros LB iv H. unfold rclient_write_ok. left. exact H. Qed.
Lemma kws : forall LB iv, Symbols.OrigPlain.Seg.rw <= fst iv /\ snd iv <= Symbols.OrigPlain.Seg.top
  /\ (snd iv <= HeapS.s___libc Rec_OrigPlain.rec \/ HeapS.s___malloc_context Rec_OrigPlain.rec + 928 <= fst iv)
  /\ (snd iv <= HeapS.s___stack_chk_guard Rec_OrigPlain.rec \/ HeapS.s___stack_chk_guard Rec_OrigPlain.rec + 8 <= fst
    iv)
  /\ (snd iv <= HeapS.g___stack_chk_guard Rec_OrigPlain.rec \/ HeapS.g___stack_chk_guard Rec_OrigPlain.rec + 8 <= fst
    iv) ->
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
  exact (P12tM.tg_cw psegs Rec_OrigPlain.rec Symbols.OrigPlain.Seg.text Symbols.OrigPlain.Seg.rw
           Symbols.OrigPlain.Seg.data (Symbols.OrigPlain.Seg.top - Symbols.OrigPlain.Seg.data)
           Symbols.OrigPlain.Seg.top MALLOC FREE
           rfree_null_spec FUZZ EMIT FWXO L_target_run.atx L_target_run.mc L_target_run.code L_target_run.ord
           L_target_run.aln rclient_write_ok L_target_run.kwa L_target_run.kws L_target_run.kwb
           RMallocKit_A2And2More.RMalloc_ifaceP.RHEAP_frame_proof
             RMallocKit_A2And2More.RMalloc_ifaceP.RHEAP_block_range_proof
           RMallocKit_A2And2More.RMalloc_ifaceP.RHEAP_blocks_nodup_proof
             RMalloc_ifaceP_facts.RMalloc_ifaceP.RHEAP_blocks_disjoint_proof
             RHEAP_ssp
           RHEAP_libc_head rauxv_ok_frame lb_remove_head L_target_run.ordh).
Qed.
End CANSEC1.
End RF_target_run.
