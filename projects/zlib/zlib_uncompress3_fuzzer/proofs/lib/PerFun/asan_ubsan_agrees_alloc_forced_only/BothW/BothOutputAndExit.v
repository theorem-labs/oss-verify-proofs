(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); Proof using lines that clear unused section variables on 19 section
   lemmas; its Require lines now load Link/W_AsanUbsan_P8.v (module W_AsanUbsan_P8.F_stdout_write) in the place of the
   file that held that text before; addresses that Symbols.AsanUbsan names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: 21 Local redefinitions of tactics from Stdlib's Zify, PreOmega and
   Lia and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and
   LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: the walk of __fwritex for stdout is made once up to the test of the length, and
   the case split on a newline in the data comes just before that test; before, the part up to the test was walked
   twice; 1 comment is new. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 3
   section lemmas; its Require lines now load Link/W_AsanUbsan_P8.v (module W_AsanUbsan_P8.F_stdout_write) in the place
   of the file that held that text before; addresses that Symbols.AsanUbsan names are written as those names. *)
(* Modified by Theorem Labs, 2026-12: 18 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v and LibA/StepF.v, so its
   proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; lia's entry points first run ZArithSel's hypothesis selection
   (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section variables on 6
   section lemmas; addresses that Symbols.v names written as those names. *)
(* Modified by Theorem Labs, 2026-12: its redefinition of BothW.F_module_dtor.hstep made Local; a
   name for the body it gives BothW.F_module_dtor.hstep; 18 Local redefinitions of tactics from
   Stdlib's Zify and from asan_agrees_alloc_forced_only's Lib/Step.v, Lib/ZBridge.v, Lib/ZifyLit.v
   and LibA/StepF.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: its Require lines and full module paths that named this library's files that are
   the ASan library's (asan_agrees_alloc_forced_only) word for word now name the ASan library's file of the same path; a
   Require sentence that named both kinds is split in two; removed the Require of RtCells, which it does not use; lia's
   entry points first run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise;
   Proof using lines that clear unused section variables on 19 section lemmas; the definition AAEF_ARGC removed (no
   text uses it); 3 definitions and lemmas that only the ck/ copies used moved to ck/C8.v. *)
(* Modified by Theorem Labs, 2026-12: 4 Local redefinitions of tactics from Stdlib's Zify and PreOmega and
   from asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: 4 files joined in one, each now a module with its old name; the Require lines,
   which name the merged files now, stand once at the top; the Import lines name the merged file in front of a module
   that is in one; a qualified name of a module of another merged file starts with that file's name; a qualified name
   that could also mean another module has more of its path in front; lines that got too long are broken; 4 comments are
   removed in the modules F_fwritex_stdout (1), F_stdio_exit (1), F_module_dtor (1), ADriver_iface (1); a new comment
   says what the modules hold; the proofs are the sources' own; the sources, in the order of the modules:
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_fwritex_stdout.v,
   sha256 779e1910699c3547c1f33e2b150bc4ae19bdc463480fdfe043a0bdd5887aea07;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_stdio_exit.v,
   sha256 6df44dc26f664e1bc93ecafdf1685c902bfea9d02856da055fbea05f96a19aa4;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_module_dtor.v,
   sha256 83c77b71b3d189e8ec0f3e200a6bbfdacb200514c3ec2fc1c1b533ffd5cf186f;
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADriver_iface.v,
   sha256 8571b2fbe95223dd7ff8ec3fddf58655459b6700cf01cdb11e690b0193c01218. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/BothOutputAndExit.v, SHA-256
   cccf4c4b0f3d5944c32e49e934184ace4d6f8fe805f1519c3644b30a219da58a and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/ADriver_iface.v, SHA-256
   1a1245dce98d865192dcfeb93f4466dcb31791977fdc54f40bf14cf43eb7a1e9 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/F_module_dtor.v, SHA-256
   1cfeab0efa6c5a373af79519c19c265d4f2b12742f2be0e98c78478997c809d2 and
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/AExit.v, SHA-256
   a46356166d78b33faaa27551865f88b6d6447ca6fb4be26a0303022c74776d32; the ranges of the image that the driver keeps: this
   target has three more, from this target's older library; this target's harness writes a static buffer; the proof of
   the module destructor is this target's, for its number of globals; addresses, sizes and names are this target's;
   lemmas name the section variables that they use; names of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date; a tactic called by another name. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/BothW/BothOutputAndExit.v,
   SHA-256 bad3837a41b6ec1c76ce5bfe54e62d0415337ba164206fd39b263784449ba1c6; with the module paths, addresses and sizes
   of this target. *)
(* 4 modules, each named after the file that it was; other files name them BothOutputAndExit.<module>. What they
   hold:
   - musl's stream functions in the ASan+UBSan build: F_fwritex_stdout, F_stdio_exit;
   - the exit path of the ASan+UBSan build: F_module_dtor;
   - statements about functions of the ASan+UBSan build, with the definitions that they use: ADriver_iface. *)
From Stdlib Require ZArith.ZArith Lists.List micromega.Lia Bool.Bool NArith.NArith.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run Riscv.Prelude Riscv.Instr Riscv.Decode Riscv.DecodeC Riscv.Sem Riscv.Fpu
  LinuxProcessSem.StackLayout LinuxProcessSem.Specs.
From stdpp Require gmap.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More
  Prog STree ProgramModel AsanCtrl AsanEmbed AsanProgDepsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw SFModel F_fmt_fp_lib.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require ZArithSel Symbols.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX Tac RegsEquivAnd2More MachineStepsAndNumberGoals Arr MemAnd3More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  F_syscalls
  BothStatementsAndOutput F_stdio_write BothMemoryFunctionsAndOutput StdioFiles Stdio_kitAndRtCells BImg MonadF
  BothExit F_memcpyAndF_memset AProtoAnd2More BothStatementsAndWalkKit.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.Link Require W_AsanUbsan_P8.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require Shadow
  NodesAAndSysStepF ITreeA StepFAndExecF StrwF.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require BothRuntimeState_general2And3More
  C8_Iface_general2And3More AD_main_C_generalAnd6More AsanStatementsAndWalkKit_general BothRuntimeState_general
  C8_2_general3 C8_Iface_general KitCore_general SFModel_generalAndF_memset_general.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW Require
  BothRuntimeState_factsAnd2More.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require AsanCtrl_data.

Module F_fwritex_stdout.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import Prelim StdioAnd5More.Stdio.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= BothRuntimeState_general.ALayout.lia_of_ALayout.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  SysStepAndMonadX.SysStep.
Import SFModel_generalAndF_memset_general.SFModel_general.SFModel SFModel.
Import StdioAnd5More.Monad.
Import F_fmt_fp_lib.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  BothStatementsAndOutput.F_printf_iface
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_stdio_write
  BothMemoryFunctionsAndOutput.F_fwritex_gen.
Import W_AsanUbsan_P8.F_stdout_write.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  Stdio_kitAndRtCells.Stdio_kit.
Import Stdio_kitAndRtCells.Stdio_kit.
Import BImg.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF
  Stdio_kitAndRtCells.RtCells.
Import Shadow NodesAAndSysStepF.SysStepF.
Import ITree.Exc.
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
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Lia.lia ::= lia_tuned.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac acc_hint ::= lazymatch goal with |- acc_in _ (wa ?e, ?n) => change (wa e) with (Z_to_bv 64 e : word); solve_acc1 end.

Section CANSEC2. Context {rc : runConstT}.

Lemma CB_prefix_bytes_at : forall m A n (bb : list byte) (p : list byte),
  rw_cells bsegs m A [CB n bb] -> firstn (length p) bb = p -> bytes_at bsegs m A p.
Proof using . ltac2:(PinC.pin_clear [@m]).
  intros m A n bb p H E.
  pose proof (rw_cells_bytes_at _ _ _ _ H) as B. cbn [cells_bytes cbytes] in B. rewrite app_nil_r in B.
  rewrite <- E. rewrite <- (firstn_skipn (length p) bb) in B.
  exact (proj1 (proj1 (bytes_at_app _ _ _ _ _) B)).
Qed.

End CANSEC2.
End F_fwritex_stdout.

Module F_stdio_exit.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  SysStepAndMonadX.SysStep.
Import SFModel_generalAndF_memset_general.SFModel_general.SFModel SFModel.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio Prog.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  Stdio_kitAndRtCells.Stdio_kit.
Import F_fmt_fp_lib.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_stdio_write.
Import C8_2_general3.F_stdout_write W_AsanUbsan_P8.F_stdout_write.
Import BothOutputAndExit.F_fwritex_stdout.
Import BImg OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF
  BothExit.AExit.
Import ITreeA StepFAndExecF.StepF.
Import STRW_memsetAndRunDraw.RunDraw.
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
Local Ltac zs_idioms ::= zs_idioms_sf.
Local Ltac zs_idioms_in H ::= zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Section CANSEC1. Context {rc : runConstT}.
Lemma bv_eqb_refl : forall {n} (x : bv n), bv_eqb x x = true.
Proof using . ltac2:(PinC.pin_clear []). intros n x. unfold bv_eqb. apply Z.eqb_refl. Qed.

End CANSEC1.
Ltac if_refl :=
  lazymatch goal with
  | |- evtF _ _ _ (MS _ _ (if bv_eqb ?x ?x then _ else _) _ _ _ _) => rewrite (bv_eqb_refl x); cbv iota
  end.

Import AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_stdio_exit.
Ltac hstep := AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_stdio_exit.hstep_with bsegs 0x66f000%Z.

Section CANSEC2. Context {rc : runConstT}.
Section StdioExit.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis set_get : forall s, set_so (get_so s) s = s.

  Theorem stdio_exit_proof : stdio_exit_spec_stmt2 get_so set_so.
  Proof using St get_so set_so get_set set_set set_get. ltac2:(PinC.pin_clear [@St; @get_so; @set_so; @get_set;
    @set_set; @set_get]).
    unfold stdio_exit_spec_stmt2. intros until tm1. intros ST LIBC OFL SIN SINF SOUT SERR SOF SEF GOT GUARD MI -> LO GLO RSTK RIMG RG0 SP47.
    unfold GLOBALS_TOP, got_ssp, ssp_guard, RSTDIN, stdin_cells in *.
    destruct SOF as (flags & mode & tail & bufbytes & FC & FL72 & BUF & BUFP & BUFL & INACT).
    destruct SEF as (eflags & emode & ee & ewend & etail & EFC).
    pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
    remember (get_so s) as so eqn:ESO.
    pose proof (munch_refl [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, 0xd5eb8); (RSTDOUT_BUF, 0x67db88)]%Z m) as MU.
    pose proof (wmono_refl bsegs m) as WM.
    assert (FL64 : Z.land (bv_unsigned flags) 64 = 0).
    { apply Z.bits_inj'. intros i Hi. rewrite Z.land_spec, Z.bits_0.
      destruct (Z.eq_dec i 6) as [->|NE].
      - pose proof (f_equal (fun z => Z.testbit z 6) FL72) as T. cbn beta in T. rewrite Z.land_spec, Z.bits_0 in T.
        change (Z.testbit 64 6) with true in T |- *. change (Z.testbit 72 6) with true in T. exact T.
      - change 64 with (2^6). rewrite Z.pow2_bits_eqb by lia.
        destruct (Z.eqb_spec 6 i); [lia|]. apply Bool.andb_false_r. }
    assert (ESP : bv_unsigned (Z_to_bv 64 (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; clear - RSP LO GLO; lia).
    assert (LTB : length (to_bytes (so_buf so)) = length (so_buf so)) by (unfold to_bytes; apply length_map).
    unfold file_cells in FC, EFC.
    unfold stdout_exit_flush. apply (implAM_rdso get_so). rewrite <- ESO.
    eapply implAM_evt. 2:{ intros ms' H; exact H. } cbv beta.
    carve_frame 16%nat ST.
    do 4 hstep.
    carve_frame 16%nat ST.
    hstep. hstep. fix_lit_store. do 5 hstep.
    do 3 hstep. change (sxb (Z_to_bv 8 0)) with (Z_to_bv 64 0 : word). if_true.
    hstep.
    do 5 hstep.
    release_frame FR0 ST (bv_unsigned sp + -16).
    hstep. hstep. if_false.
    hstep. hstep. hstep. if_false.
    hstep. hstep. if_lit.
    hstep. hstep. hstep. if_lit.
    hstep. hstep. hstep. if_lit.
    hstep. hstep. hstep. if_false.
    hstep. hstep. if_lit.
    hstep. hstep.
    destruct (0 <? zlength (so_buf so)) eqn:CF.
    -
      pose proof (proj1 (Z.ltb_lt _ _) CF) as CF'.
      assert (ACT : so_active so = true).
      { destruct (so_active so) eqn:E; [reflexivity|]. exfalso. rewrite (INACT eq_refl) in CF'. unfold zlength in CF'. cbn in CF'. clear - CF'. lia. }
      rewrite ACT in FC |- *.
      hstep. if_cases Hq; zify_cond Hq. 1:{ exfalso. unfold zlength in *. clear - Hq CF'. lia. }
      do 4 hstep. hstep.
      rewrite (ret_pc_even _) by (destruct (so_first so); cbn; lia).
      replace (Z_to_bv 64 (if so_first so then Symbols.AsanUbsan.s___stdout_write
        else Symbols.AsanUbsan.s___stdio_write) : word) with (Z_to_bv 64 (wfn_of (get_so s)) : word)
        by (rewrite <- ESO; reflexivity).
      apply evtF_done.
      eapply implAM_post_evt'.
      { eapply (stdout_writefn_spec get_so set_so get_set set_set) with (lo := lo) (S := 0) (s := []) (flags := flags) (mode := mode) (tail := tail) (canary := guard);
          [ rewrite <- ESO; exact ACT
          | unfold stdout_cells, wfn_of, lbf_of, file_cells; rewrite <- ESO; exact FC
          | exact FL64
          | rewrite <- ESO; eapply CB_prefix_bytes_at; [exact BUF| rewrite LTB; exact BUFP]
          | rewrite <- ESO; exact BUFL
          | apply bytes_at_nil; clear; lia
          | reflexivity | reflexivity | reflexivity
          | rewrite ESP; exact ST | rewrite ESP; unfold STDOUT_WRITE_DEPTH; clear - LO; lia | exact GLO
          | split; [exact GOT | exact GUARD] | exact MI
          | clear; lia | unfold zlength; cbn; clear; lia
          | left; reflexivity
          | rewrite ESP; eapply rng_sub'; [exact RSTK | clear - LO RSP; lia] | apply (rng0_use _ _ RG0); clear; lia | exact RIMG
          | rewrite ESP; clear - SP47; lia | unfold zlength; cbn; clear; lia ]. }
      cbv beta. intros [] st2 ms2 PO2.
      destruct PO2 as (t0' & t1' & t2' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m2 & -> & MU2 & WM2 & MI2 & ST2 & FC2 & SSP2 & ->).
      rewrite ESP in MU2, ST2. unfold STDOUT_WRITE_DEPTH in MU2. rewrite <- ESO in FC2 |- *.
      rewrite (ret_pc_even 801628) by (cbn; lia).
      transport_after_call bsegs m1 m2 MU2 WM2.
      unfold stdout_cells, file_cells in FC2.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. if_lit.
      hstep. hstep. hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. hstep.
      release_frame FR ST2 (bv_unsigned sp).
      apply evtF_done. unfold stdio_exit_post.
      do 15 eexists. exists (so_after so). eexists.
      split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI2|]. split; [exact ST2|].
      split; [reflexivity|].
      split.
      { unfold stdout_file. exists flags, mode, tail, bufbytes.
        unfold stdout_cells, wfn_of, lbf_of in FC2 |- *. cbn [so_active so_buf so_first so_lbf_nl so_after] in FC2 |- *.
        split; [exact FC2|]. split; [exact FL72|]. split; [exact BUF|]. split; [reflexivity|].
        split; [unfold zlength; cbn; clear; lia|]. intros X; discriminate X. }
      split; [reflexivity|].
      split; [exists eflags, emode, ee, ewend, etail; exact EFC|].
      destruct SSP2 as [GOT2 GUARD2]. split; [exact GOT2 | exact GUARD2].
    -
      pose proof (proj1 (Z.ltb_ge _ _) CF) as CF'.
      assert (E0 : so_buf so = []).
      { destruct (so_buf so); [reflexivity|]. exfalso. unfold zlength in CF'. cbn [length] in CF'. clear - CF'. lia. }
      rewrite E0 in *. unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r.
      unfold zlength in FC. cbn [length Z.of_nat] in FC. rewrite Z.add_0_r in FC.
      hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. if_lit.
      hstep. hstep. hstep. if_refl.
      hstep. hstep. hstep. if_lit.
      hstep. hstep. hstep. hstep.
      release_frame FR ST (bv_unsigned sp).
      apply evtF_done. apply implAM_ret. apply evtF_done. unfold stdio_exit_post.
      do 15 eexists. exists so. eexists.
      split; [reflexivity|].
      split; [exact MU|]. split; [exact WM|]. split; [exact MI|]. split; [exact ST|].
      split; [rewrite ESO, set_get; reflexivity|].
      split.
      { unfold stdout_file. exists flags, mode, tail, bufbytes. rewrite E0. unfold zlength. cbn [length Z.of_nat]. rewrite Z.add_0_r.
        split; [exact FC|]. split; [exact FL72|]. split; [exact BUF|]. split; [reflexivity|].
        split; [clear; lia|]. intros _; reflexivity. }
      split; [exact E0|].
      split; [exists eflags, emode, ee, ewend, etail; exact EFC|].
      split; [exact GOT | exact GUARD].
  Qed.
End StdioExit.

End CANSEC2.
End F_stdio_exit.

Module F_module_dtor.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
  SysStepAndMonadX.SysStep.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio StdioAnd5More.Driver.
Import Shadow ITreeA.
Import F_fmt_fp_lib.
Import BImg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  Stdio_kitAndRtCells.Stdio_kit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF
  F_memcpyAndF_memset.F_memset
    C8_Iface_general2And3More.AExit_general.AExit
  BothExit.AExit
  BothOutputAndExit.F_stdio_exit BothExit.AF_atexit.
Import StrwF NodesAAndSysStepF.SysStepF.
Import STRW_memsetAndRunDraw.RunDraw.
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
Local Ltac zs_idioms ::= SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf.
Local Ltac zs_idioms_in H ::= SFModel_generalAndF_memset_general.SFModel_general.SFModel.zs_idioms_sf_in H.
Local Ltac zs_wrap e ::= zs_wrap_land e.
Local Ltac zs_wrap_in e H ::= zs_wrap_land_in e H.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac StepFAndExecF.StepF.step_core segs RNG R F pc fc rv m ro ::= step_core_of_stepf segs RNG R F pc fc rv m ro.
Local Ltac StepFAndExecF.StepF.zstep ::= zstep_of_stepf.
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
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Notation mem := (word -> option byte).

Import AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_module_dtor.
Ltac sort_lits := AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_module_dtor.sort_lits_with bsegs.
Ltac hstep := AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_module_dtor.hstep_with bsegs.
Ltac hstep_of_f_module_dtor_2 := zstep; fix_lit_store.
Ltac astep := AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_module_dtor.astep_with bsegs.
Ltac steps_to := AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_module_dtor.steps_to_with bsegs.

Section CANSEC2. Context {rc : runConstT}.

Definition mdtor_rt (m : mem) : Prop :=
     rw_cells bsegs m 0xd1698 [C8 (Z_to_bv 64 0x169960)]
  /\ rw_cells bsegs m 0xd16a8 [C8 (Z_to_bv 64 0x16b9e8); C8 (Z_to_bv 64 0xd76b8); C8 (Z_to_bv 64 0xd9eb8);
                                C8 (Z_to_bv 64 0xdaba8); C8 (Z_to_bv 64 0xdabb0); C8 (Z_to_bv 64 0xdaba0)]
  /\ rw_cells bsegs m 0xd16d8 [C8 (Z_to_bv 64 0xd3570)]
  /\ rw_cells bsegs m 0xd3568 [C8 (Z_to_bv 64 0xc79f4); C8 (Z_to_bv 64 0xc7df8)]
  /\ rw_cells bsegs m 0xd9eb8 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells bsegs m 0xdab98 [C1 (Z_to_bv 8 1); C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0xd971c [C1 (Z_to_bv 8 1)]
  /\ rw_cells bsegs m 0x16ba60 [C8 (Z_to_bv 64 18446744073709551615)]
  /\ rw_cells bsegs m 0xd76d0 [C4 (Z_to_bv 64 1)].

Definition rt_clear (iv : Z * Z) : Prop :=
  let (lo, hi) := iv in
  lo <= hi /\
  (hi <= 0xd1698 \/ (0xd16e0 <= lo /\ hi <= 0xd3568) \/ (0xd3578 <= lo /\ hi <= 0xd76d0) \/ (0xd76d4 <= lo /\ hi <=
    0xd971c)
   \/ (0xd971d <= lo /\ hi <= 0xd9eb8) \/ (0xd9ec0 <= lo /\ hi <= 0xdab98) \/ (0xdab9a <= lo /\ hi <= 0x16ba60) \/
     0x16ba68 <= lo).

Lemma mdtor_rt_frame : forall m m' W,
  mdtor_rt m -> munch W m m' -> wmono bsegs m m' ->
  Forall rt_clear W -> mdtor_rt m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros m m' W PC MU WM HW.
  assert (D : forall A n, 0 <= n ->
             ((0xd1698 <= A /\ A + n <= 0xd16e0) \/ (0xd3568 <= A /\ A + n <= 0xd3578) \/ (0xd76d0 <= A /\ A + n <=
               0xd76d4)
              \/ (0xd971c <= A /\ A + n <= 0xd971d) \/ (0xd9eb8 <= A /\ A + n <= 0xd9ec0) \/ (0xdab98 <= A /\ A + n <=
                0xdab9a)
              \/ (0x16ba60 <= A /\ A + n <= 0x16ba68)) -> disjoint_from W A n).
  { intros A n Hn HA. clear MU. induction HW as [|[lo hi] W H1 H2 IH]; cbn in *; [exact I|]. split; [lia| exact IH]. }
  unfold mdtor_rt in *.
  destruct PC as (P1 & P2 & P3 & P4 & P5 & P6 & P7 & P8 & P9).
  repeat match goal with |- _ /\ _ => split end; (eapply rw_cells_transport; [eassumption | exact MU | exact WM | apply D; cbn; lia]).
Qed.

Definition poison_low_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (sb sl lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 64, bv_unsigned sp); (sb, sb + sl)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ stk bsegs m' lo (bv_unsigned sp)
    /\ rw_cells bsegs m' sb [CB (Z.to_nat sl) (repeat (Z_to_bv 8 0) (Z.to_nat sl))].

Lemma poison_low_spec : forall RNG (sb sl : Z) ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6
    (F : bvmap 5 word) fc (m : mem) (addr size lo : Z) (junk : list byte),
  stk bsegs m lo (bv_unsigned sp) -> KHIGH <= lo -> lo <= bv_unsigned sp - 64 ->
  mem_inv bsegs m ->
  mdtor_rt m ->
  a0 = Z_to_bv 64 addr -> a1 = Z_to_bv 64 size -> a2 = Z_to_bv 64 0 ->
  addr mod 8 = 0 -> size mod 8 = 0 -> 0 < size -> 0x10000 <= addr -> addr + size <= 0x67f000 -> shn size < 0x10000 ->
  sb = shd addr -> sl = shn size ->
  rw_cells bsegs m sb [CB (Z.to_nat sl) junk] ->
  rng_aimg RNG -> rng RNG lo (bv_unsigned sp - lo) -> rng RNG sb sl ->
  evtF bsegs RNG (poison_low_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc sb sl lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x5fc2c) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until junk. intros ST KH LO MI RT -> -> -> AL SL SZ LOW HIE SMALL -> -> DST RIMG RSTK RSH.
  unfold KHIGH in KH. pose proof RT as RT'. destruct RT' as (PGC & GOT & GOT80 & REAL & SHB & INI & CANP & THR & RGL).
  pose proof (munch_refl [(bv_unsigned sp - 64, bv_unsigned sp); (shd addr, shd addr + shn size)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (SHR : 0x7fffa000 <= shd addr /\ shd addr + shn size <= 0x800cd000 /\ 0 < shn size).
  { unfold shd, shn, SHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  carve_frame 64%nat ST.
  do 8 hstep.
  hstep. if_true.
  zstep. hstep. if_cases K1; zify_cond K1.
  { exfalso. apply K1. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact AL. }
  do 3 hstep.
  do 4 zstep.
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  hstep. if_cases K2; zify_cond K2. 2:{ exfalso. lia. }
  zstep. hstep. if_cases K8; zify_cond K8.
  { exfalso. apply K8. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact SL. }
  do 2 zstep.
  hstep. if_cases K9; zify_cond K9. 2:{ exfalso. lia. }
  do 3 hstep.
  hstep. if_cases K10; zify_cond K10; [exfalso; lia|].
  do 5 zstep.
  assert (E1 : Z.land (Z.shiftr (addr + size + -8) 3 + 1) 18446744073709551615 - Z.shiftr addr 3 = shn size).
  { unfold shn. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. change 18446744073709551615 with (Z.ones 64).
    rewrite Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite E1. clear E1. change (2147450880 + Z.shiftr addr 3) with (shd addr).
  hstep. if_false.
  do 3 hstep.
  hstep. if_cases KT; zify_cond KT.
  2:{ exfalso. lia. }
  do 3 hstep. do 8 hstep.
  hstep.
  eapply evtF_mono.
  { eapply memset_spec; [ rewrite !unsigned_lit by lia; exact DST | exact MI | rewrite !unsigned_lit by lia; exact RSH ]. }
  intros ms' PO. unfold memset_post in PO. unfold poison_low_post. destruct_exs PO.
  destruct PO as (-> & MU2 & WM2 & MI2 & DST2).
  rewrite !unsigned_lit in MU2, DST2 by lia. change (0 mod 256) with 0 in DST2.
  do 16 eexists. split; [reflexivity|].
  split. { eapply munch_trans; [exact MU|]. eapply munch_weaken; [| exact MU2]. intros xq Hxq. cbn in Hxq |- *. tauto. }
  split. { eapply wmono_trans; [exact WM| exact WM2]. }
  split. { exact MI2. }
  split. 2: exact DST2.
  pose proof (rw_cells_transport bsegs _ _ _ _ _ FR MU2 WM2 ltac:(cbn [disjoint_from cells_size csize]; lia)) as FR'.
  pose proof (stk_transport_disjoint bsegs _ _ _ _ _ ST MU2 WM2 ltac:(cbn [disjoint_from]; lia)) as ST'.
  eapply stk_release in FR'; [| exact ST' | lia]. cbn [cells_size csize Nat.add] in FR'.
  match type of FR' with stk _ _ _ ?hi => replace hi with (bv_unsigned sp) in FR' by lia end. exact FR'.
Qed.

Definition unreg_one_post (spv d sb sl se : Z) (gp tp s5 s6 s8 s11 : word) (F : bvmap 5 word) (fc : bv 32) (m : mem)
    : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR (Z_to_bv 64 0x4b4d8) (Z_to_bv 64 spv) gp tp t0 t1 t2 s0 (Z_to_bv 64 0x16b9e8) a0 a1 a2 a3 a4 a5 a6 a7
                  (Z_to_bv 64 2) (Z_to_bv 64 0x1c299) (Z_to_bv 64 d) s5 s6 (Z_to_bv 64 0xd3570) s8 (Z_to_bv 64 0xd76b8)
                  (Z_to_bv 64 0xd9eb8) s11 t3 t4 t5 t6)
             F (Z_to_bv 64 0x4b4d8) fc None m' (seg_rom bsegs)
    /\ munch [(sb, se)]%Z m m' /\ wmono bsegs m m' /\ mem_inv bsegs m'
    /\ rw_cells bsegs m' sb [CB (Z.to_nat sl) (repeat (Z_to_bv 8 0) (Z.to_nat sl))].

Lemma unreg_one_spec : forall RNG (sb sl se : Z) (ra gp tp t0 t1 t2 s0 a0 a1 a2 a3 a4 a5 a6 a7 s5 s6 s8 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) fc (m : mem) (spv d beg swr : Z) (gsz gnm gmd gdy glc godr : word) (junk : list byte),
  mem_inv bsegs m -> mdtor_rt m ->
  rw_cells bsegs m d [C8 (Z_to_bv 64 beg); C8 gsz; C8 (Z_to_bv 64 swr); C8 gnm; C8 gmd; C8 gdy; C8 glc; C8 godr] ->
  rw_cells bsegs m (d + 16) [C1 (Z_to_bv 8 (swr mod 256))] ->
  beg mod 8 = 0 -> swr mod 8 = 0 -> 0 < swr < 524288 -> 0x10000 <= beg -> beg + swr <= 0x67f000 ->
  0x10000 <= d -> d + 64 <= 0x67f000 -> 0 <= spv < 2^64 ->
  sb = shd beg -> sl = shn swr -> se = sb + sl ->
  rw_cells bsegs m sb [CB (Z.to_nat sl) junk] ->
  rng_aimg RNG -> rng RNG sb sl ->
  evtF bsegs RNG (unreg_one_post spv d sb sl se gp tp s5 s6 s8 s11 F fc m)
    (MS (mkR ra (Z_to_bv 64 spv) gp tp t0 t1 t2 s0 (Z_to_bv 64 0x16b9e8) a0 a1 a2 a3 a4 a5 a6 a7
             (Z_to_bv 64 2) (Z_to_bv 64 0x1c299) (Z_to_bv 64 d) s5 s6 (Z_to_bv 64 0xd3570) s8 (Z_to_bv 64 0xd76b8)
             (Z_to_bv 64 0xd9eb8) s11 t3 t4 t5 t6)
        F (Z_to_bv 64 0x4b4f0) fc None m (seg_rom bsegs)).
Proof using . ltac2:(PinC.pin_clear []).
  intros until junk. intros MI RT D DB AL SL SWR LOW HIE DLO DHI SPV -> -> -> DST RIMG RSH.
  pose proof RT as RT'. destruct RT' as (PGC & GOT & GOT80 & REAL & SHB & INI & CANP & THR & RGL).
  pose proof (munch_refl [(shd beg, shd beg + shn swr)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (SHR : 0x7fffa000 <= shd beg /\ shd beg + shn swr <= 0x800cd000 /\ 0 < shn swr < 65536).
  { unfold shd, shn, SHOFF. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. Z.div_mod_to_equations. lia. }
  do 7 hstep.
  hstep. if_false.
  hstep.
  replace (sx32 (Z_to_bv 64 1)) with (Z_to_bv 64 1 : word) by (vm_compute; reflexivity).
  hstep. if_true.
  hstep. if_false.
  do 2 hstep. do 4 zstep.
  match goal with |- context [Z.land ?x 2147450879] => let v := eval vm_compute in (Z.land x 2147450879) in change (Z.land x 2147450879) with v end.
  hstep. if_cases K2; zify_cond K2. 2:{ exfalso. lia. }
  zstep. hstep. if_cases K3; zify_cond K3.
  { exfalso. apply K3. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. exact AL. }
  hstep. zstep. rewrite (unsigned_lit8 (swr mod 256)) by (apply Z.mod_pos_bound; lia). hstep. if_cases K4; zify_cond K4.
  { exfalso. apply K4. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2^3) with 8. clear -SL. Z.div_mod_to_equations. lia. }
  do 6 hstep. hstep. if_false.
  do 3 hstep. do 5 zstep. hstep. do 3 zstep.
  assert (E1 : Z.land (2147450880 + Z.shiftr (beg + swr + -8) 3 + 1) 18446744073709551615 - Z.land (2147450880 + Z.shiftr beg 3) 18446744073709551615
               = shn swr).
  { unfold shn. rewrite !Z.shiftr_div_pow2 by lia. change (2^3) with 8. change 18446744073709551615 with (Z.ones 64).
    rewrite !Z.land_ones by lia. change (2 ^ 64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite E1. clear E1. change (2147450880 + Z.shiftr beg 3) with (shd beg).
  hstep. if_cases KT; zify_cond KT. 2:{ exfalso. lia. }
  do 3 hstep.
  eapply evtF_mono.
  { eapply memset_spec; [ rewrite !unsigned_lit by lia; exact DST | exact MI | rewrite !unsigned_lit by lia; exact RSH ]. }
  intros ms' PO. unfold memset_post in PO. unfold unreg_one_post. destruct_exs PO.
  destruct PO as (-> & MU2 & WM2 & MI2 & DST2).
  rewrite !unsigned_lit in MU2, DST2 by lia. change (0 mod 256) with 0 in DST2.
  cbn [ret_pc reg_get].
  replace (ret_pc (Z_to_bv 64 0x4b4d8)) with (Z_to_bv 64 0x4b4d8 : word) by (symmetry; apply ret_pc_even; [lia|reflexivity]).
  do 17 eexists. split; [reflexivity|].
  split. { eapply munch_trans; [exact MU|]. exact MU2. }
  split. { eapply wmono_trans; [exact WM| exact WM2]. }
  split. { exact MI2. }
  exact DST2.
Qed.

Definition gdesc (m : mem) (d beg sz swr nm md odr : Z) : Prop :=
     rw_cells bsegs m d [C8 (Z_to_bv 64 beg); C8 (Z_to_bv 64 sz); C8 (Z_to_bv 64 swr); C8 (Z_to_bv 64 nm); C8 (Z_to_bv 64 md);
                         C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 odr)]
  /\ rw_cells bsegs m (d + 16) [C1 (Z_to_bv 8 (swr mod 256))].

Definition mdtor_pre (m : mem) : Prop :=
     mdtor_rt m
  /\ rw_cells bsegs m 0xd2330 [C8 (Z_to_bv 64 0xd5fe0); C8 (Z_to_bv 64 0xd67e0)]
  /\ rw_cells bsegs m 0xd6800 [C8 (Z_to_bv 64 1)]
  /\ rw_cells bsegs m 0xd7770 [C8 (Z_to_bv 64 0)]
  /\ gdesc m 0xd5fe0 0x22760 0x4 0x20 0x1d1e7 0x22780 (2^64 - 1)
  /\ gdesc m 0xd6020 0x22840 0x26 0x60 0x19a8f 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6060 0x228a0 0x17 0x40 0x1fce7 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd60a0 0x228e0 0x1b 0x40 0x21dea 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd60e0 0x22920 0x14 0x40 0x14bfa 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6120 0x22960 0x19 0x40 0x13a96 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6160 0x229a0 0x14 0x40 0x1e2fc 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd61a0 0x229e0 0x13 0x40 0x19364 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd61e0 0x22a20 0x1d 0x40 0x1b40b 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6220 0x22a60 0x24 0x60 0x114ed 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6260 0x22ac0 0x19 0x40 0x16dde 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd62a0 0x22b00 0x1a 0x40 0x20fec 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd62e0 0x22b40 0x25 0x60 0x114f4 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6320 0x22ba0 0x1c 0x40 0x1ad1b 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6360 0x22be0 0x16 0x40 0x20ff4 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd63a0 0x22c20 0x1c 0x40 0x1f20c 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd63e0 0x22c60 0x16 0x40 0x1d1ec 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6420 0x22ca0 0x1e 0x40 0x1a517 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd6460 0x22ce0 0x15 0x40 0x1c92b 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd64a0 0x22d20 0x17 0x40 0x11d18 0x22d60 (2^64 - 1)
  /\ gdesc m 0xd64e0 0x22da0 0x400 0x500 0x15ef5 0x246a0 (2^64 - 1)
  /\ gdesc m 0xd6520 0x232a0 0x1000 0x1400 0x1936b 0x246a0 (2^64 - 1)
  /\ gdesc m 0xd6560 0x246e0 0x3e 0x60 0x11d20 0x25300 (2^64 - 1)
  /\ gdesc m 0xd65a0 0x24740 0x3e 0x60 0x1dbfb 0x25300 (2^64 - 1)
  /\ gdesc m 0xd65e0 0x247a0 0x40 0x60 0x176a8 0x25300 (2^64 - 1)
  /\ gdesc m 0xd6620 0x24800 0x40 0x60 0x15eff 0x25300 (2^64 - 1)
  /\ gdesc m 0xd6660 0x24860 0x800 0xa00 0x15482 0x25300 (2^64 - 1)
  /\ gdesc m 0xd66a0 0x25260 0x80 0xa0 0x11d34 0x25300 (2^64 - 1)
  /\ gdesc m 0xd66e0 0x25340 0x1e 0x40 0x1d1e7 0x25400 (2^64 - 1)
  /\ gdesc m 0xd6720 0x25380 0x16 0x40 0x1fce7 0x25400 (2^64 - 1)
  /\ gdesc m 0xd6760 0x253c0 0x1c 0x40 0x21dea 0x25400 (2^64 - 1)
  /\ gdesc m 0xd67a0 0x60c540 0x40000 0x50000 0x1c924 0x22713 (2^64 - 1)
  /\ (exists j, rw_cells bsegs m 0x7fffc4ec [CB 4 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc508 [CB 12 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc514 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc51c [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc524 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc52c [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc534 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc53c [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc544 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc54c [CB 12 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc558 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc560 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc568 [CB 12 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc574 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc57c [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc584 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc58c [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc594 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc59c [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc5a4 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc5b4 [CB 160 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc654 [CB 640 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc8dc [CB 12 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc8e8 [CB 12 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc8f4 [CB 12 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc900 [CB 12 j])
  /\ (exists j, rw_cells bsegs m 0x7fffc90c [CB 320 j])
  /\ (exists j, rw_cells bsegs m 0x7fffca4c [CB 20 j])
  /\ (exists j, rw_cells bsegs m 0x7fffca68 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffca70 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x7fffca78 [CB 8 j])
  /\ (exists j, rw_cells bsegs m 0x800b98a8 [CB (Z.to_nat 40960) j])
  /\ (exists j, rw_cells bsegs m 0x80012bfc [CB 256 j]).

Local Ltac tr_one MU WM D H :=
  lazymatch type of H with
  | _ /\ _ => let Ha := fresh "Ha" in let Hb := fresh "Hb" in destruct H as [Ha Hb]; split; [tr_one MU WM D Ha | tr_one MU WM D Hb]
  | exists _, _ => let j := fresh "j" in let Hj := fresh "Hj" in destruct H as [j Hj]; exists j; tr_one MU WM D Hj
  | _ => eapply rw_cells_transport; [exact H | exact MU | exact WM | apply D; cbn; lia]
  end.

Lemma mdtor_pre_frame : forall sp m m',
  mdtor_pre m -> KHIGH <= sp - 48 - MDTOR_DEPTH -> munch (AEXIT_W1 sp) m m' -> wmono bsegs m m' -> mdtor_pre m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros sp m m' P KH MU WM. unfold KHIGH, MDTOR_DEPTH in KH.
  assert (D : forall A n, 0 <= n -> A + n <= 0x800c7e00 -> 0x67d2ec <= A \/ (0xd6851 <= A /\ A + n <= 0x67d0c8) \/ A + n
    <= 0xd6850 ->
              disjoint_from (AEXIT_W1 sp) A n).
  { intros A n Hn HA HO. unfold AEXIT_W1, MDTOR_DEPTH. cbn. lia. }
  unfold mdtor_pre, gdesc in *.
  destruct P as (RT & P).
  assert (RT' : mdtor_rt m').
  { eapply mdtor_rt_frame; [exact RT | exact MU | exact WM | ]. unfold AEXIT_W1, MDTOR_DEPTH.
    repeat (apply Forall_cons; [cbn; lia|]). apply Forall_nil. }
  refine (conj RT' _). clear RT RT'.
  tr_one MU WM D P.
Qed.

End CANSEC2.
Local Ltac transport_chunks segs m a bs ::= transport_chunks_fast segs m a bs.
Local Ltac footprint_after_store segs m a bs ::= footprint_after_store_fast segs m a bs.
Local Ltac mem_after_store ::= mem_after_store_fast.
Local Ltac transport_after_call segs m m' MU WM ::= transport_after_call_fast segs m m' MU WM.

Local Ltac hstep ::= AD_main_C_generalAnd6More.AsanOutputAndExit_general.F_module_dtor.hstep_of_F_module_dtor bsegs.
Local Ltac astep ::= hstep; try (first [if_true | if_false]).
Local Ltac steps_to p ::= repeat (tryif at_pc p then fail else astep).
Ltac rt_split := unfold mdtor_rt; repeat match goal with |- _ /\ _ => split end; hyp_by_addr.
Ltac side RIMG RSTK KH :=
  lazymatch goal with
  | |- evtF _ _ _ _ => idtac
  | |- rng _ _ _ => first [ assumption | eapply rng_sub'; [exact RSTK | lia] ]
  | |- rng_aimg _ => exact RIMG
  | |- rw_cells _ _ (?a + ?b) _ => let v := eval vm_compute in (a + b) in change (a + b) with v; hyp_by_addr
  | |- rw_cells _ _ _ _ => hyp_by_addr
  | |- mdtor_rt _ => rt_split
  | |- mem_inv _ _ => hyp_by_addr
  | |- stk _ _ _ _ => hyp_by_addr
  | |- @eq _ _ _ => reflexivity
  | |- Z.lt (shn _) _ => vm_compute; reflexivity
  | |- _ => first [exact KH | lia]
  end.

Local Ltac clear_at a := try (match goal with H : rw_cells _ _ a _ |- _ => clear H end).
Local Ltac unpark H MU WM DISJ :=
  unfold parked in H;
  lazymatch type of H with
  | rw_cells ?segs ?m0 ?a ?cs =>
      lazymatch type of MU with
      | munch ?W m0 ?m1 => apply (rw_cells_transport segs W m0 m1 a cs) in H; [ | exact MU | exact WM | apply DISJ; cbn; lia ]
      end
  end.
Module W9.
Section W9.
Context {rc : runConstT}.
Definition MDTOR_W : list (Z * Z) :=
  [(0xd6800, 0xd6808); (0xd7770, 0xd7778); (0x7fffc4ec, 0x7fffc4f0); (0x7fffc508, 0x7fffca60); (0x7fffc5b4, 0x7fffc8d4);
    (0x7fffc8dc, 0x7fffc90c); (0x7fffca68, 0x7fffca80); (0x800b98a8, 0x800c38a8); (0x80012bfc, 0x80012cfc)]%Z.

Definition module_dtor_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : mem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom bsegs)
    /\ munch [(bv_unsigned sp - 1024, bv_unsigned sp); (0xd6800, 0xd6808); (0xd7770, 0xd7778); (0x7fffc4ec, 0x7fffc4f0);
      (0x7fffc508, 0x7fffca60); (0x7fffc5b4, 0x7fffc8d4); (0x7fffc8dc, 0x7fffc90c); (0x7fffca68, 0x7fffca80);
      (0x800b98a8, 0x800c38a8); (0x80012bfc, 0x80012cfc)]%Z m m'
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
             F (Z_to_bv 64 0x8ce58) fc None m (seg_rom bsegs)).

End W9.
End W9.
Module P9.
Import W9.
Section CANSEC3. Context {rc : runConstT}.
Theorem module_dtor_proof : module_dtor_stmt mdtor_pre.
Proof using . ltac2:(PinC.pin_clear []).
  unfold module_dtor_stmt. intros until lo. intros HPRE ST LO KH MI RSTK RIMG RW.
  pose proof KH as KH'. unfold KHIGH in KH'. unfold MDTOR_DEPTH in LO.
  pose proof (bv_unsigned_in_range 64 sp) as RSP. unfold bv_modulus in RSP. cbn in RSP.
  pose proof HPRE as P. unfold mdtor_pre, gdesc in P.
  destruct P as (RT & GSS & FLG & MTX & (D0 & B0) & (D1 & B1) & (D2 & B2) & (D3 & B3) & (D4 & B4) & (D5 & B5) & (D6 &
    B6) & (D7 & B7) & (D8 & B8) & (D9 & B9) & (D10 & B10) & (D11 & B11) & (D12 & B12) & (D13 & B13) & (D14 & B14) & (D15
    & B15) & (D16 & B16) & (D17 & B17) & (D18 & B18) & (D19 & B19) & (D20 & B20) & (D21 & B21) & (D22 & B22) & (D23 &
    B23) & (D24 & B24) & (D25 & B25) & (D26 & B26) & (D27 & B27) & (D28 & B28) & (D29 & B29) & (D30 & B30) & (D31 & B31)
    & [j0 S0] & [j1 S1] & [j2 S2] & [j3 S3] & [j4 S4] & [j5 S5] & [j6 S6] & [j7 S7] & [j8 S8] & [j9 S9] & [j10 S10] &
    [j11 S11] & [j12 S12] & [j13 S13] & [j14 S14] & [j15 S15] & [j16 S16] & [j17 S17] & [j18 S18] & [j19 S19] & [j20
    S20] & [j21 S21] & [j22 S22] & [j23 S23] & [j24 S24] & [j25 S25] & [j26 S26] & [j27 S27] & [j28 S28] & [j29 S29] &
    [j30 S30] & [j31 S31] & [j32 S32]).
  lit_addr.
  change (2^64 - 1) with 18446744073709551615 in D0, D1, D2, D3, D4, D5, D6, D7, D8, D9, D10, D11, D12, D13, D14, D15,
    D16, D17, D18, D19, D20, D21, D22, D23, D24, D25, D26, D27, D28, D29, D30, D31.
  park D0; park B0. park D1; park B1. park D2; park B2. park D3; park B3. park D4; park B4. park D5; park B5. park D6;
    park B6. park D7; park B7. park D8; park B8. park D9; park B9. park D10; park B10. park D11; park B11. park D12;
    park B12. park D13; park B13. park D14; park B14. park D15; park B15. park D16; park B16. park D17; park B17. park
    D18; park B18. park D19; park B19. park D20; park B20. park D21; park B21. park D22; park B22. park D23; park B23.
    park D24; park B24. park D25; park B25. park D26; park B26. park D27; park B27. park D28; park B28. park D29; park
    B29. park D30; park B30. park D31; park B31.
  pose proof RT as RT'. destruct RT' as (PGC & GOT & GOT80 & REAL & SHB & INI & CANP & THR & RGL).
  unfold MDTOR_W in RW.
  repeat lazymatch type of RW with Forall _ (_ :: _) =>
    let H := fresh "RW" in pose proof (Forall_inv RW) as H; cbn [fst snd] in H; apply Forall_inv_tail in RW end.
  lit_rng.
  pose proof (munch_refl [(bv_unsigned sp - 1024, bv_unsigned sp); (0xd6800, 0xd6808); (0xd7770, 0xd7778); (0x7fffc4ec,
    0x7fffc4f0); (0x7fffc508, 0x7fffca60); (0x7fffc5b4, 0x7fffc8d4); (0x7fffc8dc, 0x7fffc90c); (0x7fffca68, 0x7fffca80);
    (0x800b98a8, 0x800c38a8); (0x80012bfc, 0x80012cfc)]%Z m) as MU.
  pose proof (wmono_refl bsegs m) as WM.
  assert (DISJ : forall A n, 0 <= n -> 0xd5fe0 <= A -> A + n <= 0xd67e0 -> disjoint_from [(bv_unsigned sp - 1024,
    bv_unsigned sp); (0xd6800, 0xd6808); (0xd7770, 0xd7778); (0x7fffc4ec, 0x7fffc4f0); (0x7fffc508, 0x7fffca60);
    (0x7fffc5b4, 0x7fffc8d4); (0x7fffc8dc, 0x7fffc90c); (0x7fffca68, 0x7fffca80); (0x800b98a8, 0x800c38a8); (0x80012bfc,
    0x80012cfc)]%Z A n).
  { intros A n Hn HA HB. cbn [disjoint_from fst snd]. repeat split; lia. }
  assert (RSF : rng RNG (bv_unsigned sp + -272) 272) by (eapply rng_sub'; [exact RSTK | lia]). move RIMG at bottom.
  sort_lits. move S0 at top. move S1 at top. move S2 at top. move S3 at top. move S4 at top. move S5 at top. move S6 at
    top. move S7 at top. move S8 at top. move S9 at top. move S10 at top. move S11 at top. move S12 at top. move S13 at
    top. move S14 at top. move S15 at top. move S16 at top. move S17 at top. move S18 at top. move S19 at top. move S20
    at top. move S21 at top. move S22 at top. move S23 at top. move S24 at top. move S25 at top. move S26 at top. move
    S27 at top. move S28 at top. move S29 at top. move S30 at top. move S31 at top. move S32 at top.
  carve_frame 16%nat ST.
  do 9 hstep.
  carve_frame 16%nat ST.
  do 3 hstep. astep. hstep. hstep. astep. do 2 hstep. astep. do 4 hstep.
  carve_frame 176%nat ST.
  do 14 hstep.
  do 5 hstep.
  replace (sx32 (Z_to_bv 64 1)) with (Z_to_bv 64 1 : word) by (vm_compute; reflexivity).
  astep.
  steps_to 0x4b3dc%Z.
  amo_step. astep. amo_step. astep. astep.
  move MTX after RGL.
  hstep. hstep. astep.
  steps_to 0x4b4f0%Z.
  unpark D0 MU WM DISJ; unpark B0 MU WM DISJ. move D0 after REAL. move B0 after D0.
  assert (RX : rng RNG 0x7fffc4ec 4) by (apply (rng_sub' _ _ _ _ _ RW2); lia).
  call (unreg_one_spec RNG 0x7fffc4ec 4 0x7fffc4f0). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc4ec.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd5fe0; clear_at 0xd5ff0.
  unpark D1 MU WM DISJ; unpark B1 MU WM DISJ. move D1 after REAL. move B1 after D1.
  assert (RX : rng RNG 0x7fffc508 12) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc508 12 0x7fffc514). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc508.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6020; clear_at 0xd6030.
  unpark D2 MU WM DISJ; unpark B2 MU WM DISJ. move D2 after REAL. move B2 after D2.
  assert (RX : rng RNG 0x7fffc514 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc514 8 0x7fffc51c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc514.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6060; clear_at 0xd6070.
  unpark D3 MU WM DISJ; unpark B3 MU WM DISJ. move D3 after REAL. move B3 after D3.
  assert (RX : rng RNG 0x7fffc51c 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc51c 8 0x7fffc524). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc51c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd60a0; clear_at 0xd60b0.
  unpark D4 MU WM DISJ; unpark B4 MU WM DISJ. move D4 after REAL. move B4 after D4.
  assert (RX : rng RNG 0x7fffc524 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc524 8 0x7fffc52c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc524.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd60e0; clear_at 0xd60f0.
  unpark D5 MU WM DISJ; unpark B5 MU WM DISJ. move D5 after REAL. move B5 after D5.
  assert (RX : rng RNG 0x7fffc52c 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc52c 8 0x7fffc534). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc52c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6120; clear_at 0xd6130.
  unpark D6 MU WM DISJ; unpark B6 MU WM DISJ. move D6 after REAL. move B6 after D6.
  assert (RX : rng RNG 0x7fffc534 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc534 8 0x7fffc53c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc534.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6160; clear_at 0xd6170.
  unpark D7 MU WM DISJ; unpark B7 MU WM DISJ. move D7 after REAL. move B7 after D7.
  assert (RX : rng RNG 0x7fffc53c 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc53c 8 0x7fffc544). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc53c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd61a0; clear_at 0xd61b0.
  unpark D8 MU WM DISJ; unpark B8 MU WM DISJ. move D8 after REAL. move B8 after D8.
  assert (RX : rng RNG 0x7fffc544 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc544 8 0x7fffc54c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc544.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd61e0; clear_at 0xd61f0.
  unpark D9 MU WM DISJ; unpark B9 MU WM DISJ. move D9 after REAL. move B9 after D9.
  assert (RX : rng RNG 0x7fffc54c 12) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc54c 12 0x7fffc558). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc54c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6220; clear_at 0xd6230.
  unpark D10 MU WM DISJ; unpark B10 MU WM DISJ. move D10 after REAL. move B10 after D10.
  assert (RX : rng RNG 0x7fffc558 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc558 8 0x7fffc560). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc558.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6260; clear_at 0xd6270.
  unpark D11 MU WM DISJ; unpark B11 MU WM DISJ. move D11 after REAL. move B11 after D11.
  assert (RX : rng RNG 0x7fffc560 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc560 8 0x7fffc568). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc560.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd62a0; clear_at 0xd62b0.
  unpark D12 MU WM DISJ; unpark B12 MU WM DISJ. move D12 after REAL. move B12 after D12.
  assert (RX : rng RNG 0x7fffc568 12) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc568 12 0x7fffc574). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc568.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd62e0; clear_at 0xd62f0.
  unpark D13 MU WM DISJ; unpark B13 MU WM DISJ. move D13 after REAL. move B13 after D13.
  assert (RX : rng RNG 0x7fffc574 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc574 8 0x7fffc57c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc574.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6320; clear_at 0xd6330.
  unpark D14 MU WM DISJ; unpark B14 MU WM DISJ. move D14 after REAL. move B14 after D14.
  assert (RX : rng RNG 0x7fffc57c 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc57c 8 0x7fffc584). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc57c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6360; clear_at 0xd6370.
  unpark D15 MU WM DISJ; unpark B15 MU WM DISJ. move D15 after REAL. move B15 after D15.
  assert (RX : rng RNG 0x7fffc584 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc584 8 0x7fffc58c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc584.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd63a0; clear_at 0xd63b0.
  unpark D16 MU WM DISJ; unpark B16 MU WM DISJ. move D16 after REAL. move B16 after D16.
  assert (RX : rng RNG 0x7fffc58c 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc58c 8 0x7fffc594). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc58c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd63e0; clear_at 0xd63f0.
  unpark D17 MU WM DISJ; unpark B17 MU WM DISJ. move D17 after REAL. move B17 after D17.
  assert (RX : rng RNG 0x7fffc594 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc594 8 0x7fffc59c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc594.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6420; clear_at 0xd6430.
  unpark D18 MU WM DISJ; unpark B18 MU WM DISJ. move D18 after REAL. move B18 after D18.
  assert (RX : rng RNG 0x7fffc59c 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc59c 8 0x7fffc5a4). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc59c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6460; clear_at 0xd6470.
  unpark D19 MU WM DISJ; unpark B19 MU WM DISJ. move D19 after REAL. move B19 after D19.
  assert (RX : rng RNG 0x7fffc5a4 8) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc5a4 8 0x7fffc5ac). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc5a4.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd64a0; clear_at 0xd64b0.
  unpark D20 MU WM DISJ; unpark B20 MU WM DISJ. move D20 after REAL. move B20 after D20.
  assert (RX : rng RNG 0x7fffc5b4 160) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc5b4 160 0x7fffc654). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc5b4.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd64e0; clear_at 0xd64f0.
  unpark D21 MU WM DISJ; unpark B21 MU WM DISJ. move D21 after REAL. move B21 after D21.
  assert (RX : rng RNG 0x7fffc654 640) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc654 640 0x7fffc8d4). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc654.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6520; clear_at 0xd6530.
  unpark D22 MU WM DISJ; unpark B22 MU WM DISJ. move D22 after REAL. move B22 after D22.
  assert (RX : rng RNG 0x7fffc8dc 12) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc8dc 12 0x7fffc8e8). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc8dc.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6560; clear_at 0xd6570.
  unpark D23 MU WM DISJ; unpark B23 MU WM DISJ. move D23 after REAL. move B23 after D23.
  assert (RX : rng RNG 0x7fffc8e8 12) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc8e8 12 0x7fffc8f4). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc8e8.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd65a0; clear_at 0xd65b0.
  unpark D24 MU WM DISJ; unpark B24 MU WM DISJ. move D24 after REAL. move B24 after D24.
  assert (RX : rng RNG 0x7fffc8f4 12) by (apply (rng_sub' _ _ _ _ _ RW5); lia).
  call (unreg_one_spec RNG 0x7fffc8f4 12 0x7fffc900). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc8f4.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd65e0; clear_at 0xd65f0.
  unpark D25 MU WM DISJ; unpark B25 MU WM DISJ. move D25 after REAL. move B25 after D25.
  assert (RX : rng RNG 0x7fffc900 12) by (apply (rng_sub' _ _ _ _ _ RW5); lia).
  call (unreg_one_spec RNG 0x7fffc900 12 0x7fffc90c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc900.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6620; clear_at 0xd6630.
  unpark D26 MU WM DISJ; unpark B26 MU WM DISJ. move D26 after REAL. move B26 after D26.
  assert (RX : rng RNG 0x7fffc90c 320) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffc90c 320 0x7fffca4c). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffc90c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6660; clear_at 0xd6670.
  unpark D27 MU WM DISJ; unpark B27 MU WM DISJ. move D27 after REAL. move B27 after D27.
  assert (RX : rng RNG 0x7fffca4c 20) by (apply (rng_sub' _ _ _ _ _ RW3); lia).
  call (unreg_one_spec RNG 0x7fffca4c 20 0x7fffca60). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffca4c.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd66a0; clear_at 0xd66b0.
  unpark D28 MU WM DISJ; unpark B28 MU WM DISJ. move D28 after REAL. move B28 after D28.
  assert (RX : rng RNG 0x7fffca68 8) by (apply (rng_sub' _ _ _ _ _ RW6); lia).
  call (unreg_one_spec RNG 0x7fffca68 8 0x7fffca70). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffca68.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd66e0; clear_at 0xd66f0.
  unpark D29 MU WM DISJ; unpark B29 MU WM DISJ. move D29 after REAL. move B29 after D29.
  assert (RX : rng RNG 0x7fffca70 8) by (apply (rng_sub' _ _ _ _ _ RW6); lia).
  call (unreg_one_spec RNG 0x7fffca70 8 0x7fffca78). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffca70.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6720; clear_at 0xd6730.
  unpark D30 MU WM DISJ; unpark B30 MU WM DISJ. move D30 after REAL. move B30 after D30.
  assert (RX : rng RNG 0x7fffca78 8) by (apply (rng_sub' _ _ _ _ _ RW6); lia).
  call (unreg_one_spec RNG 0x7fffca78 8 0x7fffca80). all: side RIMG RSTK KH. clear RX. clear_at 0x7fffca78.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd6760; clear_at 0xd6770.
  unpark D31 MU WM DISJ; unpark B31 MU WM DISJ. move D31 after REAL. move B31 after D31.
  assert (RX : rng RNG 0x800b98a8 40960) by (apply (rng_sub' _ _ _ _ _ RW7); lia).
  call (unreg_one_spec RNG 0x800b98a8 40960 0x800c38a8). all: side RIMG RSTK KH. clear RX. clear_at 0x800b98a8.
  lit_nat. hstep. hstep. astep. hstep. hstep. astep. clear_at 0xd67a0; clear_at 0xd67b0.
  steps_to 0x4b70c%Z. hstep.
  move RW8 at bottom.
  call_sp (poison_low_spec RNG 0x80012bfc 256). all: side RIMG RSTK KH. clear RW8.
  lit_nat.
  steps_to 0x4b74c%Z.
  amo_step. astep. amo_step. astep. astep.
  astep.
  steps_to 0x4b9a4%Z.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -208) _, S : stk _ _ lo _ |- _ => release_frame H S (bv_unsigned sp + -32) end.
  hstep. hstep. hstep. hstep.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -32) _, S : stk _ _ lo _ |- _ => release_frame H S (bv_unsigned sp + -16) end.
  hstep. hstep. hstep.
  match goal with H : rw_cells _ _ (bv_unsigned sp + -16) _, S : stk _ _ lo _ |- _ => release_frame H S (bv_unsigned sp) end.
  hstep.
  unfold module_dtor_post. sys_finish.
Qed.

End CANSEC3.
End P9.
Section CANSEC3.
Context {rc : runConstT}.
Theorem module_dtor_proof : module_dtor_stmt mdtor_pre.
Proof using . ltac2:(PinC.pin_clear []).
  unfold module_dtor_stmt. intros until lo. intros HPRE ST LO KH MI RS RI RW.
  unfold MDTOR_W in RW. inversion_clear RW as [|? ? R0 RW']. inversion_clear RW' as [|? ? R1 RW]. inversion_clear RW as
    [|? ? R2 RW'].
  inversion_clear RW' as [|? ? R3 RW]. inversion_clear RW as [|? ? R4 RW']. cbn [fst snd] in R0, R1, R2, R3, R4.
  eapply evtF_mono.
  - eapply (P9.module_dtor_proof RNG); try eassumption. unfold W9.MDTOR_W.
    repeat apply Forall_cons; try apply Forall_nil; cbn [fst snd];
      first [ solve [eapply rng_sub'; [exact R0 | lia]] | solve [eapply rng_sub'; [exact R1 | lia]] | solve [eapply
        rng_sub'; [exact R2 | lia]]
            | solve [eapply rng_sub'; [exact R3 | lia]] | solve [eapply rng_sub'; [exact R4 | lia]] ].
  - intros ms' PO. unfold W9.module_dtor_post in PO. unfold module_dtor_post. destruct_exs PO. destruct PO as (E & MU &
    RE).
    do 16 eexists. split; [exact E|]. split; [|exact RE]. revert MU. apply munch_weaken.
    intros a H. cbn [outside] in H |- *. repeat split; lia.
Qed.

Section Closed.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
  Hypothesis get_set : forall s so, get_so (set_so so s) = so.
  Hypothesis set_set : forall s so so', set_so so' (set_so so s) = set_so so' s.
  Hypothesis set_get : forall s, set_so (get_so s) s = s.

  Definition aexit_spec_closed (FOE : funcs_on_exit_specA_stmt) :=
    aexit_spec get_so set_so mdtor_pre module_dtor_proof mdtor_pre_frame FOE
               (F_stdio_exit.stdio_exit_proof get_so set_so get_set set_set set_get).
End Closed.
End CANSEC3.
End F_module_dtor.

Module ADriver_iface.
Import Stdlib.ZArith.ZArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import stdpp.gmap.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Fpu LinuxProcessSemantics.Riscv.Sem.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac
  RegsEquivAnd2More.Image
  MachineStepsAndNumberGoals.ZBridge
  SysStepAndMonadX.SysStep ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode Arr MemAnd3More.FP.
Import Prelim StdioAnd5More.Monad STree StdioAnd5More.Stdio
  StdioAnd5More.Driver
  ProgramModel.Adapter AsanCtrl_data.AsanCtrl AsanCtrl AsanEmbed AsanProgDepsAnd2More.ProgA
    AsanProgDepsAnd2More.AsanProgDeps.
Import StepFAndExecF.ExecF ITreeA NodesAAndSysStepF.SysStepF Shadow.
Import BImg AProtoAnd2More.AProto
  BothRuntimeState_general2And3More.ABase_general.ABase
  AsanStatementsAndWalkKit_general.AMalloc_iface
  C8_Iface_general.ABase
  KitCore_general.ABase
  BothStatementsAndWalkKit.AMalloc_iface AsanStatementsAndWalkKit_general.AUri_kit
  BothRuntimeState_factsAnd2More.BothStatementsAndWalkKit_facts.AUri_kit
  BothStatementsAndWalkKit.AUri_kit AsanStatementsAndWalkKit_general.AHarness_iface
  BothStatementsAndWalkKit.AHarness_iface.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.F_syscalls
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.StdioFiles
  BothRuntimeState_general2And3More.Stdio_kit_general.Stdio_kit
  Stdio_kitAndRtCells.Stdio_kit
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_ubsan_agrees_alloc_forced_only.BothW.MonadF
    C8_Iface_general2And3More.AExit_general.AExit
  BothExit.AExit
  BothOutputAndExit.F_module_dtor.
Export BothExit.AF_atexit.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= zify_lit_hook.
Local Ltac Z.euclidean_division_equations_cleanup ::= zify_cheap_cleanup.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia_tier0u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia_tier0u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.tlia_u ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide)
  ltac:(WalkAndLiaTier0U.LiaTier0U.tlia_u_body).
Local Ltac WalkAndLiaTier0U.LiaTier0U.lia3_u ::= gdisp ltac:(WalkAndLiaTier0U.LiaTier0U.lia3_u_body).
Import AD_main_C_generalAnd6More.AsanOutputAndExit_general2.ADriver_iface.
Section CANSEC1. Context {rc : runConstT}.
Definition AMAIN_PC : Z := 0x8c69c.
Definition ASTAGE2_RET : Z := 0xbd8bc.
Definition AEXIT_PC : Z := 0xbdfbc.
Definition ATARGET_ALLOC_INIT : Z := 0x8c960.
Definition ATARGET_ALLOC_COUNT : Z := 0x8c964.
Definition ATARGET_RUN : Z := 0x8c96c.
Definition AEMIT_PRINTF : Z := 0x8caf4.
Definition AGOT_FUZZ_INIT : Z := 0xd2320.
Definition AINIT_FLAG : Z := 0x60c510.
Definition AGOT_STDERRP : Z := 0xd2318.
Definition ASTDERRP : Z := 0xd15b0.

Definition ASTAGE : Z := 0x5fc510.
Definition RSTG : region := mkRegion 0x5fc510 0x60c510 0x5fc500 0x60c540.
Definition ASTG (m : amem) : Prop := exists sj, rw_cells bsegs m ASTAGE [CB ASTAGE_LEN sj].

Definition ATARGET_RUN_STACK : Z := 80 + AHARNESS_STACK.

Definition RFMT : region := mkRegion 0x10000 0x22740 0x10000 0x22740.
Definition rodata_sh0 (m : amem) : Prop :=
  shadow_bytes m (shad 0x10000) (shad 0x22740) (fun _ => 0) /\ wr_at bsegs m (shad 0x10000) (shad 0x22740 - shad 0x10000).

Lemma rodata_sh0_rclean : forall m, rodata_sh0 m -> rclean m RFMT.
Proof using . ltac2:(PinC.pin_clear []).
  intros m [SB WR]. unfold rclean, RFMT, shclean; cbn [r_lo r_hi r_rlo r_rhi]. split; [|lia].
  split; [| split; [unfold hull64, KEND; lia| split; [exact WR| unfold app_blk, KLOW; lia]]].
  destruct SB as (_ & _ & SB). split; [lia|]. split; [lia|].
  intros G Hlt Hlo Hhi. exists (Z_to_bv 8 0). split.
  - apply SB. rewrite !shad_div. change ASHOFF with 0x7fff8000. lia.
  - left. reflexivity.
Qed.

Lemma rodata_sh0_fmt : forall m A n, rodata_sh0 m -> 0x10000 + 64 <= A -> 0 <= n -> A + n + 64 <= 0x22740 ->
  shadow_bytes m (shad (A - 64)) (shad (A + n + 64)) (fun _ => 0).
Proof using . ltac2:(PinC.pin_clear []).
  intros m A n [SB _] H1 H2 H3. eapply shadow_bytes_sub; [exact SB | |]; apply shad_mono; lia.
Qed.

Lemma rodata_sh0_frame : forall W m m', rodata_sh0 m -> munch W m m' -> wmono bsegs m m' -> appW W -> rodata_sh0 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros W m m' [SB WR] MU WM AW. split.
  - eapply shadow_bytes_munch; [exact SB | exact MU |].
    pose proof (appW_shadow_disjoint W 0x10000 0x22740 AW ltac:(lia) ltac:(unfold KEND; lia)) as D. exact D.
  - eapply wr_at_transport; [exact WR | exact WM].
Qed.

Definition drv_img_ranges : list (Z * Z) :=
  [(0x10000, 0x22740);
   (0x60c510, 0x60c530);
   (RSTDERR, RSTDERR + 232); (RSTDOUT, RSTDOUT + 232); (0xd5dc8, 0xd5dd0); (0xd5eb8, 0xd5ec0); (0xd5fa8, 0xd5fb0);
   (0x67d768, 0x67dbc0);
   (0x65cfd0, 0x65cfd8); (0x67d0b8, 0x67d0c0); (0x67d0c8, 0x67d2e8); (0x67d2e8, 0x67d2f0);
   (0x67d308, 0x67d318);
   (0xd5fe0, 0xd6808); (0xd6850, 0xd6851); (0xd33f8, 0xd3400);
   (0x16bd60, 0x16bd61); (0xd76d0, 0xd76d4); (0xd7770, 0xd7778);
   (0x22760, 0x22780); (0x22840, 0x25300); (0x22da0, 0x246a0);
   (0xd5ec0, 0xd5f50);
   (0x5fc500, 0x60c540);
   (0x246e0, 0x24860);
   (0x25340, 0x25400);
   (0x60c540, 0x65c540)]%Z.


Definition aat_exit (code : Z) (s : APS) (RNG : footprint) (ms : machine_state) : Prop :=
  exists (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo t : Z) (cdt thr sec : byte) (tm1 dso guard : word),
    ms = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
            F (Z_to_bv 64 AEXIT_PC) fc None m (seg_rom bsegs)
    /\ mdtor_pre m
    /\ stk bsegs m lo (bv_unsigned sp)
    /\ rw_cells bsegs m 0x65cfd0 [C4 (Z_to_bv 64 t)]
    /\ rw_cells bsegs m 0x67d2e8 [C4 (Z_to_bv 64 0)]
    /\ rw_cells bsegs m 0x67d308 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]
    /\ atx_exit m
    /\ rw_cells bsegs m 0x16bd60 [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m 0xd23b8 [C8 (Z_to_bv 64 0xce288); C8 (Z_to_bv 64 0xce278)]
    /\ rw_cells bsegs m 0xce278 [C8 (Z_to_bv 64 0x8ce58); C8 (Z_to_bv 64 0x3c034)]
    /\ rw_cells bsegs m 0xd6850 [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m 0xd1688 [C8 (Z_to_bv 64 0xbdea0); C8 (Z_to_bv 64 0)]
    /\ rw_cells bsegs m 0xd33f8 [C8 dso]
    /\ rw_cells bsegs m 0x67d770 [C8 (Z_to_bv 64 0)] /\ rw_cells bsegs m 0xd5fa8 [C8 (Z_to_bv 64 RSTDIN)] /\ rw_cells bsegs m RSTDIN stdin_cells
    /\ rw_cells bsegs m 0xd5eb8 [C8 (Z_to_bv 64 RSTDOUT)] /\ rw_cells bsegs m 0xd5dc8 [C8 (Z_to_bv 64 RSTDERR)]
    /\ stdout_file m (aps_so s) /\ stderr_file m
    /\ rw_cells bsegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells bsegs m ssp_guard [C8 guard]
    /\ mem_inv bsegs m
    /\ tp = Z_to_bv 64 RTP /\ a0 = Z_to_bv 64 code
    /\ 0 < t < 4194304 /\ lo <= bv_unsigned sp - 48 - MDTOR_DEPTH /\ KHIGH <= lo
    /\ rng RNG lo (bv_unsigned sp - lo) /\ rng_aimg RNG /\ Forall (fun iv => rng RNG (fst iv) (snd iv - fst iv)) MDTOR_W /\ rng0 RNG
    /\ bv_unsigned sp < 2^47.





Section DrvStmts.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).


  Definition dmalloc_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (n lo : Z) (m : amem)
      (r : astate * option AsanCtrl.aptr) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI LB (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ match snd r with
         | None => False
         | Some p => exists A junk,
             a0 = Z_to_bv 64 A /\ ablock_range A n
             /\ AHEAP AI L RNG' (fst r) (HB p A n :: LB) m'
             /\ rw_cells bsegs m' A [CB (Z.to_nat n) junk]
             /\ rng RNG' A n /\ rng RNG' (shad A) (shlen (n + 7))
             /\ (is_primary n = false -> A = AsanCtrl.aptr_addr (fst r) p)
         end.

  Definition dmalloc_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (n lo : Z) (RESV : list (Z * Z)),
      AHEAP AI L RNG st LB m -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AMALLOC_PC; bv_unsigned ra] (al_U L) -> In [AMALLOC_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
      aresv_ok L RESV ->
      implS bsegs RNG (aembed ATOP (AsanCtrl_data.AsanCtrl.amalloc ATOP RESV st n))
            (epostF (dmalloc_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB n lo m))
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).

  Definition dfree_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (p : AsanCtrl.aptr) (lo : Z) (m : amem)
      (r : astate) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI (lb_remove p LB) (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG' r (lb_remove p LB) m'.

  Definition dfree_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (p : AsanCtrl.aptr) (A n lo : Z),
      AHEAP AI L RNG st LB m -> In (HB p A n) LB -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 A ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
      implS bsegs RNG (aembed ATOP (AsanCtrl.afree st (Some p)))
            (epostF (dfree_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB p lo m))
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).

  Definition dfree_null_post (L : alayout) (RNG : footprint)
      (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (st : astate) (LB : list ablock) (lo : Z) (m : amem) : machine_state -> Prop :=
    fun ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom bsegs)
      /\ mem_inv bsegs m' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ aheap_pres CI LB (bv_unsigned sp) m m' /\ astk_shadow_pres (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG st LB m'.

  Definition dfree_null_stmt : Prop :=
    forall (L : alayout) (RNG : footprint)
           (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : amem) (st : astate) (LB : list ablock) (lo : Z),
      AHEAP AI L RNG st LB m -> mem_inv bsegs m ->
      stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
      tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 0 ->
      bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
      In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
      rng RNG lo (al_top L - lo) ->
      bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
      evtF bsegs RNG (dfree_null_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc st LB lo m)
           (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).

  Definition ashenv_law : Prop := forall L RNG st LB m, AHEAP AI L RNG st LB m -> ashenv m.

  Lemma ashenv_law_holds : ashenv_law.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros L RNG st LB m AH. pose proof (AI_rtcells AI _ _ _ _ _ AH) as RT. unfold artcells in RT. decompose [and] RT.
    unfold ashenv. repeat match goal with |- _ /\ _ => split end; assumption.
  Qed.

  Lemma dmalloc_M : dmalloc_stmt -> forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (s : APS) (LB : list ablock) (n lo : Z),
    AHEAP AI L RNG (aps_m s) LB m -> mem_inv bsegs m ->
    stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AMALLOC_STACK ->
    tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 n -> 1 <= n <= AREQMAX ->
    bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AMALLOC_PC -> bv_unsigned sp mod 16 = 0 ->
    In [AMALLOC_PC; bv_unsigned ra] (al_U L) -> In [AMALLOC_PC] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
    aps_ok L s ->
    implMA RNG (amalloc_M n) s
      (fun r s' RNG' ms' => aps_rest s' = aps_rest s
         /\ dmalloc_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (aps_m s) LB n lo m (aps_m s', r) RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AMALLOC_SYM) fc None m (seg_rom bsegs)).
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros DM. intros. lazymatch goal with H : aps_ok _ _ |- _ => destruct H as [HRV HAT] end.
    apply implMA_amalloc; [exact HAT|]. eapply implF_epost_mono; [eapply DM; eauto|].
    cbv beta. intros [st' r] RNG' ms' PO. split; [reflexivity| exact PO].
  Qed.

  Lemma dfree_M : dfree_stmt -> forall (L : alayout) (RNG : footprint)
      (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
      (F : bvmap 5 word) (fc : bv 32) (m : amem) (s : APS) (LB : list ablock) (p : AsanCtrl.aptr) (A n lo : Z),
    AHEAP AI L RNG (aps_m s) LB m -> In (HB p A n) LB -> mem_inv bsegs m ->
    stk bsegs m lo (bv_unsigned sp) -> ATOP + 4096 <= lo -> lo <= bv_unsigned sp - AFREE_STACK ->
    tp = Z_to_bv 64 ATP -> a0 = Z_to_bv 64 A ->
    bv_unsigned s0 <= bv_unsigned sp -> 4096 <= bv_unsigned ra -> bv_unsigned ra <> AFREE_PC -> bv_unsigned sp mod 16 = 0 ->
    In [AFREE_PC; bv_unsigned ra] (al_U L) -> In [AFREE_PC] (al_U L) ->
    rng RNG lo (al_top L - lo) ->
    bv_unsigned sp < 2^47 -> rng RNG lo (bv_unsigned sp - lo) ->
    aps_ok L s ->
    implMA RNG (afree_M p) s
      (fun _ s' RNG' ms' => aps_rest s' = aps_rest s
         /\ dfree_post L RNG ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc (aps_m s) LB p lo m (aps_m s') RNG' ms')
      (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
          F (Z_to_bv 64 AFREE_SYM) fc None m (seg_rom bsegs)).
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros DF. intros. lazymatch goal with H : aps_ok _ _ |- _ => destruct H as [HRV HAT] end.
    apply implMA_afree; [exact HAT|]. eapply implF_epost_mono; [eapply DF; eauto|].
    cbv beta. intros st' RNG' ms' PO. split; [reflexivity| exact PO].
  Qed.

  Lemma aunw_drv : forall m L RNG lo PC (sp s0 ra : word),
    bv_unsigned s0 <= bv_unsigned sp -> bv_unsigned sp < 2^47 ->
    In [PC; bv_unsigned ra] (al_U L) -> In [PC] (al_U L) -> rng RNG lo (al_top L - lo) ->
    aunw m L RNG lo PC sp s0 ra [].
  Proof using . ltac2:(PinC.pin_clear []).
    intros m L RNG lo PC sp s0 ra Hs0 Hsp U2 U1 R. unfold aunw.
    destruct (Z.lt_ge_cases (bv_unsigned sp + 16) (al_top L)) as [LT|GE].
    - left. split; [exact LT|]. split; [apply uc_stop; lia|]. split; [cbn; lia|]. split; [exact U2| exact R].
    - right. split; [lia|]. split; [exact Hsp| exact U1].
  Qed.

  Lemma astk_shadow_pres_of_aheap_pres : forall LB (sp : Z) m m',
    aheap_pres CI LB sp m m' -> sp <= 2^47 -> astk_shadow_pres sp m m'.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros LB sp m m' HP Hsp a Ha. unfold shad, AsanEmbed.ASHOFF in Ha. rewrite !Z.shiftr_div_pow2 in Ha by lia. change (2^3) with 8 in Ha.
    destruct (HP a) as [E _]; [lia| | exact E].
    right. right. right. exists (8 * (a - 2147450880)). split.
    - left. atop_facts. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
    - unfold shad, AsanEmbed.ASHOFF. rewrite Z.shiftr_div_pow2 by lia. change (2^3) with 8. pose proof ATOP_al16. Z.div_mod_to_equations. lia.
  Qed.

  Theorem dmalloc_of_AI : dmalloc_stmt.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    unfold dmalloc_stmt. intros until RESV. intros AH MI ST BOT LO TP A0 N S0 RA RA' SP16 U2 U1 RT SP47 RS ROK.
    eapply implF_epost_mono.
    - eapply (AI_malloc AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros [st' r] RNG' ms' (LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & RR).
      split; [exact LE|]. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact RR].
  Qed.

  Theorem dfree_of_AI : dfree_stmt.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    unfold dfree_stmt. intros until lo. intros AH IN MI ST BOT LO TP A0 S0 RA RA' SP16 U2 U1 RT SP47 RS.
    eapply implF_epost_mono.
    - eapply (AI_free AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros st' RNG' ms' (LE & t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & AH').
      split; [exact LE|]. exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact AH'].
  Qed.

  Theorem dfree_null_of_AI : dfree_null_stmt.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    unfold dfree_null_stmt. intros until lo. intros AH MI ST BOT LO TP A0 S0 RA RA' SP16 U2 U1 RT SP47 RS.
    eapply evtF_mono.
    - eapply (AI_free_null AI) with (tr := []); try eassumption.
      + apply aunw_drv; assumption.
      + lia.
    - cbv beta. intros ms' (t0' & t1' & t2' & a0' & a1' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m' & -> & MI' & ST' & HP & AH').
      exists t0', t1', t2', a0', a1', a2', a3', a4', a5', a6', a7', t3', t4', t5', t6', m'.
      split; [reflexivity|]. split; [exact MI'|]. split; [exact ST'|]. split; [exact HP|].
      split; [eapply astk_shadow_pres_of_aheap_pres; [exact HP| lia]| exact AH'].
  Qed.
End DrvStmts.

Section TargetRun.
  Variable AI : AMallocIface.
  Notation CI := (aci AI).

  Definition atrun_cells0 (m : amem) : Prop :=
    rw_cells bsegs m AINIT_FLAG [C1 (Z_to_bv 8 0)]
    /\ rw_cells bsegs m AAEF_INCB [C1 (Z_to_bv 8 0)]
    /\ atx_cells1w m
    /\ (exists cdt thr sec tm1, rw_cells bsegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1]).

  Definition atrun_ivs : list (Z * Z) :=
    [(RSTDOUT, RSTDOUT + 232); (RSTDOUT_BUF, RSTDOUT_BUF + 1024); (AINIT_FLAG, AINIT_FLAG + 5); (AATX, AATX + AATX_N);
     (Symbols.AsanUbsan.s__ZL6buffer, Symbols.AsanUbsan.s__ZL6buffer + 262144)].


  Definition adrv_pres (LB : list ablock) (SP : Z) (m m' : amem) : Prop :=
    forall a, 0 <= a < 2^64 -> (aclient_addr CI LB SP a \/ (shad ATOP <= a < shad SP)) -> ~ rin_ivs atrun_ivs a ->
      m' (wa a) = m (wa a) /\ (wview bsegs m (wa a) <> None -> wview bsegs m' (wa a) <> None).


  Lemma adrv_pres_trans : forall LB SP m1 m2 m3, adrv_pres LB SP m1 m2 -> adrv_pres LB SP m2 m3 -> adrv_pres LB SP m1 m3.
  Proof using rc AI. ltac2:(PinC.pin_clear [@rc; @AI]).
    intros LB SP m1 m2 m3 H1 H2 a Ha Hc Hx. destruct (H1 a Ha Hc Hx) as [E1 W1]. destruct (H2 a Ha Hc Hx) as [E2 W2].
    split; [congruence| auto].
  Qed.

  Definition atarget_run_postA (L : alayout) (RNG : footprint) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word)
      (s : APS) (LB : list ablock) (lo : Z) (canary : word) (m : amem)
      (r : Z) (s' : APS) (RNG' : footprint) : machine_state -> Prop :=
    fun ms' => fp_le RNG RNG' /\ exists t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 (F' : bvmap 5 word) (fc' : bv 32) (m' : amem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 r) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F' (ret_pc ra) fc' None m' (seg_rom bsegs)
      /\ 0 <= r <= 78
      /\ mem_inv bsegs m' /\ frm0 fc' /\ stk bsegs m' lo (bv_unsigned sp)
      /\ adrv_pres LB (bv_unsigned sp) m m'
      /\ AHEAP AI L RNG' (aps_m s') LB m'
      /\ stdout_file m' (aps_so s')
      /\ ssp_cells m' canary
      /\ aps_ok L s'
      /\ atx_cellsR m'.

  Variable rng_fs : alayout -> footprint -> Prop.

End TargetRun.
End CANSEC1.
End ADriver_iface.
