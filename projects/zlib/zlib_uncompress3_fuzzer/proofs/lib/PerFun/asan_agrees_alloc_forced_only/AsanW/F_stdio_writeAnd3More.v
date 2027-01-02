(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: close_spec, open_spec, read_spec, sysret_spec proved from the shared walk
   zshared/SysPShared.v; the lemmas no other file uses removed; the walk's image range given as arguments (SysPShared);
   read_ret moved to lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (a file that loads no image, for the walks for
   any image), into its module F_syscalls, which this file Exports; lia's entry points first run ZArithSel's hypothesis
   selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that clear unused section
   variables on 12 section lemmas. Addresses of this build written as names of its symbol module, Symbols.Asan; 16
   definitions and lemmas that only the ck/ copies used moved to ck/C7.v, and 2 that named them went. *)
(* Modified by Theorem Labs, 2026-12: 1 comment is removed. *)
(* Modified by Theorem Labs, 2026-12: z64, GLOBALS_TOP moved to lib/asan_agrees_alloc_forced_only/AsanW/KitCore.v (a
   file that loads no image, for the walks for any image), into its module StdioFiles, which this file Exports.
   Addresses of this build written as names of its symbol module, Symbols.Asan, with offsets. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires); tlia likewise; Proof using lines that clear unused section variables on 11 section lemmas; 2
   definitions and lemmas that only the ck/ copies used moved to ck/C7.v. *)
(* Modified by Theorem Labs, 2026-12: 3 Local redefinitions of tactics from Stdlib's Zify and from
   asan_agrees_alloc_forced_only's Lib/ZifyLit.v, so its proofs run the same tactic bodies as before. *)
(* Modified by Theorem Labs, 2026-12: stdio_write_spec proved from the shared walk zshared/StwPShared.v (__syscall_ret's
   code fact over the items of zshared/SysPShared.v); the lemmas no other file uses removed; lia's entry points first
   run ZArithSel's hypothesis selection (Local redefinitions after its Requires); tlia likewise; Proof using lines that
   clear unused section variables on 3 section lemmas. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_syscalls.v, SHA-256
   998e3ee3028653642e0306c90a16097561490b7e28183b66105b6e3b800e49cf and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/StdioFiles.v, SHA-256
   ef53e2cc871b466c4536bd8d5aaf9cfbd4837b91d3a671c4bf4934425493b9be and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/AF_atexit.v, SHA-256
   719b6fc9b94be151c08ef8a311b7d9eb44969e3c9d072df0f7034b8c49ee268a and
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdio_write.v, SHA-256
   4bae2f1bbfe57d537d124e99c9f61dcb8ff60d815c53b5eac2adbab507870e29; 4 files joined in one, each a module with its old
   name; addresses, sizes and names are this target's; without its lists of instruction words, which have a file of
   their own; one more argument where a lemma over the image's end is used. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/AsanW/F_stdio_writeAnd3More.v, SHA-256
   57558435f74025ff0decbf224d3bc502555a474e723db8c921af8f79077c049d; with the module paths and addresses of this target.
   *)
(* 4 modules, each named after the file that it was; other files name them F_stdio_writeAnd3More.<module>:
   F_syscalls, StdioFiles, AF_atexit, F_stdio_write. *)
From Stdlib Require ZArith.ZArith NArith.NArith Lists.List micromega.Lia Bool.Bool.
From LinuxProcessSemantics Require LinuxProcessSem.BvBase LinuxProcessSem.RiscvSemantics LinuxProcessSem.MemImageType
  LinuxProcessSem.State LinuxProcessSem.Run LinuxProcessSem.Sys.Fs.Namei Riscv.Prelude Riscv.Instr Riscv.Decode
  Riscv.DecodeC Riscv.Sem Riscv.Fpu LinuxProcessSem.StackLayout LinuxProcessSem.Specs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require ITree Nodes
  Decode
  SysStepAndMonadX Tac Arr MemAnd3More RegsEquivAnd2More InitMem.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW Require AImg KitCore
  MonadFAndAProto ABase Stdio_kitAndRtCells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require
  NodesAAndSysStepF
  StepFAndExecF Shadow ITreeA.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Common Require
  STRW_memsetAndRunDraw SFW1_lemmasAnd2More Stdio_pureAndMM_syscalls.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared Require OffsetPairAnd3More SysPShared
  KitCore_general
  StwPShared.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols ZArithSel.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Spec Require Prelim
  StdioAnd5More.

Module F_syscalls.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.LinuxProcessSem.Sys.Fs.Namei.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg.
Import NodesAAndSysStepF.SysStepF.
Import STRW_memsetAndRunDraw.RunDraw.
Export AsanW.KitCore.F_syscalls.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import Exc.
Open Scope bv_scope.

Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Local Ltac StoreFast.tlia ::= gdisp_t_core ltac:(idtac; StoreFast.sf_unhide) ltac:(tlia_body).
Local Ltac StoreFast.lia3 ::= gdisp ltac:(lia3_body).
Section CANSEC1. Context {rc : runConstT}.
End CANSEC1.

Section CANSEC1. Context {rc : runConstT}.









Definition got_ssp := 0xd0e60%Z.
Definition ssp_guard := Symbols.Asan.s___stack_chk_guard.



End CANSEC1.
End F_syscalls.

Module StdioFiles.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac ITree
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  F_stdio_writeAnd3More.F_syscalls MonadFAndAProto.MonadF.
Import StepFAndExecF.ExecF.
Import STRW_memsetAndRunDraw.RunDraw.
Export AsanW.KitCore.StdioFiles.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation RTP := 0x65bb38%Z (only parsing).
Section CANSEC1. Context {rc : runConstT}.

Definition file_cells (flags : word) (wend wpos wbase writefn buf bufsize fd : Z) (mode : word) (lbf : Z) (tail : list byte) : list cell :=
  [C4 flags; C4 z64; C8 z64; C8 z64; C8 (Z_to_bv 64 Symbols.Asan.s___stdio_close);
   C8 (Z_to_bv 64 wend); C8 (Z_to_bv 64 wpos); C8 z64; C8 (Z_to_bv 64 wbase); C8 z64;
   C8 (Z_to_bv 64 writefn); C8 (Z_to_bv 64 Symbols.Asan.s___stdio_seek); C8 (Z_to_bv 64 buf); C8 (Z_to_bv 64 bufsize);
   C8 z64; C8 z64; C4 (Z_to_bv 64 fd); C4 z64; C8 z64; C4 mode; C4 (Z_to_bv 64 0xffffffff); C4 (Z_to_bv 64 lbf); C4 z64;
   CB 80 tail].

End CANSEC1.
Notation RSTDOUT := Symbols.Asan.s___stdout_FILE (only parsing).
Notation RSTDOUT_BUF := Symbols.Asan.Sec.s_bss_p5a6f88 (only parsing).
Notation RSTDERR := Symbols.Asan.s___stderr_FILE (only parsing).
Notation RSTDERR_BUF := Symbols.Asan.Sec.s_bss_p5a6f80 (only parsing).
Notation F_STDOUT_WRITE := Symbols.Asan.s___stdout_write (only parsing).
Notation F_STDIO_WRITE := Symbols.Asan.s___stdio_write (only parsing).

Section CANSEC2. Context {rc : runConstT}.
Definition stdout_file (m : word -> option byte) (so : stdout_st) : Prop :=
  exists (flags mode : word) (tail bufbytes : list byte),
    rw_cells asegs m RSTDOUT
      (file_cells flags
         (if so_active so then RSTDOUT_BUF + 1024 else 0)%Z
         (if so_active so then RSTDOUT_BUF + zlength (so_buf so) else 0)%Z
         (if so_active so then RSTDOUT_BUF else 0)%Z
         (if so_first so then F_STDOUT_WRITE else F_STDIO_WRITE)
         RSTDOUT_BUF 1024 1 mode
         (if so_lbf_nl so then 10 else 0xffffffff)%Z tail)
    /\ Z.land (bv_unsigned flags) 72 = 0%Z
    /\ rw_cells asegs m RSTDOUT_BUF [CB 1024 bufbytes]
    /\ firstn (length (so_buf so)) bufbytes = to_bytes (so_buf so)
    /\ (zlength (so_buf so) <= 1024)%Z
    /\ (so_active so = false -> so_buf so = []).

Definition stderr_file (m : word -> option byte) : Prop :=
  exists (flags mode : word) (e wend : Z) (tail : list byte),
    rw_cells asegs m RSTDERR (file_cells flags wend e e F_STDIO_WRITE RSTDERR_BUF 0 2 mode 0xffffffff tail).

Definition ssp_cells (m : word -> option byte) (canary : word) : Prop :=
  rw_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells asegs m ssp_guard [C8 canary].

Section StdioExitStatement.
  Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).

  Definition stdio_exit_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (lo : Z) (guard : word) (m : word -> option byte) (s : St) : unit -> St -> machine_state -> Prop :=
    fun _ s' ms' => exists t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 so' m',
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - 160, bv_unsigned sp); (RSTDOUT, Symbols.Asan.s___stdout_used); (RSTDOUT_BUF,
        0x67c648)]%Z m m'
      /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ s' = set_so so' s
      /\ stdout_file m' so' /\ so_buf so' = []
      /\ stderr_file m'
      /\ rw_cells asegs m' got_ssp [C8 (Z_to_bv 64 ssp_guard)] /\ rw_cells asegs m' ssp_guard [C8 guard].

End StdioExitStatement.
End CANSEC2.
End StdioFiles.

Module AF_atexit.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.StackLayout
  LinuxProcessSemantics.LinuxProcessSem.State LinuxProcessSemantics.LinuxProcessSem.Specs
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Tac Arr
  MemAnd3More.Bytes
  ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep
  RegsEquivAnd2More.RegsEquiv InitMem.
Import SFW1_lemmasAnd2More.DrvAgree.
Import Shadow ITreeA NodesAAndSysStepF.SysStepF.
Import KitCore_general.ABase.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.ABase
  Stdio_kitAndRtCells.RtCells F_stdio_writeAnd3More.F_syscalls.
Import STRW_memsetAndRunDraw.RunDraw.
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
Definition AATEXIT : Z := 0xbc978.
Definition AFUNCS_ON_EXIT : Z := 0xbc8ac.
Definition AATX_CALL : Z := 0xbca3c.
Definition AAEF_GUARD : Z := 0x8ca9c.
Definition AAEF_INCB : Z := 0x60afd4.
Definition AATX : Z := 0x67bb88.
Definition AATX_N : Z := 544.
Definition ALIBC : Z := 0x67bdc8.
Definition ACOV_HOOK : Z := 0x7c0d4.
Definition ACOV_FLAG : Z := 0x16a820.

Definition atx_cells1 (m : amem) : Prop :=
     rw_cells asegs m AATX [C1 (Z_to_bv 8 0)]
  /\ rw_cells asegs m (AATX + 4) [C4 (Z_to_bv 64 0)]
  /\ rw_cells asegs m (AATX + 8) [C4 (Z_to_bv 64 1)]
  /\ rw_cells asegs m (AATX + 16) [C8 (Z_to_bv 64 (AATX + 24))]
  /\ rw_cells asegs m (AATX + 24) [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m (AATX + 32) [C8 (Z_to_bv 64 AATX_CALL)]
  /\ rw_cells asegs m (AATX + 288) [C8 (Z_to_bv 64 ACOV_HOOK)].

Definition atx_cells2 (m : amem) : Prop :=
     rw_cells asegs m AATX [C1 (Z_to_bv 8 0)]
  /\ rw_cells asegs m (AATX + 4) [C4 (Z_to_bv 64 0)]
  /\ rw_cells asegs m (AATX + 8) [C4 (Z_to_bv 64 2)]
  /\ rw_cells asegs m (AATX + 16) [C8 (Z_to_bv 64 (AATX + 24))]
  /\ rw_cells asegs m (AATX + 24) [C8 (Z_to_bv 64 0)]
  /\ rw_cells asegs m (AATX + 32) [C8 (Z_to_bv 64 AATX_CALL)]
  /\ rw_cells asegs m (AATX + 288) [C8 (Z_to_bv 64 ACOV_HOOK)]
  /\ rw_cells asegs m (AATX + 40) [C8 (Z_to_bv 64 AATX_CALL)]
  /\ rw_cells asegs m (AATX + 296) [C8 (Z_to_bv 64 AAEF_GUARD)].

Definition atx_cellsR (m : amem) : Prop := atx_cells2 m /\ rw_cells asegs m AAEF_INCB [C1 (Z_to_bv 8 0)].

Definition atx_exit (m : amem) : Prop := atx_cells1 m \/ atx_cellsR m.

Definition atx_addr (a : Z) : Prop := (AATX <= a < AATX + AATX_N) \/ (AAEF_INCB <= a < AAEF_INCB + 1).
Definition atx_addrA (a : Z) : Prop := AATX <= a < AATX + AATX_N.

Local Ltac tr AG HP H := eapply rw_cells_magree; [exact AG| exact H| intros a Ha; apply HP; cbn in Ha; lia].
Lemma atx_cells1_agree : forall (P : Z -> Prop) m m', magree asegs P m m' -> (forall a, atx_addrA a -> P a) -> atx_cells1 m -> atx_cells1 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP H. unfold atx_cells1, atx_addrA, AATX, AATX_N in *. destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7).
  split; [tr AG HP A1|]. split; [tr AG HP A2|]. split; [tr AG HP A3|]. split; [tr AG HP A4|]. split; [tr AG HP A5|]. split; [tr AG HP A6| tr AG HP A7].
Qed.
Lemma atx_cells2_agree : forall (P : Z -> Prop) m m', magree asegs P m m' -> (forall a, atx_addrA a -> P a) -> atx_cells2 m -> atx_cells2 m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP H. unfold atx_cells2, atx_addrA, AATX, AATX_N in *. destruct H as (A1 & A2 & A3 & A4 & A5 & A6 & A7 & A8 & A9).
  split; [tr AG HP A1|]. split; [tr AG HP A2|]. split; [tr AG HP A3|]. split; [tr AG HP A4|]. split; [tr AG HP A5|]. split; [tr AG HP A6|].
  split; [tr AG HP A7|]. split; [tr AG HP A8| tr AG HP A9].
Qed.
Lemma atx_cellsR_agree : forall (P : Z -> Prop) m m', magree asegs P m m' -> (forall a, atx_addr a -> P a) -> atx_cellsR m -> atx_cellsR m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP [H C]. split.
  - eapply atx_cells2_agree; [exact AG| | exact H]. intros a Ha. apply HP. left. exact Ha.
  - eapply rw_cells_magree; [exact AG| exact C| intros a Ha; apply HP; right; unfold AAEF_INCB in *; cbn in Ha; lia].
Qed.
Lemma atx_exit_agree : forall (P : Z -> Prop) m m', magree asegs P m m' -> (forall a, atx_addr a -> P a) -> atx_exit m -> atx_exit m'.
Proof using . ltac2:(PinC.pin_clear []).
  intros P m m' AG HP [H|H].
  - left. eapply atx_cells1_agree; [exact AG| | exact H]. intros a Ha. apply HP. left. exact Ha.
  - right. eapply atx_cellsR_agree; [exact AG| exact HP| exact H].
Qed.
Lemma atx_exit_munch : forall W m m', munch W m m' -> wmono asegs m m' -> (forall a, atx_addr a -> outside W a) -> atx_exit m -> atx_exit m'.
Proof using . ltac2:(PinC.pin_clear []). intros W m m' MU WM HW. apply (atx_exit_agree _ _ _ (magree_of_munch _ _ _ _ MU
  WM)). intros a Ha. cbn. apply HW. exact Ha. Qed.
Lemma atx_exit_of_cells1 : forall m, atx_cells1 m -> atx_exit m.  Proof using . ltac2:(PinC.pin_clear []). intros m H;
  left; exact H. Qed.
Lemma atx_exit_of_cellsR : forall m, atx_cellsR m -> atx_exit m.  Proof using . ltac2:(PinC.pin_clear []). intros m H;
  right; exact H. Qed.

Definition atx_cells1w (m : amem) : Prop :=
  atx_cells1 m /\ rw_cells asegs m (AATX + 40) [C8 (Z_to_bv 64 0)] /\ rw_cells asegs m (AATX + 296) [C8 (Z_to_bv 64 0)].

Definition atexitA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (AATX, AATX + AATX_N)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp)
    /\ atx_cells2 m'.

Definition atexit_guard_specA_stmt : Prop :=
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (cdt thr sec : byte) (tm1 w1 w2 : word),
    stk asegs m lo (bv_unsigned sp) ->
    atx_cells1 m ->
    rw_cells asegs m (AATX + 40) [C8 w1] -> rw_cells asegs m (AATX + 296) [C8 w2] ->
    rw_cells asegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    mem_inv asegs m ->
    a0 = Z_to_bv 64 AAEF_GUARD ->
    (lo <= bv_unsigned sp - 48)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG ->
    evtF asegs RNG (atexitA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AATEXIT) fc None m (seg_rom asegs)).

Definition funcs_on_exitA_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
    (lo : Z) (m : amem) : machine_state -> Prop :=
  fun ms' => exists (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : amem),
    ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (ret_pc ra) fc None m' (seg_rom asegs)
    /\ munch [(bv_unsigned sp - 48, bv_unsigned sp); (AATX, AATX + 24)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
    /\ stk asegs m' lo (bv_unsigned sp).

Definition funcs_on_exit_specA_stmt : Prop :=
  forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
         (F : bvmap 5 word) (fc : bv 32) (m : amem) (lo : Z) (cdt thr sec : byte) (tm1 : word),
    stk asegs m lo (bv_unsigned sp) ->
    atx_exit m ->
    rw_cells asegs m ALIBC [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1] ->
    rw_cells asegs m ACOV_FLAG [C1 (Z_to_bv 8 0)] ->
    mem_inv asegs m ->
    (lo <= bv_unsigned sp - 48)%Z -> (KHIGH <= lo)%Z ->
    rng RNG lo (bv_unsigned sp - lo) -> rng_aimg RNG ->
    evtF asegs RNG (funcs_on_exitA_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc lo m)
         (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
             F (Z_to_bv 64 AFUNCS_ON_EXIT) fc None m (seg_rom asegs)).
End CANSEC1.
End AF_atexit.

Module F_stdio_write.
Import Stdlib.ZArith.ZArith Stdlib.NArith.NArith Stdlib.Lists.List Stdlib.micromega.Lia Stdlib.Bool.Bool.
Import LinuxProcessSemantics.LinuxProcessSem.BvBase LinuxProcessSemantics.LinuxProcessSem.RiscvSemantics
  LinuxProcessSemantics.LinuxProcessSem.MemImageType LinuxProcessSemantics.LinuxProcessSem.State
  LinuxProcessSemantics.LinuxProcessSem.Run.
Import LinuxProcessSemantics.Riscv.Prelude LinuxProcessSemantics.Riscv.Instr LinuxProcessSemantics.Riscv.Decode
  LinuxProcessSemantics.Riscv.DecodeC LinuxProcessSemantics.Riscv.Sem LinuxProcessSemantics.Riscv.Fpu.
Import ITree OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Nodes
  OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib.Decode
    SysStepAndMonadX.SysStep.
Import Prelim StdioAnd5More.Monad StdioAnd5More.Stdio.
Import Stdio_pureAndMM_syscalls.Stdio_pure.
Import OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.AsanW.AImg
  F_stdio_writeAnd3More.F_syscalls F_stdio_writeAnd3More.StdioFiles Stdio_kitAndRtCells.Stdio_kit
  MonadFAndAProto.MonadF.
Import NodesAAndSysStepF.SysStepF.
Import STRW_memsetAndRunDraw.RunDraw.
Local Ltac zify_pre_extra ::= atop_facts.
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
Notation mem := (word -> option byte).

Section CANSEC1. Context {rc : runConstT}.
Lemma __stdio_write_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs 0xc1fa0
  (P3CodeAnd17More.StwPSharedCode.__stdio_write_items 0xd0e60 0xbcde8
    0xbc77c).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
Lemma __syscall_ret_code_A : OffsetPairAnd3More.CodeAt.code_ok asegs 0xbcde8
  (P9CodeAnd13More.SysPSharedCode.__syscall_ret_items 0xbc784).
Proof using . ltac2:(PinC.pin_clear [@F; @lo]). apply
  OffsetPairAnd3More.CodeAt.code_okb_sound. vm_compute. reflexivity. Qed.
End CANSEC1.

Local Ltac link_go t :=
  lazymatch goal with
  | |- forall _, _ => let x := fresh "x" in intro x;
      first [ let t' := constr:(t x) in link_go t' | let t' := constr:(t x) in link_go t' ]
  | |- _ => exact_no_check t
  end.
Local Ltac link_fill t :=
  lazymatch type of t with
  | forall _ : ?P, _ =>
      lazymatch P with
      | _ = true => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (?lo <= ?d /\ ?d + ?n <= ?hi)%Z => let F := fresh "F" in
          assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | (_ mod _ = _)%Z => let F := fresh "F" in assert (F : P) by (vm_compute; reflexivity); link_fill constr:(t F)
      | (_ + _ <= _)%Z => let F := fresh "F" in assert (F : P) by Stdlib.micromega.Lia.lia; link_fill constr:(t F)
      | OffsetPairAnd3More.CodeAt.code_at ?sg ?x (OffsetPairAnd3More.CodeAt.fill ?x ?l) => let F := fresh "F" in
          assert (F : P) by exact (proj1 (OffsetPairAnd3More.CodeAt.code_okb_sound sg x l ltac:(vm_compute;
            reflexivity)));
          link_fill constr:(t F)
      | runConstT => lazymatch goal with
          | |- forall _ : runConstT, _ => link_go t
          | _ => let r := lazymatch goal with H : runConstT |- _ => H end in link_fill constr:(t r)
          end
      | Type => lazymatch goal with
          | |- forall _ : Type, _ => link_go t
          | _ => let r := lazymatch goal with H : Type |- _ => H end in link_fill constr:(t r)
          end
      | _ => link_go t
      end
  | _ => link_go t
  end.


Section CANSEC1. Context {rc : runConstT}.
Definition STDIO_WRITE_DEPTH : Z := 112.







Section StdioWrite.
  Context {St : Type}.

  Definition stdio_write_post (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32)
      (Fp : Z) (flags : word) (B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
      (l : Z) (lo : Z) (canary : word) (m : mem) (st : St) : unit -> St -> machine_state -> Prop :=
    fun _ st' ms' => exists (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (m' : mem),
      ms' = MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (Z_to_bv 64 l) a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
               F (ret_pc ra) fc None m' (seg_rom asegs)
      /\ munch [(bv_unsigned sp - STDIO_WRITE_DEPTH, bv_unsigned sp); (Fp + 32, Fp + 64)] m m' /\ wmono asegs m m' /\ mem_inv asegs m'
      /\ stk asegs m' lo (bv_unsigned sp)
      /\ rw_cells asegs m' Fp (file_cells flags (B + bufsize) B B wfn B bufsize fd mode lbf tail)
      /\ ssp_cells m' canary
      /\ st' = st.

  Section Body.
    Variables (RNG : footprint) (ra sp gp tp s0i s1i s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 : word) (F : bvmap 5 word) (fc : bv 32).
    Variables (m : mem) (st : St) (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
              (buf s : list Z) (S lo : Z) (canary : word).
    Let POST := stdio_write_post ra sp gp tp s0i s1i s2i s3i s4i s5i s6i s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                                 (zlength s) lo canary m st.
    Hypothesis FD : fd = 1 \/ fd = 2.
    Hypothesis LO : lo <= bv_unsigned sp - STDIO_WRITE_DEPTH.
    Hypothesis GLO : GLOBALS_TOP <= lo.
    Hypothesis Fp0 : 0 <= Fp. Hypothesis FPLO : Fp + 232 <= lo.
    Hypothesis FSEP1 : Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp.
    Hypothesis FSEP2 : Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp.
    Hypothesis B0 : 0 <= B. Hypothesis BS0 : 0 <= bufsize. Hypothesis BUFLE : zlength buf <= bufsize. Hypothesis BShi : B + bufsize < 2^64.
    Hypothesis S0 : 0 <= S < 2^64. Hypothesis Shi : S + zlength s <= 2^64.
    Hypothesis SP47 : bv_unsigned sp < 2^47. Hypothesis B47 : B + bufsize <= 2^47. Hypothesis S47 : S + zlength s <= 2^47.
    Hypothesis SEPS : s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S)).
    Hypothesis SEPB : buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B)).
    Hypothesis FC0 : rw_cells asegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail).
    Hypothesis ST0 : stk asegs m lo (bv_unsigned sp).
    Hypothesis SSP0 : ssp_cells m canary.
    Hypothesis MI0 : mem_inv asegs m.
    Hypothesis BUFB : bytes_at asegs m B (to_bytes buf).
    Hypothesis SRC : bytes_at asegs m S (to_bytes s).
    Hypothesis RSTK : rng RNG lo (bv_unsigned sp - lo).
    Hypothesis RFP : rng RNG Fp 232.
    Hypothesis RB : rng RNG B (zlength buf).
    Hypothesis RS : rng RNG S (zlength s).
    Hypothesis RIMG : rng_aimg RNG.

    Definition frame (j0 : list byte) (w1 w2 w3 w4 : word) : list cell :=
      [CB 8 j0; C8 w1; C8 w2; C8 w3; C8 w4; C8 canary; C8 s6i; C8 s5i; C8 s4i; C8 s3i; C8 s2i; C8 s1i; C8 s0i; C8 ra].

  End Body.

  Lemma stdio_write_spec :
    forall RNG (ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
           (F : bvmap 5 word) (fc : bv 32) (m : mem) (st : St)
           (Fp : Z) (flags : word) (wend B bufsize wfn fd : Z) (mode : word) (lbf : Z) (tail : list byte)
           (buf s : list Z) (S lo : Z) (canary : word),
      rw_cells asegs m Fp (file_cells flags wend (B + zlength buf) B wfn B bufsize fd mode lbf tail) ->
      bytes_at asegs m B (to_bytes buf) ->
      bytes_at asegs m S (to_bytes s) ->
      a0 = Z_to_bv 64 Fp -> a1 = Z_to_bv 64 S -> a2 = Z_to_bv 64 (zlength s) ->
      (fd = 1 \/ fd = 2) ->
      stk asegs m lo (bv_unsigned sp) -> (lo <= bv_unsigned sp - STDIO_WRITE_DEPTH) -> (GLOBALS_TOP <= lo) ->
      ssp_cells m canary -> mem_inv asegs m ->
      (0 <= Fp) -> (Fp + 232 <= lo) ->
      (Fp + 232 <= got_ssp \/ got_ssp + 8 <= Fp) -> (Fp + 232 <= ssp_guard \/ ssp_guard + 8 <= Fp) ->
      (0 <= B) -> (0 <= bufsize) -> (zlength buf <= bufsize) -> (B + bufsize < 2^64) ->
      (0 <= S < 2^64) -> (S + zlength s <= 2^64) ->
      (s = [] \/ ((S + zlength s <= lo \/ bv_unsigned sp <= S) /\ (S + zlength s <= Fp + 32 \/ Fp + 64 <= S))) ->
      (buf = [] \/ ((B + zlength buf <= lo \/ bv_unsigned sp <= B) /\ (B + zlength buf <= Fp + 32 \/ Fp + 64 <= B))) ->
      rng RNG lo (bv_unsigned sp - lo) -> rng RNG Fp 232 -> rng RNG B (zlength buf) -> rng RNG S (zlength s) -> rng_aimg RNG ->
      (bv_unsigned sp < 2^47) -> (B + bufsize <= 2^47) -> (S + zlength s <= 2^47) ->
      implAM RNG (stdio_write (St:=St) fd buf s) st
            (stdio_write_post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc Fp flags B bufsize wfn fd mode lbf tail
                              (zlength s) lo canary m st)
            (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
                F (Z_to_bv 64 0xc1fa0) fc None m (seg_rom asegs)).
  Proof using St. ltac2:(PinC.pin_clear [@St; @F; @lo]).
  pose proof (@OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.zshared.StwPShared.stdio_write_spec _ asegs
    0xc1fa0
    0xbcde8
    0xbc77c 0xbc784 0xc1e54 0xc1f98 0xd0e60 0x67bb78 (proj1 __stdio_write_code_A) (proj2 __stdio_write_code_A) (proj1
    __syscall_ret_code_A) (proj2 __syscall_ret_code_A)) as LT.
  link_fill LT.
Qed.
End StdioWrite.
End CANSEC1.
End F_stdio_write.
