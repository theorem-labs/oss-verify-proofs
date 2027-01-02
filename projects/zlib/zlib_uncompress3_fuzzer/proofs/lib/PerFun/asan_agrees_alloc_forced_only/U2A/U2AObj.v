(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AObj.v, SHA-256
   600f3a6f4d000db8776f568bdcab70e85b6553e0eea89b97e34a69509de9ac23; loads name the new library's files; tactic settings
   that came from other files are Local lines; names of files that are joined now; comments added or reworded. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out; loads and names of
   other files brought up to date. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/U2A/U2AObj.v, SHA-256
   916e61a50002b415f7f734b923cbef6757b442c4b91f032ca858ac7c90e80302; with the module paths and addresses of this target.
   *)
(* istate_cells is the zlib 1.4 inflate_state head, 168 bytes; reqwrap = 5 and reqbits = 15 as constants, the two holes = 0 (1.4 inflateInit2_ zeroes the state). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require Import
  LiaTuning.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec.
Import MachineSteps_MStateAndPropExec.PropExec.
Import MachineSteps_MStateAndPropExec.MState.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require MemAnd3More
  Cells.
Import MemAnd3More.Mem Cells.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineStepsAndNumberGoals.
Import MachineStepsAndNumberGoals.ZBridge.
Import MachineStepsAndNumberGoals.Step.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  RegsEquivAnd2More
  Arr.
Import RegsEquivAnd2More.Frame Arr MemAnd3More.Bytes.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.LibA Require StepFAndExecF
  Shadow.
Import StepFAndExecF.ExecF Shadow.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.zspec.zmodel Require ZIface
  InflateState InflateInvTabAndInflateInv.
Import ZIface InflateState InflateInvTabAndInflateInv.InflateInv.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.IK Require Import IDefs.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.U2A Require U2AArrAnd3More.
Import U2AArrAnd3More.U2AArr.
(* the settings that this file had from the files that it loads *)
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require LiaTuning
  ZifyLit.
Local Ltac Zify.zify_internal_to_euclidean_division_equations ::= LiaTuning.zify_fast_euclid.
Local Ltac Zify.zify_pre_hook ::= ZifyLit.zify_lit_hook.
Local Ltac PreOmega.Z.euclidean_division_equations_cleanup ::= LiaTuning.zify_cheap_cleanup.
Local Ltac Lia.lia ::= LiaTuning.lia_tuned.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_HARNESS : Z := 0x8cb14.
Definition A_UNCOMPRESS2 : Z := 0x8ce40.   (* 1.4: uncompress2_z *)
Definition A_INFLATEINIT : Z := 0x8de60.
Definition A_INFLATE : Z := 0x8de70.
Definition A_UPDATEWINDOW : Z := 0x939d8.
Definition A_INFLATEEND : Z := 0x93e78.
Definition A_ZCALLOC : Z := 0x94084.
Definition A_ZCFREE : Z := 0x94094.
Definition A_ADLER32 : Z := 0x95bf0.
Definition A_ITABLE : Z := 0x95bfc.
Definition A_IFAST : Z := 0x96af4.
Definition A_OUTBUF : Z := 0x60b000.

Definition strm_cells (next_in avail_in total_in next_out avail_out total_out msg state zalloc zfree opaque data_type adler reserved : word)
    (p1 p2 p3 : word) : list cell :=
  [C8 next_in; C4 avail_in; C4 p1; C8 total_in; C8 next_out; C4 avail_out; C4 p2; C8 total_out; C8 msg; C8 state;
   C8 zalloc; C8 zfree; C8 opaque; C4 data_type; C4 p3; C8 adler; C8 reserved].

Definition istate_cells (strm mode last wrap havedict flags dmax check total head wbits wsize whave wnext window hold bits
    length offset extra lencode distcode lenbits distbits ncode nlen ndist have next : word) : list cell :=
  [C8 strm; C4 mode; C4 last; C4 wrap; C4 (Z_to_bv 64 5); C4 havedict; C4 flags; C4 dmax; C4 (Z_to_bv 64 0); C8 check; C8 total; C8 head; C4 (Z_to_bv 64 15); C4 wbits; C4 wsize;
   C4 whave; C4 wnext; C4 (Z_to_bv 64 0); C8 window; C8 hold; C4 bits; C4 length; C4 offset; C4 extra; C8 lencode; C8 distcode;
   C4 lenbits; C4 distbits; C4 ncode; C4 nlen; C4 ndist; C4 have; C8 next].

Definition itail_cells (sane back was pad : word) : list cell := [C4 sane; C4 back; C4 was; C4 pad].

Lemma strm_cells_size : forall a b c d e f g h i j k l m n p1 p2 p3,
  cells_size (strm_cells a b c d e f g h i j k l m n p1 p2 p3) = 112%nat.
Proof. reflexivity. Qed.
Lemma istate_cells_size : forall a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29,
  cells_size (istate_cells a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20 a21 a22 a23 a24 a25 a26 a27 a28 a29) = 168%nat.
Proof. reflexivity. Qed.

Definition icx_of (S D n OB osz Wd cin0 cout0 W0 : Z) : ictx :=
  ICX 0 S D n OB osz Wd cin0 cout0 W0 (fun _ => 0) 0.
