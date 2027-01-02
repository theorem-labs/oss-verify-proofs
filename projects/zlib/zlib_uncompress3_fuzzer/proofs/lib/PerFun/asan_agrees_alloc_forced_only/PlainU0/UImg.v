(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). Addresses of this build written as names of its symbol module, Symbols.Ubsan. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/checksum_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainU0/UImg.v, SHA-256
   eff2d6258fa140ba9e5d5d093eec68cc95847f8180a8f278b7f9acd638ee2a6c; addresses, sizes and names are this target's; names
   of files that are joined now. *)
(* Modified by Theorem Labs, 2026-12: lemmas, definitions and tactics that nothing uses left out. *)
(* Modified by Theorem Labs, 2026-12: made from
   projects/zlib/zlib_uncompress2_fuzzer/proofs/lib/asan_agrees_alloc_forced_only/PlainU0/UImg.v, SHA-256
   bd28c4dd69ca248acbefc025a51edc1e954c1ded9580245ba3bd0534262cfded; with the module paths of this target. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec MemAnd3More RegsEquivAnd2More.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState MemAnd3More.Mem
  RegsEquivAnd2More.Image.
Require OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.PImg.
From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Symbols.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Module U := OSSVerify.Proofs.zlib.zlib_uncompress3_fuzzer.lib.PerFun.asan_agrees_alloc_forced_only.PlainU0.PImg.

Definition usegs : list Segment := U.psegs.
Definition u_init_pc : N := U.p_init_pc.
Definition u_phdrs : PhdrInfo := U.p_phdrs.
Definition UREAD_STAGE : Z := U.PREAD_STAGE.

Lemma segments_reserved_ubsan :
  segments_reserved usegs =
  [(Z_to_bv 64 0x10000, Z_to_bv 64 0x4000); (Z_to_bv 64 0x14000, Z_to_bv 64 0xe000);
   (Z_to_bv 64 0x22000, Z_to_bv 64 0x1000); (Z_to_bv 64 0x23000, Z_to_bv 64 0x72000)].
Proof. exact U.segments_reserved_plain. Qed.
Lemma reserved_top_ubsan : reserved_top (segments_reserved usegs) = Symbols.Ubsan.Seg.top.
Proof. exact U.reserved_top_plain. Qed.
