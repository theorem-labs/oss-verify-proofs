(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-12: lia's entry points first run ZArithSel's hypothesis selection (Local redefinitions
   after its Requires). Addresses of this build written as names of its symbol module, Symbols.Ubsan. *)
(* Modified by Theorem Labs, 2026-12: the Require and Import lines name the merged files that hold the modules it loads;
   lines that got too long are broken. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require
  MachineSteps_MStateAndPropExec Mem Image.
Import MachineSteps_MStateAndPropExec.PropExec MachineSteps_MStateAndPropExec.MState Mem Image.
Require OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.
From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Symbols.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

From OSSVerify.Proofs.zlib.checksum_fuzzer.lib Require Import ZArithSel.
Local Ltac Lia.lia ::= gdisp ltac:(lia_tuned).
Module U := OSSVerify.Proofs.zlib.checksum_fuzzer.lib.asan_agrees_alloc_forced_only.PlainU0.PImg.

Definition usegs : list Segment := U.psegs.
Definition u_init_pc : N := U.p_init_pc.
Definition u_phdrs : PhdrInfo := U.p_phdrs.
Definition ubsan_reserved : list (Z * Z) := U.plain_reserved.
Definition UREAD_STAGE : Z := U.PREAD_STAGE.

Lemma reservedZ_ubsan : reservedZ usegs = ubsan_reserved.
Proof. exact U.reservedZ_plain. Qed.
Lemma segments_reserved_ubsan :
  segments_reserved usegs =
  [(Z_to_bv 64 0x10000, Z_to_bv 64 0x3000); (Z_to_bv 64 0x13000, Z_to_bv 64 0xb000);
   (Z_to_bv 64 0x1e000, Z_to_bv 64 0x1000); (Z_to_bv 64 0x1f000, Z_to_bv 64 0x32000)].
Proof. exact U.segments_reserved_plain. Qed.
Lemma reserved_top_ubsan : reserved_top (segments_reserved usegs) = Symbols.Ubsan.Seg.top.
Proof. exact U.reserved_top_plain. Qed.
