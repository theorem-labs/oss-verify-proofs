(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: written for zlib/checksum_fuzzer on the frame of the cgif proof's library; 5 of its 29 lines of code, among them its imports, match lines of proofs/cgif/cgif_rgb_fuzzer/lib/YCfw.v up to module paths and module names, and the rest is new. *)
(* Modified by Theorem Labs, 2026-11: module names: it requires the files that the removed same-text copies and one-line re-export files stood for. *)
(* Modified by Theorem Labs, 2026-12: module names: Reusable.YL01 and 1 other module in place of removed files with the
   same code. *)
(** Allocator composition adapted from the pinned cgif YZ04 proof, using the
    separately rechecked zlib-specific routine certificates. *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YM05 YO0d. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import YH02. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YN03. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import YI5b YI5c. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YL01 YL0g YL0i. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import YL0s YN33 YN0i YN10 YN0x YN23. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YN2b YN25. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U.Reusable Require Import YN0w.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib Require Import ZTraceSpec. From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.U Require Import ZComplete CallocCert.
Section Allocator.
Context {rc : RunCeil}.
Let AMH : forall fx : FPState, @alloc_meta_hyp fx rc Cfg.AcfgMode src0_msyms :=
  fun fx => @src0_alloc_meta fx rc Cfg.AcfgMode.
Let ASH : forall fx : FPState, @alloc_slot_hyp fx rc Cfg.AcfgMode src0_msyms :=
  fun fx => @src0_alloc_slot fx rc Cfg.AcfgMode.
Let MSH : forall fx : FPState, @malloc_small_hyp fx rc Cfg.AcfgMode src0_msyms :=
  fun fx => @src0_malloc_small fx rc Cfg.AcfgMode (ASH fx).
Let NTA : forall fx : FPState, @YN0w.ntA_hyp fx rc Cfg.AcfgMode src0_msyms :=
  fun fx => @src0_ntA fx rc Cfg.AcfgMode.
Let CAL := fun fx => @src0_calloc_realizes fx rc.
Definition zlib_API : AllocAPI src0_msyms := src0_API AMH MSH NTA CAL.
Theorem zlib_allocator_extra : AllocExtra src0_msyms (aa_MR zlib_API).
Proof. apply MRx_AllocExtra. Qed.
End Allocator.
Definition zlib_checksum_contract : Prop := forall rc : RunCeil,
  @lib_contract_x_all Cfg.AcfgMode rc checksum_shape src0_msyms (@zlib_API rc)
    src0_sink_head src0_sink LIBPC RA_LIB EMPTY LIB_STACK.
Theorem runtime_contracts_from_checksum :
  zlib_checksum_contract -> zlib_runtime_contracts.
Proof.
  intros H rc. exists (@zlib_API rc). split.
  - apply zlib_allocator_extra.
  - apply H.
Qed.
