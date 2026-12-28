(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YI5c.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: ported from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/U/Reusable/YI5c.v for libdiginet/fuzz_transport; 7 image values moved to fuzz_transport's binaries by symbol and offset (provenance/evidence/kit-relocation/values.tsv); module path OSSVerify.Proofs.libdiginet.fuzz_transport.lib. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
(* Modified by Theorem Labs, 2026-12: module names: Reusable.YI16 and 1 other module in place of removed files with the same code; Reusable.YM05 and 4 other modules in place of removed files that only loaded them. *)
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YO0i YO0f YO0d.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YN03.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YH00 YH03 YH02.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YI16.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.U.Reusable Require Import YI06 YI14 YI5b.
From OSSVerify.Proofs.libdiginet.fuzz_transport.lib.Reusable Require Import YM05.
Unset Lia Cache. Unset Nia Cache.
Local Open Scope Z_scope.
(* fuzz_decode's statements and walks use no FILE sink (its harness states sink_none / closed_stdio_env), so it has
   none: sk_file = None, and no FILE function or string of the donor is named here. *)
#[global] Instance src0_sink : sink_syms := {|
sk_ofl_lock := src0_D_ofl_lock;
sk_threaded := src0_D_libc + 1;
sk_file := None;
sk_highs_addr := src0_D_const_HIGHS_0x8080808080808080;
sk_ones_addr := src0_D_const_ONES_0x0101010101010100
|}.
Lemma src0_env_addr_range : forall a, env_addr a -> 0x10000 <= a < 0x64000.
Proof.
intros a Ha. unfold env_addr in Ha.
cbv [sk_ofl_head sk_threaded sk_ofl_lock sk_file sk_highs_addr sk_ones_addr src0_sink src0_sink_head src0_D_ofl_head src0_D_ofl_lock src0_D_libc
src0_D_const_HIGHS_0x8080808080808080 src0_D_const_ONES_0x0101010101010100] in Ha. lia.
Qed.
Section b.
Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Lemma src0_sink_in_img : forall a, 0x23000 <= a < 0x64000 -> in_img src0_msyms a.
Proof. intros a Ha. apply (covered_sound src0_msyms 0x23000 0x41000); [vm_compute; reflexivity | lia]. Qed.
Lemma src0_sink_ro_img : forall a, 0x10000 <= a < 0x13000 -> in_img src0_msyms a.
Proof. intros a Ha. apply (covered_sound src0_msyms 0x10000 0x3000); [vm_compute; reflexivity | lia]. Qed.
Ltac src0_static_tac :=
unfold static_owned, errno_addr; cbn;
unfold src0_D_malloc_lock, src0_D_libc, src0_D_got_stack_chk_guard, src0_D_stack_chk_guard, src0_D_debruijn32, src0_D_size_classes,
src0_D_small_cnt_tab, src0_D_med_cnt_tab, src0_D_malloc_context, CTX_SIZE, src0_tp; repeat split; intros H; lia.
#[global] Instance src0_sink_laws : sink_laws src0_msyms.
Proof.
constructor.
- intros a Ha. unfold env_addr in Ha.
cbv [sk_ofl_head sk_threaded sk_ofl_lock sk_file sk_highs_addr sk_ones_addr src0_sink src0_sink_head src0_D_ofl_head src0_D_ofl_lock src0_D_libc
src0_D_const_HIGHS_0x8080808080808080 src0_D_const_ONES_0x0101010101010100] in Ha.
destruct Ha as [Ha | [Ha | [Ha | [Ha | [Ha | Ha]]]]].
+ split; [apply src0_sink_in_img; lia | src0_static_tac].
+ split; [apply src0_sink_in_img; lia | src0_static_tac].
+ split; [apply src0_sink_in_img; lia | src0_static_tac].
+ destruct Ha.
+ split; [apply src0_sink_ro_img; lia | src0_static_tac].
+ split; [apply src0_sink_ro_img; lia | src0_static_tac].
- intros a Ha. unfold errno_addr in Ha. cbn in Ha. unfold src0_tp in Ha.
split; [apply src0_sink_in_img; lia | src0_static_tac].
Qed.
End b.
