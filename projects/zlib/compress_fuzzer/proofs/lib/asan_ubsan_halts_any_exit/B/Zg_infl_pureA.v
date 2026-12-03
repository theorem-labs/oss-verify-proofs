(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Zg_infl_leave.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 25 of its 36 lines of code are new or changed and 134 lines of the source are left out. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac ImageA RzCPS NodesA SysStep Bytes Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Z_kit Z_dview Z_drep Z_irep Z_ikit.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Z_infl_defs Z_infl_defs2 Zg_infl_pure Zg_infl_leave.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg ZIface InflateState InflateArms Inflate.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import Shadow ZG_dview.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import Layout Z_iimgA Z_infl_defsA.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.A Require Import ZG_drep ZG_irep.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

#[local] Transparent Z_infl_defs.iout_bytes.

Lemma iout_prefix_bytesA : forall (m : mem) L rest0 c put, iout m L rest0 c put -> 0 <= put <= Z.of_nat (length rest0) ->
  bytes_at bsegs m (il_NO L) (av8 (ic_outbuf c) put).
Proof.
  intros m L rest0 c put H Hp. unfold iout in H.
  pose proof (u8arr_sub_bytes bsegs m _ _ 0 (Z.to_nat put) H) as HB.
  rewrite Nat2Z.inj_0, Z.add_0_r in HB. cbn [skipn] in HB.
  unfold Z_infl_defs.iout_bytes in HB. rewrite firstn_app, av8_length, Nat.sub_diag, firstn_O, app_nil_r, firstn_all2 in HB by (rewrite av8_length; lia).
  apply HB. rewrite length_app, av8_length, length_skipn. lia.
Qed.
#[local] Opaque Z_infl_defs.iout_bytes.

Lemma iout_slice_bytesA : forall (m : mem) L rest0 c put a k, iout m L rest0 c put -> 0 <= a -> 0 <= k -> a + k <= put -> put <= Z.of_nat (length rest0) ->
  bytes_at bsegs m (il_NO L + a) (map (Z_to_bv 8) (arr_slice (ic_outbuf c) a k)).
Proof.
  intros m L rest0 c put a k H Ha Hk Hak Hp.
  pose proof (iout_prefix_bytesA m L rest0 c put H ltac:(lia)) as HB.
  rewrite <- (Zg_infl_pure.av8_sub (ic_outbuf c) put a k) by lia.
  rewrite <- (firstn_skipn (Z.to_nat a) (av8 (ic_outbuf c) put)) in HB. apply bytes_at_app in HB. destruct HB as [_ HB].
  rewrite length_firstn, av8_length, Nat.min_l in HB by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn _ _)) in HB. apply bytes_at_app in HB. destruct HB as [HB _].
  replace (il_NO L + a) with (il_NO L + Z.of_nat (Z.to_nat a)) by lia. exact HB.
Qed.
