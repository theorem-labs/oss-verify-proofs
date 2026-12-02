(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/P/Z_cbound.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface Deflate ZApiInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec Require Import ZApi ZHarness ZInst.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Zlib_iface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wq := (Z_to_bv 64).
Local Transparent the_zapi.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Theorem compressBound_proof : compressBound_stmt.
Proof.
  unfold compressBound_stmt. intros until n. intros Hn -> MI. unfold Z_COMPRESSBOUND, MallocRep.wz.
  do 11 zstep.
  apply evt_done. unfold compressBound_post. do 15 eexists. split; [reflexivity|].
  intros Hb. cbn [z_bound the_zapi zinst]. unfold compressBound_m, sat_bound64, MallocRep.wz.
  (* 1.4: sltu / neg / or answer -1 on a wrapped sum; under n < 2^30 the sum does not wrap *)
  assert (SB : n <= n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 < 18446744073709551616).
  { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
  change 18446744073709551615 with (Z.ones 64). rewrite !Z.land_ones by lia.
  rewrite (Z.mod_small (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13)) by (cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia).
  replace (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
  change (0 + - Z.b2z false) with 0. rewrite Z.mod_0_l by (cbn; lia). rewrite Z.lor_0_l.
  rewrite wrap64_id.
  2:{ rewrite !Z.shiftr_div_pow2 by lia. unfold ZH_MAX in Hb. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
  assert (S12 : 0 <= n ≫ 12) by (apply Z.shiftr_nonneg; lia).
  assert (S14 : 0 <= n ≫ 14) by (apply Z.shiftr_nonneg; lia).
  assert (S25 : 0 <= n ≫ 25) by (apply Z.shiftr_nonneg; lia).
  match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; [exfalso; lia | f_equal; lia].
Qed.
End WithCeiling0.
