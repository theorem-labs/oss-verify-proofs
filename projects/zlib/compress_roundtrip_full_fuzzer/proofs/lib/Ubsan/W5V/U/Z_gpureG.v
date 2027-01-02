(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5V.U.Z_gpureG — plain G's pure size / layout helper lemmas for the UBSan deflate-arm G units (       
                ).  Statements AND proofs copied verbatim from live W5R/P / W5G/P (           ); model only.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5V.U.Z_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk ubsan_halts.Z.DeflateSafe
  ubsan_halts.Z.FillWinModel ubsan_halts.Z.RefDeflFastM.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

(* from W5R/P/Z_slow_fbAG.v *)
Lemma dsz_set_block_start : forall s v WS HS LB, dszG s WS HS LB -> dszG (set_block_start s v) WS HS LB.
Proof. intros s v WS HS LB (A & B & C). unfold dszG, set_block_start. cbn [ds_w_size ds_hash_size ds_lit_bufsize]. repeat split; assumption. Qed.

Lemma dsz_fp_tail : forall s n WS HS LB, dszG s WS HS LB -> dszG (fp_tail s n) WS HS LB.
Proof.
  intros s n WS HS LB (A & B & C). unfold fp_tail. cbv zeta. unfold dszG.
  destruct (ds_pending s - n =? 0); cbn [ds_w_size ds_hash_size ds_lit_bufsize set_strm set_pending_out set_pending]; repeat split; assumption.
Qed.

(* from W5R/P/Zg_fw_slideG.v *)
Lemma sh_p2 : forall A n, 0 <= n < 2 ^ 31 -> A + Z.shiftl n 1 + -2 = A + 2 * (n - 1).
Proof. intros A n Hn. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Lemma sh_zext2 : forall n, 0 <= n < 2 ^ 32 -> Z.shiftr (Z.shiftl n 32 mod 18446744073709551616) 31 = 2 * n.
Proof.
  intros n Hn. rewrite Z.shiftl_mul_pow2, Z.shiftr_div_pow2 by lia.
  change (2 ^ 32) with 4294967296 in *. change (2 ^ 31) with 2147483648.
  rewrite Z.mod_small by lia. Z.div_mod_to_equations. lia.
Qed.

(* from W5R/P/Zg_fw_slideG.v *)
Lemma sh_end2 : forall A n, 0 <= A -> A + 2 * n < 2 ^ 64 -> 1 <= n < 2 ^ 31 ->
  (A + Z.shiftl n 1) mod 18446744073709551616 - Z.shiftr (Z.shiftl (n + -1) 32 mod 18446744073709551616) 31 + -4 = A - 2.
Proof.
  intros A n HA HB Hn. rewrite sh_zext2 by lia. rewrite Z.shiftl_mul_pow2 by lia.
  change (2 ^ 64) with 18446744073709551616 in HB. change (2 ^ 1) with 2.
  rewrite Z.mod_small by lia. lia.
Qed.

(* from W5R/P/Zg_fw_slideG.v *)
Lemma sh_d2 : forall n, 1 <= n < 2 ^ 31 ->
  Z.shiftl n 1 mod 18446744073709551616 - Z.shiftr (Z.shiftl (n + -1) 32 mod 18446744073709551616) 31 = 2.
Proof.
  intros n Hn. rewrite sh_zext2 by lia. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  rewrite Z.mod_small by lia. lia.
Qed.
