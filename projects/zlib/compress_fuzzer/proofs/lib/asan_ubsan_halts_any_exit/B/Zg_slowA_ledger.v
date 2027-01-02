(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/bzip2/bzip2_compress_target/proofs/lib/K/A/RT_drain_led.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and module names changed; 26 of its 41 lines of code are new or changed and 905 lines of the source are left out. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.B Require Import RT_iface Zlib_iface Z_defl_iface Z_trees_iface Zg_defl_ifaceA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.

Definition ledger_okg (B k sn : Z) (f : nat) : Prop := 0 <= k /\ k + 3 * ((Z.max 0 (Z.min sn 49149) + 3 * Z.of_nat f) / 49149) + 3 <= B.

Lemma ledgerg_init : forall la ai sn f, Z.of_nat f <= la + ai + 1 -> ledger_okg (za_slow_costg la ai) 0 sn f.
Proof.
  intros la ai sn f Hf. unfold ledger_okg, za_slow_costg. split; [lia|].
  assert (D : (Z.max 0 (Z.min sn 49149) + 3 * Z.of_nat f) / 49149 <= (49152 + 3 * (la + ai)) / 49149) by (apply Z.div_le_mono; lia).
  lia.
Qed.

Lemma ledgerg_noflush : forall B k sn sn' f, ledger_okg B k sn (S f) -> sn' <= Z.max sn (Z.max 0 (Z.min sn 49149) + 3) -> ledger_okg B k sn' f.
Proof.
  intros B k sn sn' f (K0 & BB) R. unfold ledger_okg in *. split; [lia|].
  assert (D : (Z.max 0 (Z.min sn' 49149) + 3 * Z.of_nat f) / 49149 <= (Z.max 0 (Z.min sn 49149) + 3 * Z.of_nat (S f)) / 49149) by (apply Z.div_le_mono; lia).
  lia.
Qed.

Lemma ledgerg_flush : forall B k sn f, ledger_okg B k sn (S f) -> sn + 3 = 49149 ->
  ZA_TRFB_COST <= B - k - 3 /\ ledger_okg B (k + ZA_TRFB_COST) 0 f.
Proof.
  intros B k sn f (K0 & BB) E. unfold ledger_okg, ZA_TRFB_COST in *.
  assert (D : (Z.max 0 (Z.min sn 49149) + 3 * Z.of_nat (S f)) / 49149 = 1 + (Z.max 0 0 + 3 * Z.of_nat f) / 49149).
  { replace (Z.max 0 (Z.min sn 49149) + 3 * Z.of_nat (S f)) with (1 * 49149 + 3 * Z.of_nat f) by lia. rewrite Z.div_add_l by lia. replace (Z.max 0 0) with 0 by lia. lia. }
  rewrite D in BB. split; [| split; [lia|]]; lia.
Qed.

Lemma ledgerg_site : forall B k sn f, ledger_okg B k sn f -> ZA_TRFB_COST <= B - k.
Proof.
  intros B k sn f (K0 & BB). unfold ZA_TRFB_COST.
  assert (D : 0 <= (Z.max 0 (Z.min sn 49149) + 3 * Z.of_nat f) / 49149) by (apply Z.div_pos; lia). lia.
Qed.

Lemma ledgerg_k : forall B k sn f, ledger_okg B k sn f -> k <= B.
Proof. intros B k sn f (K0 & BB). pose proof (Z.div_pos (Z.max 0 (Z.min sn 49149) + 3 * Z.of_nat f) 49149 ltac:(lia) ltac:(lia)). lia. Qed.

Lemma ledgerg_credit : forall (RT : RT_iface.rt_sig) (Σ0 Σc : RT_iface.rts RT) B k, za_same RT Σ0 Σc k -> B <= rt_credit RT Σ0 ->
  ZA_TRFB_COST <= B - k -> ZA_TRFB_COST <= rt_credit RT Σc.
Proof. intros RT Σ0 Σc B k (_ & _ & _ & CR) H0 H1. lia. Qed.

Lemma ledgerg_init_d : forall d sn, (lz_fuel d <> 0)%nat -> ledger_okg (ZA_SLOW_COSTG d) 0 sn (lz_fuel d).
Proof.
  intros d sn Hf. unfold ZA_SLOW_COSTG. apply ledgerg_init. unfold lz_fuel in *. lia.
Qed.
