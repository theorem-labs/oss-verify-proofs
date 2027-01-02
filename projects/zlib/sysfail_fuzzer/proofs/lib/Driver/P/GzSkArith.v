(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
Open Scope Z_scope.

Lemma lxor_sign_cases : forall a, 0 <= a < 2^64 ->
  Z.lxor a (2^63) = (if a <? 2^63 then a + 2^63 else a - 2^63).
Proof.
  intros a Ha. rewrite (zb_lxor_sign a Ha).
  destruct (a <? 2^63) eqn:E.
  - apply Z.ltb_lt in E. apply Z.mod_small. lia.
  - apply Z.ltb_ge in E. rewrite <- (Z.mod_small (a - 2^63) (2^64)) by lia.
    replace (a + 2^63) with ((a - 2^63) + 1 * 2^64) by lia. apply Z.mod_add. lia.
Qed.

Lemma slt_s64 : forall a b, 0 <= a < 2^64 -> 0 <= b < 2^64 ->
  (Z.lxor a (2^63) <? Z.lxor b (2^63)) = (SysState.s64 a <? SysState.s64 b).
Proof.
  intros a b Ha Hb. rewrite (lxor_sign_cases a Ha), (lxor_sign_cases b Hb).
  unfold SysState.s64, SysState.m64. cbv zeta.
  rewrite (Z.mod_small a (2^64)) by lia. rewrite (Z.mod_small b (2^64)) by lia.
  destruct (Z.ltb_spec a (2^63)) as [Ea|Ea]; destruct (Z.ltb_spec b (2^63)) as [Eb|Eb];
    apply Bool.eq_iff_eq_true; rewrite !Z.ltb_lt; split; intro; lia.
Qed.
