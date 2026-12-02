(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Prelim ZApi ZApiC ZApiF.
From OSSVerify.Proofs.zlib.example_flush_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Deflate BoundArith ZApiInstF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma zinstF_sizes : Forall (fun n => 0 < n <= 65536)
  [ZApiF.zf_dstate zinstF; ZApiF.zf_dwin zinstF; ZApiF.zf_dprev zinstF; ZApiF.zf_dhead zinstF; ZApiF.zf_dpend zinstF;
   ZApiF.zf_isize zinstF; ZApiF.zf_wsize zinstF].
Proof.
  cbn [ZApiF.zf_dstate ZApiF.zf_dwin ZApiF.zf_dprev ZApiF.zf_dhead ZApiF.zf_dpend ZApiF.zf_isize ZApiF.zf_wsize zinstF].
  repeat constructor; lia.
Qed.

Lemma zinstF_bound : forall n, 1 <= n <= ZApiF.ZF_MAX -> n < ZApiF.zf_bound zinstF n <= 2 * ZApiF.ZF_MAX.
Proof.
  intros n Hn. cbn [ZApiF.zf_bound zinstF]. unfold ZApiF.ZF_MAX in *.
  unfold compressBound_m, sat_bound64. pose proof (cbound_range n ltac:(lia)) as R. unfold cbound in R.
  assert (A : Z.shiftr n 12 <= 256) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_le_upper_bound; lia).
  assert (B : Z.shiftr n 14 <= 64) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_le_upper_bound; lia).
  assert (C : Z.shiftr n 25 = 0) by (rewrite Z.shiftr_div_pow2 by lia; apply Z.div_small; lia).
  rewrite wrap64_id by lia.
  assert (S12 : 0 <= Z.shiftr n 12) by (apply Z.shiftr_nonneg; lia).
  assert (S14 : 0 <= Z.shiftr n 14) by (apply Z.shiftr_nonneg; lia).
  match goal with |- context [if ?a <? ?b then _ else _] => destruct (Z.ltb_spec a b) end; lia.
Qed.
