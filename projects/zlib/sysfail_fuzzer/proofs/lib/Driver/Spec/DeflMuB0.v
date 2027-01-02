(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState DeflateLz.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DeflMuDefs.
Local Open Scope Z_scope.

Lemma mu0_bound : forall s : deflate_state,
  0 <= ds_pending s <= 65536 -> 0 <= ds_bi_valid s <= 16 -> 0 <= ds_lookahead s <= 65536 -> 0 <= ds_match_available s <= 1 ->
  0 <= ds_sym_next s <= 3 * 16383 -> (ds_level s = 0 -> 0 <= ds_strstart s - ds_block_start s <= 65536) ->
  ds_lit_bufsize s = 16384 -> 0 <= cs_avail_in (ds_strm s) < 2 ^ 32 ->
  mu_run s + 16 + 8 + 65536 <= 4 * cs_avail_in (ds_strm s) + cs_avail_in (ds_strm s) / 4095 + 860000.
Proof.
  intros s P B L M Y Z0 LB N.
  assert (BE : 0 <= mu_beta s <= cs_avail_in (ds_strm s) + 65536 + 1 + 16383 + 65536).
  { unfold mu_beta. destruct (Z.eqb_spec (ds_level s) 0) as [E|E].
    - specialize (Z0 E). Z.div_mod_to_equations. lia.
    - Z.div_mod_to_equations. lia. }
  unfold mu_run, mu_blocks. rewrite LB.
  set (b := mu_beta s) in *. set (n := cs_avail_in (ds_strm s)) in *.
  change (16384 - 2) with 16382. change (16384 - 1) with 16383. change (16384 * 4) with 65536.
  assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. rewrite P32 in N.
  Z.div_mod_to_equations. lia.
Qed.

Lemma mu0_fuel : forall n, 0 <= n < 2 ^ 32 -> (4 * n + n / 4095 + 860000 + 24) / 2 + 2 <= 2 * n + 1048576.
Proof.
  intros n N. assert (P32 : 2 ^ 32 = 4294967296) by reflexivity. rewrite P32 in N.
  Z.div_mod_to_equations. lia.
Qed.
