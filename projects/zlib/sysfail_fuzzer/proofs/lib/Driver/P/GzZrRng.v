(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzSkW4.
Open Scope Z_scope.

Lemma s64_id : forall x, -2^63 <= x < 2^63 -> SysState.s64 x = x.
Proof.
  intros x Hx. unfold SysState.s64, SysState.m64.
  destruct (Z_lt_le_dec x 0) as [Hn|Hp].
  - assert (E : x mod 2^64 = x + 2^64) by (symmetry; apply (Z.mod_unique x (2^64) (-1)); lia).
    rewrite E. destruct (Z.ltb_spec (x + 2^64) (2^63)); lia.
  - rewrite Z.mod_small by lia. destruct (Z.ltb_spec x (2^63)); lia.
Qed.

Lemma posbound_zupd : forall g k, gz_u32 (gz_have g) -> gz_posbound g -> 0 <= k <= gz_skip g ->
  gz_posbound (gz_set_skip (gz_skip g - k) (gz_set_pos (SysState.s64 (gz_pos g + k)) g)).
Proof.
  intros g k Hh [[H0 H1] H2] Hk. unfold gz_u32 in Hh. unfold GZ_OFF_MAX in H2.
  unfold gz_posbound. cbn [gz_set_skip gz_set_pos gz_skip gz_pos gz_have].
  rewrite s64_id by lia. unfold GZ_OFF_MAX. lia.
Qed.

Lemma ranges_zupd : forall g k, gz_ranges g -> 0 <= k <= gz_skip g ->
  gz_ranges (gz_set_skip (gz_skip g - k) (gz_set_pos (SysState.s64 (gz_pos g + k)) g)).
Proof.
  intros g k Hr Hk.
  pose proof (GzSkW4.s64_rng (gz_pos g + k)) as R.
  unfold gz_ranges in Hr |- *.
  destruct Hr as (H1 & H2 & H3 & H4 & H5 & H6 & H7 & H8 & H9 & H10 & H11 & H12 & H13 & H14 & H15 & H16 & H17 & H18 & H19
                  & H20 & H21 & Hb & Hpb).
  cbn [gz_set_skip gz_set_pos gz_have gz_pos gz_mode gz_fd gz_size gz_want gz_direct gz_junk gz_how gz_again gz_start
       gz_eof gz_past gz_level gz_strategy gz_reset gz_finish gz_skip gz_err gz_avail_in gz_avail_out].
  split; [exact H1|]. split; [unfold gz_s64; exact R|].
  do 15 (split; [assumption|]).
  split; [unfold gz_s64 in *; lia|].
  do 3 (split; [assumption|]).
  split; [exact Hb|].
  exact (posbound_zupd g k H1 Hpb Hk).
Qed.
