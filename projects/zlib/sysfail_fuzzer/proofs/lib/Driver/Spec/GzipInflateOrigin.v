(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface InflateState InflateArms Inflate InflateInv InflateInvW InflateInvC InflateInvApi InflateInvCall
  InflateInvLoop InflatePad InflatePadObliv InflatePadOblivLoop.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflatePadOblivFast.
Local Open Scope Z_scope.



Definition origin ni no wn total w :=
  exists prefix plain, w = spad prefix (wpad plain) /\ pinv (ni - 4) no wn total plain.

Lemma entry st zc prefix : UI st -> zcall_ok zc -> WCL st ->
  origin (zlength (zc_input zc) + 4) (zc_avail_out zc) (arr_len (is_window st))
    (zs_total_out (zc_strm zc)) (spad prefix (wpad (W1M st (icall_of_zcall zc)))).
Proof.
  intros state call window. eexists prefix, _. split; [reflexivity|].
  replace (zlength (zc_input zc) + 4 - 4) with (zlength (zc_input zc)) by lia.
  exact (ui_entry st zc state call window).
Qed.

Lemma plain_bounds ni no wn total plain :
  pinv ni no wn total plain -> InflatePadOblivFast.Pc (wpad plain).
Proof.
  intros (_ & ranges & _). unfold LRNGq in ranges.
  destruct ranges as (state & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & next & have & _ & _ & left & _).
  pose proof (srngq_len _ state) as length_ok.
  destruct plain as [s c r]. cbn [w_s w_r] in *.
  change (4 <= ir_next r + 4 /\ 0 <= ir_have r /\ 0 <= ir_left r /\ 0 <= is_length s).
  lia.
Qed.

Lemma cursor ni no wn total w : origin ni no wn total w -> 4 <= ir_next (w_r w).
Proof.
  intros (prefix & plain & -> & inv).
  exact (proj1 (plain_bounds _ _ _ _ _ inv)).
Qed.

Lemma fast_bounds ni no wn total w :
  pinv ni no wn total w -> ir_bits (w_r w) < 8 -> pinvc ni no wn total w.
Proof.
  intros inv bits. destruct inv as (lengths & ranges & state & extra & _ & checksum & window).
  pose proof ranges as bounds. unfold LRNGq in bounds.
  destruct bounds as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & next & _).
  assert (count : bcnt w) by (unfold bcnt; lia).
  exact (conj lengths (conj ranges (conj state (conj extra (conj count (conj checksum window)))))).
Qed.

Lemma advance iv flush ni no wn total w w' tag :
  origin ni no wn total w -> dispatch iv flush w = ARun tag w' ->
  origin ni no wn total w'.
Proof.
  intros (prefix & plain & -> & inv) step.
  rewrite (InflatePadOblivFast.dispatch_spad prefix iv flush _ (plain_bounds _ _ _ _ _ inv)) in step.
  pose proof (sim_dispatch iv flush plain) as sim.
  destruct (dispatch iv flush (wpad plain)) as [a next|next|rc next]; cbn [fres] in step; try discriminate.
  injection step as _ <-.
  pose proof inv as ((input_limit & output_limit) & _).
  pose proof (proj2 (dispatch_ok iv flush (ni - 4) no wn total input_limit output_limit plain inv)) as ok.
  destruct (dispatch iv flush plain) as [b next0|next0|rc next0]; cbn [ares_R] in sim; try contradiction.
  destruct sim as [_ ->]. exists prefix, next0. exact (conj eq_refl (proj1 ok)).
Qed.
