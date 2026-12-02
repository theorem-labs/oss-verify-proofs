(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Specs.
From LinuxProcessSemantics.Common Require Import WfInvariant.
From LinuxProcessSemantics.LinuxProcessSem.Checks Require Import Placement VmMapsDisjoint.
From LinuxProcessSemantics.LinuxProcessSem.Checks.Sys.Mm Require Import Mremap.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts Require Import BudgetTransfer.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Halts.Budget Require Import Checker Map.
Local Open Scope Z_scope.

Local Lemma next_limit m hi old on dst nn :
  set_model_limit hi (mremap_model_next m old on dst nn) =
  mremap_model_next (set_model_limit hi m) old on dst nn.
Proof. reflexivity. Qed.

Local Lemma final_above m hi old on dst nn :
  vm_limit (m_vmmaps m) <= hi -> mremap_final_budget_b m old on dst nn = true ->
  mremap_final_budget_b (set_model_limit hi m) old on dst nn = true.
Proof.
  intros Hlim H. unfold mremap_final_budget_b, vm_backing_within_limit in *.
  rewrite <- next_limit. apply Z.leb_le. apply Z.leb_le in H. exact (Z.le_trans _ _ _ H Hlim).
Qed.

Local Lemma fresh_limit m hi oz nz old on dst nn :
  WF m -> LZ_NZ m -> vm_limit (m_vmmaps m) <= hi ->
  bv_unsigned nn = nz -> 0 < nz -> nz mod page_size = 0 ->
  mremap_move_budget_b m old on nn = true ->
  mremap_fresh_b (set_model_limit hi m) oz nz old on dst nn = mremap_fresh_b m oz nz old on dst nn.
Proof.
  intros HW HNZ Hlim <- Hpos Hal Hgate. unfold mremap_fresh_b.
  cbv zeta.
  change (alloc_top (m_vmmaps (set_model_limit hi m))) with (alloc_top (m_vmmaps m)).
  change (vm_reserved (m_vmmaps (set_model_limit hi m))) with (vm_reserved (m_vmmaps m)).
  change (vm_maps (m_vmmaps (set_model_limit hi m))) with (vm_maps (m_vmmaps m)).
  lazymatch goal with |- (?geometry && _)%bool = _ => destruct geometry eqn:Hgeo end; [|reflexivity].
  repeat rewrite andb_true_iff in Hgeo.
  destruct Hgeo as ((((_ & Ad) & _) & Top) & Free).
  apply Z.eqb_eq in Ad. apply Z.leb_le in Top.
  pose proof (mremap_move_budget_admits_fresh_wf m old on dst nn HW HNZ Ad Hal Hpos Top Free Hgate) as H.
  rewrite H, (final_above _ _ _ _ _ _ Hlim H). reflexivity.
Qed.

Local Lemma task_bound : TASK_SIZE < two_pow_64.
Proof. vm_compute. reflexivity. Qed.

Local Opaque mremap_final_budget_b mremap_move_budget_b mremap_fresh_b.

Lemma mremap_check old old_size new_size flags eff m hi :
  WF m -> LZ_NZ m -> vm_limit (m_vmmaps m) <= hi ->
  mremap_budget_refused_b old old_size new_size flags m = false ->
  limit_check hi (check_mremap old old_size new_size flags eff m) =
    check_mremap old old_size new_size flags eff (set_model_limit hi m).
Proof.
  intros HW Hnz Hlim Hmark. unfold mremap_budget_refused_b in Hmark. unfold check_mremap.
  cbv beta iota zeta in Hmark |- *.
  destruct (negb (Z.eqb (bv_unsigned flags) MREMAP_MAYMOVE)); [reflexivity|].
  destruct (negb (Z.eqb (bv_unsigned old mod page_size) 0)); [apply budget_ret_only|].
  destruct (page_align_is0_b new_size) eqn:New; [apply budget_ret_only|].
  set (oz := page_round_up_Z (bv_unsigned old_size)) in *.
  set (nz := page_round_up_Z (bv_unsigned new_size)) in *.
  destruct (TASK_SIZE <? nz) eqn:Size; [reflexivity|].
  destruct (page_align_is0_b old_size); [reflexivity|].
  set (on := Z_to_bv 64 oz) in *. set (nn := Z_to_bv 64 nz) in *.
  change (mremap_source_b (m_vmmaps (set_model_limit hi m)) old on oz)
    with (mremap_source_b (m_vmmaps m) old on oz).
  change (mremap_backing_uniform_b (set_model_limit hi m) old on)
    with (mremap_backing_uniform_b m old on).
  destruct (negb (_ && _)); [reflexivity|].
  destruct (oz =? nz) eqn:Eq; [apply budget_ret_only|].
  destruct eff as [r [|w ws] zs us cs [|a ac]]; try reflexivity.
  destruct (errno_ret_in mremap_errnos r); [destruct zs, us, cs; reflexivity|].
  unfold mremap_inplace_grow_b.
  assert (Room : mremap_inplace_room_b (set_model_limit hi m) old on nn oz nz =
                 mremap_inplace_room_b m old on nn oz nz) by (unfold mremap_inplace_room_b; reflexivity).
  rewrite Room, placement_limit.
  destruct (nz <? oz) eqn:Shrink.
  - assert (Grow : (oz <? nz) = false) by (apply Z.ltb_ge; apply Z.ltb_lt in Shrink; lia).
    rewrite Grow. cbn [andb]. calc_limit.
  - assert (Grow : (oz <? nz) = true) by (apply Z.ltb_lt; apply Z.ltb_ge in Shrink; apply Z.eqb_neq in Eq; lia).
    assert (B : (nz <=? oz) = false) by (apply Z.leb_gt; now apply Z.ltb_lt in Grow).
    rewrite B in Hmark. rewrite Grow. cbn [andb].
    destruct (mremap_inplace_room_b m old on nn oz nz) eqn:R; cbn [negb andb].
    + apply negb_false_iff in Hmark. rewrite Hmark, (final_above _ _ _ _ _ _ Hlim Hmark). calc_limit.
    + apply negb_false_iff in Hmark.
      destruct (mremap_grant_len_ok _ New) as [Npos Nal]. fold nz in Npos, Nal.
      assert (NN : bv_unsigned nn = nz) by (apply u64; change (0 <= nz < two_pow_64); apply Z.ltb_ge in Size; split; [lia|exact (Z.le_lt_trans _ _ _ Size task_bound)]).
      rewrite (fresh_limit m hi oz nz old on r nn HW Hnz Hlim NN Npos Nal Hmark). calc_limit.
Qed.
