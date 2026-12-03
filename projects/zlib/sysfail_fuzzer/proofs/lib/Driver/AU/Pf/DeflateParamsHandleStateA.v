(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateParamsSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmHsetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateTune_siteSA_proof_slot.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
Local Open Scope Z_scope.

Lemma state {rc:runConstT} F R d s m c LA LBL er idx z ds n z' ds' :
  A_minvA.MemInvAo LR HP AI F R d s m c LA LBL er -> dinv d -> DeflateParamsSlotAU.held04 d idx z ds n ->
  let next := DeflateParamsSlotAU.hsd04 idx z' ds' n d in
  vm_rel HP (ac_pay F) (ac_cfg F) next c /\ vm_wf next /\
  (forall i g, (i<16)%N -> h_p (nthN i (d_h next) h_empty)=Some (ZO_gz g) ->
    GzBoundS.gz_runU (d_steps next) g).
Proof.
  intros opened invariant [small slot] next.
  pose proof opened as (_ & relation & wf & _).
  assert (index : (N.to_nat idx < length (d_h d))%nat) by (rewrite (vw_h_len _ wf);lia).
  split.
  - unfold next,DeflateParamsSlotAU.hsd04. apply deflateTune_siteSA_proof_slot.vm_rel_sd_hS; [exact relation|].
    rewrite KitFacts.set_nthN_set_nth. eapply deflateTune_siteSA_proof_slot.hs_rel_set_hpS.
    + unfold vm_rel in relation. repeat first [exact (proj1 relation) | apply proj2 in relation].
    + exact index.
    + rewrite <-KitFacts.nthN_nth. exact slot.
    + reflexivity.
    + reflexivity.
    + intros pv positive _. exact positive.
  - split.
    + apply di_wf, deflateTune_siteSA_proof_slot.dinv_def_keepS; [exact invariant|].
      pose proof (vw_h _ wf) as values.
      apply Forall_forall with (x:=nth (N.to_nat idx) (d_h d) h_empty) in values; [|apply nth_In;exact index].
      rewrite <-KitFacts.nthN_nth,slot in values. exact (proj2 values).
    + intros i g bounded hit. unfold next,DeflateParamsSlotAU.hsd04 in hit. cbn [sd_h d_h] in hit.
      destruct (N.eq_dec i idx) as [->|other].
      * rewrite ArmHsetSA.nthN_setHS_same in hit by exact index. discriminate.
      * rewrite ArmHsetSA.nthN_setHS_other in hit by exact other.
        change (GzBoundS.gz_runU (d_steps d) g).
        unfold A_minvA.MemInvAo in opened.
        repeat first [exact (opened i g bounded hit) | exact (proj1 opened i g bounded hit) | apply proj2 in opened].
Qed.
