(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushCursorAccessA InflatePushReportEntryA QueryAccessA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Block := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.

Definition ready := @OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.InflatePushCursorAccessA.ready.
Arguments ready {rc} R m pv.

Theorem stream {rc:runConstT} F R d s m c slot ist z pv :
  MemInvAc LR HP AI F R d s m c -> (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_def z ist) ->
  nthN slot (pws c) 0=pv -> ready R m pv.
Proof.
  intros (la & lbl & err & _ & _ & _ & _ & _ & heap & (ha & _ & [_ reps] & _) & _) small selected pointer.
  specialize (reps (N.to_nat slot) ltac:(lia)).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.slot_repA in reps;rewrite <-!nthN_nth,selected,pointer in reps.
  destruct reps as (_ & _ & (blk & owned & base & high) & ds0 & _ & (S & p & gh & zs & _) & _).
  destruct zs as (_ & _ & _ & _ & _ & _ & _ & _ & _ & (ni & ai & no & ao & rs & wi & wn & wo & wa & _) &
    _ & _ & _ & _ & pos & aligned & _).
  assert (listed:In blk (ac_lb F++la++lbl)) by
    (apply in_or_app;right;apply in_or_app;left;apply Heap.In_lib_arenaA,LibRepAP.pay_arenaA_sub;exact owned).
  pose proof (proj1 (Heap.blkA_range AI _ _ _ _ _ _ _ _ heap listed)) as owner.
  assert (extent:Block.ablk pv (pv+112)) by (eapply Block.ablk_sub;[exact owner|lia|lia]).
  pose proof (Block.ablk_lin _ _ extent) as (_ & _ & _ & limit).
  pose proof (QueryAccessA.slice F R (psa_m s) m la lbl heap blk (Heap.In_LBa_l _ _ _ _ listed)) as slice.
  split;[exact extent|]. split;[exact aligned|]. split;[exact (proj1 (proj2 (proj2 (slice pv 112 ltac:(lia) ltac:(lia) ltac:(lia)))))|].
  split.
  - exists ni,ai,no,ao. change (rw_cells psegsAUS m (pv+0) [C8 ni]) in wi. rewrite Z.add_0_r in wi.
    exact (conj wi (conj wn (conj wo wa))).
  - intros k bound multiple. apply InflatePushReportEntryA.shadow_read;[lia|lia|Z.div_mod_to_equations;lia|].
    intros q n a b l;apply slice;lia.
Qed.
