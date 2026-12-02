(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcL0 GzDcV.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzFpKeepSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDescriptorSurviveAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Module Call:=GzCallAU.
Module DS:=GzipDescriptorSurviveAU.
Local Notation AI:=AInstanceFSAU.AI_SA.

Lemma keys bl lib b : lbl_relA bl lib -> (In b (map fst bl) <-> exists obj,bmapA bl lib b=Some obj).
Proof.
  revert lib;induction bl as [|[id [ptr n]] bl IH];intros [|k lib] rel;cbn in rel |- *;try contradiction.
  - split;[contradiction|intros [x impossible];discriminate].
  - destruct rel as (_ & _ & rest). specialize (IH _ rest).
    destruct (N.eqb_spec id b) as [->|different];[intuition eauto|].
    split;[intros [same|later];[contradiction|now apply IH]|intros mapped;right;now apply IH].
Qed.

Theorem extend {rc:RunConst.runConstT} L R st mf lb fk bl lib nb fresh oldtick newtick g z ist answer :
  AMalloc_iface.AHEAP AI L R st (Call.gz_blocksA lb (fresh++lib) fk) mf ->
  lbl_relA bl lib -> Call.gz_ids_okA bl oldtick -> lbl_relA nb fresh ->
  List.NoDup (map fst nb) -> (forall b,In b (map fst nb) -> oldtick<=Z.of_N b<newtick) -> oldtick<=newtick ->
  gz_in_heapA (bmapA bl lib) g (lb++lib) -> gz_strm g=GzInf z ist ->
  Permutation (map fst nb++LibInvD.inf_blks ist) (LibInvD.inf_blks (fst (fst answer))) ->
  let table:=bmapA (nb++bl) (fresh++lib) in
  Call.gz_ids_okA (nb++bl) newtick /\
  (forall b obj,bmapA bl lib b=Some obj -> table b=Some obj) /\
  gz_in_heapA table (GzDcL0.dg2c g answer) (fresh++lib).
Proof.
  intros hp rel [bounds unique] growth fresh_ids interval increasing owned stream allocated table.
  pose proof (lbl_relA_app _ _ _ _ growth rel) as paired.
  assert (past:forall id, In id (map fst bl) -> Z.of_N id<oldtick).
  { intros id found;apply in_map_iff in found as (item & <- & contained).
    rewrite Forall_forall in bounds;exact (bounds item contained). }
  assert (disjoint:forall id,In id (map fst nb) -> ~In id (map fst bl)) by
    (intros id recent old;pose proof (interval _ recent);pose proof (past _ old);lia).
  assert (unique_all:List.NoDup (map fst (nb++bl))).
  { rewrite map_app;apply GzDcV.nodup_app_intro;assumption. }
  assert (carry:forall id obj,bmapA bl lib id=Some obj -> table id=Some obj).
  { intros id obj assigned;unfold table;rewrite bmapA_app_new;[exact assigned|exact growth|].
    intros recent;apply (disjoint id recent),(keys _ _ _ rel);now exists obj. }
  split.
  - split;[|exact unique_all]. apply Forall_forall;intros [id pair] present;cbn.
    apply in_app_or in present as [new|old].
    + pose proof (interval id (in_map fst _ _ new));cbn in *;lia.
    + pose proof (past id (in_map fst _ _ old));cbn in *;lia.
  - split;[exact carry|].
    pose proof (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 owned)) as keys0.
    assert (original:forall b,In b (gz_blks g) -> In b (map fst bl)).
    { intros id old;destruct (proj1 (proj2 owned) _ old) as (obj & in_map0 & _).
      apply (keys _ _ _ rel);now exists obj. }
    split.
    + apply (proj2 (stdpp.base.NoDup_ListNoDup _)).
      eapply GzDcV.blks_dg2c_nodup;[exact stream|exact allocated|exact fresh_ids|exact keys0|].
      intros id new old;apply (disjoint _ new),(original _ old).
    + split.
      * intros id belongs.
        destruct (GzDcV.blks_dg2c_cases g answer z ist _ id stream allocated belongs) as [new|old].
        -- assert (all:In id (map fst (nb++bl))) by (rewrite map_app;apply in_or_app;now left).
           destruct (proj1 (keys _ _ _ paired) all) as (obj & mapped).
           exists obj;split;[exact mapped|exact (bmapA_In _ _ _ _ mapped)].
        -- destruct (proj1 (proj2 owned) _ old) as (obj & found & _).
           exists obj;split;[exact (carry _ _ found)|apply in_or_app;right;eapply bmapA_In;exact found].
      * intros i j x y _ _ found other same.
        pose proof (C.gzc_aheap_id_eqA AI _ _ _ _ _ x y hp (DS.listed _ _ _ _ (bmapA_In _ _ _ _ found))
          (DS.listed _ _ _ _ (bmapA_In _ _ _ _ other)) same) as equal. subst y.
        exact (GzFpKeepSAU.bmapA_inj _ _ i j x paired unique_all (DS.ptrs _ _ _ _ _ _ _ hp) found other).
Qed.
