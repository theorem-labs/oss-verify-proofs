(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require GzLookAllocU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzDcV.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzFpKeepSAU GzMallocCalleeSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipDecompTableAU GzipDescriptorSurviveAU GzipLookInitCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module DS:=GzipDescriptorSurviveAU. Module Tbl:=GzipDecompTableAU.
Module M:=GzMallocCalleeSAU. Module Cells:=GzipLookInitCellsAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation table d lib:=(bmapA (d_blocks d) lib).

Theorem extend {rc:RunConst.runConstT} L R st mf lb fk (d d1 d2 done:dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lib lib1 lib2 mi mo g bi fi bo fo ist z i o nb fresh :
  let h:=Cells.state g bi fi bo fo (GzInf z ist) in let tab:=table done (fresh++lib2) in
  AMalloc_iface.AHEAP AI L R st (GzCallAU.gz_blocksA lb (fresh++lib2) fk) mf ->
  M.malloc_resA (gz_want g) d lib (Some (bi,fi)) i d1 lib1 mi ->
  M.malloc_resA (2*gz_want g) d1 lib1 (Some (bo,fo)) o d2 lib2 mo ->
  d_blocks done=nb++d_blocks d2 -> lbl_relA nb fresh -> lbl_relA (d_blocks d) lib ->
  List.NoDup (map fst (d_blocks done)) -> Permutation (map fst nb) (LibRepA.inf_blksA ist) ->
  gz_in_heapA (table d lib) g (lb++lib) -> gz_in g=None -> gz_out g=None -> gz_strm g=GzNoStrm ->
  (forall id obj,table d lib id=Some obj -> tab id=Some obj) /\
  blk_isA tab bi i (gz_want g) /\ blk_isA tab bo o (2*gz_want g) /\
  gz_in_heapA tab h (fresh++lib2).
Proof.
  intros h tab hp (_ & _ & _ & _ & ki & ji & -> & starti & sizei & -> & _)
    (_ & _ & _ & _ & ko & jo & -> & starto & sizeo & -> & _) blk pairs rel ids stream own ei eo es.
  set (old:=d_blocks d) in *. change (d_blocks done=nb++(bo,(fst (fst ko),2*gz_want g))::(bi,(fst (fst ki),gz_want g))::old) in blk.
  set (birow:=(bi,(fst (fst ki),gz_want g))). set (borow:=(bo,(fst (fst ko),2*gz_want g))).
  fold birow borow in blk.
  assert (rel2:lbl_relA (borow::birow::old) (ko::ki::lib)).
  { cbn [lbl_relA borow birow];repeat split;first [assumption|symmetry;assumption]. }
  pose proof (lbl_relA_app _ _ _ _ pairs rel2) as allrows. rewrite <-blk in allrows.
  rewrite blk,map_app in ids. cbn [map fst borow birow] in ids.
  assert (carry2:forall b obj,bmapA (borow::birow::old) (ko::ki::lib) b=Some obj -> tab b=Some obj).
  { intros b obj mapped;unfold tab;rewrite blk,bmapA_app_new;[exact mapped|exact pairs|].
    intros new. pose proof (proj2 (Tbl.keys _ _ b rel2) (ex_intro _ obj mapped)) as present.
    exact (GzDcV.nodup_app_neq _ _ b b ids new present eq_refl). }
  assert (tail:List.NoDup (bo::bi::map fst old)) by (eapply NoDup_app_remove_l;exact ids).
  apply NoDup_cons_iff in tail as [bout tail];apply NoDup_cons_iff in tail as [bin oldnd].
  assert (carry:forall id obj,bmapA old lib id=Some obj -> tab id=Some obj).
  { intros id obj hit;apply carry2. assert (present:In id (map fst old)) by (apply (Tbl.keys _ _ _ rel);now exists obj).
    cbn [bmapA borow birow]. destruct (N.eqb_spec bo id) as [->|_];[exfalso;apply bout;now right|].
    destruct (N.eqb_spec bi id) as [->|_];[contradiction|exact hit]. }
  assert (ipos:tab bi=Some ki).
  { apply carry2;cbn [bmapA borow birow]. destruct (N.eqb_spec bo bi) as [->|_];[exfalso;apply bout;now left|now rewrite N.eqb_refl]. }
  assert (opos:tab bo=Some ko) by (apply carry2;cbn [bmapA borow birow];now rewrite N.eqb_refl).
  split;[exact carry|]. split;[exists ki;exact (conj ipos (conj starti (Z.eq_le_incl _ _ (eq_sym sizei))))|]. split;[exists ko;exact (conj opos (conj starto (Z.eq_le_incl _ _ (eq_sym sizeo))))|].
  pose proof (GzLookAllocU.la_g1_perm g bi fi bo fo (GzInf z ist) ei eo es) as model.
  change (Permutation (gz_blks h) (gz_blks g++bi::bo::LibRepA.inf_blksA ist)) in model.
  assert (newkeys:Permutation (gz_blks h) (map fst nb++bo::bi::gz_blks g)).
  { eapply Permutation_trans;[exact model|]. eapply Permutation_trans;
      [exact (Permutation_app_comm (gz_blks g) (bi::bo::LibRepA.inf_blksA ist))|].
    replace (map fst nb++bo::bi::gz_blks g) with ((map fst nb++[bo;bi])++gz_blks g) by now rewrite <-app_assoc.
    apply Permutation_app_tail. change (Permutation ([bi;bo]++LibRepA.inf_blksA ist) (map fst nb++[bo;bi])).
    eapply Permutation_trans;[exact (Permutation_app_comm [bi;bo] (LibRepA.inf_blksA ist))|].
    apply Permutation_app;[exact (Permutation_sym stream)|apply perm_swap]. }
  assert (oldmember:forall b,In b (gz_blks g) -> In b (map fst old)).
  { intros b member;destruct (proj1 (proj2 own) _ member) as (k & hit & _);apply (Tbl.keys _ _ _ rel);now exists k. }
  split.
  - apply (proj2 (stdpp.base.NoDup_ListNoDup _));eapply Permutation_NoDup;[apply Permutation_sym;exact newkeys|].
    apply GzDcV.nodup_app_intro.
    + eapply NoDup_app_remove_r;exact ids.
    + constructor;[intros [eq|in_g];apply bout;[now left|right;apply oldmember;exact in_g]|].
      constructor;[intros in_g;apply bin,oldmember;exact in_g|exact (proj1 (stdpp.base.NoDup_ListNoDup _) (proj1 own))].
    + intros b new attached;refine (GzDcV.nodup_app_neq _ _ b b ids new _ eq_refl).
      destruct attached as [<-|[<-|before]];[now left|right;now left|right;right;apply oldmember;exact before].
  - split.
    + intros b inside. assert (present:=Permutation_in b newkeys inside).
      apply in_app_or in present as [new|[<-|[<-|before]]].
      * assert (all:In b (map fst (d_blocks done))) by (rewrite blk,map_app;apply in_or_app;now left).
        destruct (proj1 (Tbl.keys _ _ _ allrows) all) as (k & hit);exists k;split;[exact hit|eapply bmapA_In;exact hit].
      * exists ko;split;[exact opos|eapply bmapA_In;exact opos].
      * exists ki;split;[exact ipos|eapply bmapA_In;exact ipos].
      * destruct (proj1 (proj2 own) _ before) as (k & hit & oldin). exists k;split;[apply carry;exact hit|eapply bmapA_In;apply carry;exact hit].
    + intros x y k j _ _ xhit yhit same.
      pose proof (C.gzc_aheap_id_eqA AI _ _ _ _ _ k j hp (DS.listed _ _ _ _ (bmapA_In _ _ _ _ xhit))
        (DS.listed _ _ _ _ (bmapA_In _ _ _ _ yhit)) same) as equal;subst j.
      eapply GzFpKeepSAU.bmapA_inj;[exact allrows|rewrite blk,map_app;exact ids|eapply DS.ptrs;exact hp|exact xhit|exact yhit].
Qed.
