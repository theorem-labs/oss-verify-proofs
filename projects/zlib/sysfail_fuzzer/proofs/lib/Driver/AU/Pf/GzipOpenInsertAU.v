(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU Require ZtInvGzU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU RuntimeInsertionA PendingFrameA PendingLawsA A_hsiteS A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module LR := LibRepA.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation block := (AsanCtrl.aptr*Z*Z)%type.
#[local] Abbreviation table := (list (N*(AsanCtrl.aptr*Z))).
Definition entry g n := A_hsiteS.hput_eA K_GZ (ZO_gz g) n.
Definition slot g n p m ix HA LA := LR.slot_repA ZdRepA.srep_defA ZiRepA.srep_infA
  GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA GzRhinvCAU.gz_rhinvCA m ix HA LA p (entry g n).
Definition words (d:DS) ps p := forall j, (j<16)%nat -> h_p (nth j (d_h d) h_empty)<>None -> nth j ps 0<>p.
Definition view g n p nb m (d:DS) ps LA LBL := exists (NL tail:list block) (old:table) HA,
  LBL=NL++tail /\ LR.lbl_relA nb NL /\ d_blocks d=nb++old /\ LibRepFullA.librepFullAH HA m (sd_blocks d old) ps LA tail /\
  Permutation (map fst nb) (GzStateS.gz_blks g) /\ (forall b x, In b (map fst nb) -> In x old -> fst x<>b) /\
  slot g n p m (LR.bmapA nb NL) HA LA /\ words d ps p /\ ZtInvGzU.gz_mode_n g n.

Lemma remap g n p m ix ix' HA LA : slot g n p m ix HA LA ->
  (forall b, In b (GzStateS.gz_blks g) -> ix' b=ix b) -> slot g n p m ix' HA LA.
Proof.
  intros rep same. pose proof LibRepFullA.rep_lawsA_full as (df & inf & dm & im & _ & _ & _ & _ & _ & _ & gd & gi & gr & gdm & gim & grm & _).
  unfold slot in *. eapply LibRepAP.slot_repA_map;eassumption.
Qed.
Lemma keep g n p m mx ix HA LA : slot g n p m ix HA LA ->
  LR.keepsA m mx (LR.with_shadowA (LR.fp_blksA ix (GzStateS.gz_blks g))) -> slot g n p mx ix HA LA.
Proof.
  intros rep kept. pose proof LibRepFullA.rep_lawsA_full as (df & inf & dm & im & _ & _ & _ & _ & _ & _ & gd & gi & gr & gdm & gim & grm & _).
  unfold slot in *. eapply LibRepAP.slot_repA_frame;eassumption.
Qed.
Lemma clear g n p nb m d ps LA LBL i :
  view g n p nb m d ps LA LBL -> lib_payload (h_p (nthN i (d_h d) h_empty))=false ->
  view g n p nb m (hclr i d) (set_nthN i ps 0) LA LBL.
Proof.
  intros (NL & tail & old & HA & -> & rel & tab & lib & ids & fresh & rep & distinct & mode) nonlib.
  exists NL,tail,old,HA. split;[reflexivity|]. split;[exact rel|]. split;[exact tab|]. split.
  { pose proof (LR.ll_clearA _ _ (LibRepFullA.lib_lawsAH_full HA) m (sd_blocks d old) ps LA tail i lib nonlib) as cleared.
    unfold hclr in cleared |-*. destruct d;exact cleared. }
  split;[exact ids|]. split;[exact fresh|]. split;[exact rep|]. split;[|exact mode].
  intros j small occupied. assert (eq : d_h (hclr i d)=set_nth (N.to_nat i) (d_h d) h_empty) by (unfold hclr;rewrite <-set_nthN_set_nth;reflexivity).
  rewrite eq in occupied. rewrite set_nthN_set_nth. destruct (Nat.eq_dec j (N.to_nat i)) as [->|ne].
  - exfalso;apply occupied,PendingLawsA.cleared_slot.
  - rewrite nth_set_nth_other in occupied by exact ne. rewrite nth_set_nth_other by exact ne. exact (distinct j small occupied).
Qed.
Lemma file g n p nb m d ps LA LBL i : view g n p nb m d ps LA LBL -> (i<16)%N -> nthN i (d_h d) h_empty=h_empty ->
  LibRepFullA.librepFullA m (sd_h d (set_nthN i (d_h d) (entry g n))) (set_nthN i ps p) LA LBL.
Proof.
  intros (NL & tail & old & HA & -> & rel & tab & lib & ids & fresh & rep & distinct & mode) small empty.
  exists HA. rewrite nthN_nth in empty. rewrite !set_nthN_set_nth.
  rewrite <-(PendingLawsA.restore nb d old _ tab). eapply (LibRepAP.LU_REPLACE_A_ok _ _ _ _ _ _ _ LibRepFullA.rep_lawsA_full
    m m (sd_blocks d old) ps LA tail HA (N.to_nat i) (entry g n) p nb NL);try exact lib;try lia;try exact rel;try exact fresh.
  - cbn [sd_blocks d_h];rewrite empty. cbn [h_p LR.obj_blksA h_empty]. rewrite app_nil_r;exact ids.
  - intros a range region;split;[reflexivity|trivial].
  - eapply remap;[exact rep|]. intros b owned. apply PendingFrameA.bmapA_app_inA;[exact rel|eapply Permutation_in;[symmetry;exact ids|exact owned]].
  - intros [(z & st & eq)|(z & st & eq)];discriminate.
  - intros _ j smallj _ occupied;now apply distinct.
  - exact mode.
  - exact I.
Qed.
Section Insert.
Context {rc:runConstT}.
Lemma laws kit killD killI killG AI depth resv g n p nb : 0<p<2^64 ->
  (forall F d i victim,RuntimeInsertionA.kill_at kit killD killI killG LR.hpA AI depth resv (view g n p nb) victim F i d) ->
  RuntimeInsertionA.pend_lawsA kit killD killI killG LibRepFullA.librepFullA LR.hpA AI depth resv (view g n p nb) K_GZ (ZO_gz g) p n.
Proof.
  intros range kills;constructor.
  - exact range.
  - intros m mx d ps LA LBL (NL & tail & old & HA & -> & rel & tab & lib & ids & fresh & rep & distinct & mode) kept arena.
    exists NL,tail,old,HA. split;[reflexivity|]. split;[exact rel|]. split;[exact tab|]. split.
    + eapply (LR.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full HA));[exact lib| |exact arena].
      intros a ar loc. apply kept;[exact ar|]. destruct loc as [listed|[pay|[stat|(x & [listed|pay] & ->)]]].
      * left;destruct listed as (k & mem & loc);exists k;split;[apply in_or_app;now right|exact loc].
      * right;now left.
      * right;right;now left.
      * right;right;right;exists x;split;[|reflexivity]. left;destruct listed as (k & mem & loc);exists k;split;[apply in_or_app;now right|exact loc].
      * right;right;right;exists x;split;[now right|reflexivity].
    + split;[exact ids|]. split;[exact fresh|]. split;[|exact (conj distinct mode)]. eapply keep;[exact rep|].
      intros a ar loc. apply kept;[exact ar|]. destruct loc as [data|(x & data & ->)];apply LibRepAP.fp_blksA_in in data;
        destruct data as (k & mem & loc).
      * left;exists k;split;[apply in_or_app;now left|exact loc].
      * right;right;right;exists x;split;[|reflexivity];left;exists k;split;[apply in_or_app;now left|exact loc].
  - intros m d dx ps LA LBL (NL & tail & old & HA & -> & rel & tab & lib & ids & fresh & rep & distinct & mode) dh dt db da.
    exists NL,tail,old,HA. split;[reflexivity|]. split;[exact rel|]. split;[now rewrite db|]. split.
    + eapply (LR.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full HA));[exact lib|exact dh|exact dt|reflexivity|exact da].
    + split;[exact ids|]. split;[exact fresh|]. split;[exact rep|]. split;[unfold words in *;now rewrite dh|exact mode].
  - intros m d ps LA LBL e (NL & tail & old & HA & _ & _ & _ & lib & _) member.
    exact (LR.ll_kindsA _ _ (LibRepFullA.lib_lawsAH_full HA) m (sd_blocks d old) ps LA tail e lib member).
  - intros m d ps LA LBL i o (NL & tail & old & HA & _ & _ & _ & lib & _) idx obj kind.
    exact (LR.ll_zstrmA _ _ (LibRepFullA.lib_lawsAH_full HA) m (sd_blocks d old) ps LA tail i o lib idx obj kind).
  - apply clear.
  - exact kills.
  - apply file.
Qed.
End Insert.
