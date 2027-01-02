(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells MState Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA ZtRepLawsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface ABase AciCellsStatSAU AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_hinsPfA LibRepA LibRepAP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_hookStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushReturnA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation inside b a := (ab3_addr b <= a < ab3_addr b + ab3_size b).

Local Lemma hook_outside a :
  LibRepA.ihdr_rangeA a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= a -> ~ A_hookStmt.hook_XA a.
Proof.
  unfold LibRepA.ihdr_rangeA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, A_hookStmt.hook_XA, PAEF_BLOCK. intuition lia.
Qed.

Section Caller.
Context {rc : runConstT}.
Variables F : actxA.
Variables la lbl : list (AsanCtrl.aptr * Z * Z).
Variable L : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
Variable R : ExecF.footprint.
Variable st : AsanCtrl.astate.
Variable m : word -> option byte.
Hypothesis heap : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI L R st (A_minvA.LBa F la lbl) m.

Local Lemma listed b : In b (la ++ lbl) -> In (to_ablock b) (A_minvA.LBa F la lbl).
Proof. intro member. apply A_minvA.In_LBa_l. apply in_or_app. now right. Qed.

Local Lemma lower b : In b (la ++ lbl) -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI <= ab3_addr b.
Proof.
  intro member. destruct (A_minvA.blkA_range AI L R st F la lbl m b heap
    (in_or_app _ _ _ (or_intror member))) as [bounds _]. exact (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ bounds)).
Qed.

Local Lemma distinct b other a :
  In b (A_minvA.lib_arenaA la) -> In other (A_minvA.scr_tailA la ++ lbl) ->
  inside b a -> ~ inside other a.
Proof.
  intros arena tail left right.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_nodup AI _ _ _ _ _ heap) as unique. unfold A_minvA.LBa in unique.
  apply NoDup_app_remove_r in unique. rewrite map_app in unique.
  apply LibRepAP.nodup_app_lA in unique. rewrite (A_minvA.lib_scr_tailA la) in unique at 1.
  rewrite <- app_assoc, map_app in unique.
  assert (different : to_ablock b <> to_ablock other).
  { intros eq. eapply (LibRepAP.nodup_app_disjA _ _ (to_ablock b) unique);
      [now apply in_map|rewrite eq; now apply in_map]. }
  assert (both : forall v, In v (A_minvA.lib_arenaA la ++ A_minvA.scr_tailA la ++ lbl) -> In v (la ++ lbl)).
  { intros v member. rewrite (A_minvA.lib_scr_tailA la), <- app_assoc. exact member. }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AI_blocks_disjoint AI _ _ _ _ _ _ _ heap
    (listed b (both b (in_or_app _ _ _ (or_introl arena))))
    (listed other (both other (in_or_app _ _ _ (or_intror tail)))) different) as apart.
  destruct b as [[p x] n], other as [[q y] k]. change (x+n <= y \/ y+k <= x) in apart.
  change (x <= a < x+n) in left. change (y <= a < y+k) in right. lia.
Qed.

Lemma output_payload d outp cap :
  scratch_okA m d la -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (Z_to_bv 64 outp)] ->
  0 <= outp < 2^64 -> cap <= 16384 ->
  exists b, In b (A_minvA.scr_tailA la) /\ forall a, outp <= a < outp+cap -> ab3_addr b+16 <= a < ab3_addr b + ab3_size b.
Proof.
  intros scratch output bounded capacity.
  destruct scratch as (_ & _ & _ & _ & prefix & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 &
    j1 & j2 & j3 & layout & _ & pointer & _).
  set (outblock := (p2,a2,16400)).
  assert (tail : In outblock (A_minvA.scr_tailA la)).
  { unfold A_minvA.scr_tailA. rewrite layout, length_app. cbn [length].
    replace (length prefix + 4 - 3)%nat with (S (length prefix)) by lia.
    rewrite skipn_app, skipn_all2 by lia. replace (S (length prefix) - length prefix)%nat with 1%nat by lia.
    cbn. tauto. }
  assert (out_in : In outblock (la ++ lbl)).
  { apply in_or_app; left. exact (A_minvA.In_scr_tailA outblock la tail). }
  destruct (A_minvA.blkA_range AI L R st F la lbl m outblock heap (in_or_app _ _ _ (or_intror out_in)))
    as [extent _]. destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ extent) as (_ & low & _ & high).
  change (0 <= a2) in low. change (a2+16400+8 <= 2^47) in high.
  pose proof (f_equal bv_unsigned (A_hinsPfA.rw_cells_C8_eqHA _ _ _ _ output pointer)) as value.
  rewrite !MState.unsigned_lit in value by lia.
  exists outblock. split; [exact tail|].
  intros a within. change (a2+16 <= a < a2+16400). lia.
Qed.

Lemma output_owner d outp cap :
  scratch_okA m d la -> rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (Z_to_bv 64 outp)] ->
  0 <= outp < 2^64 -> cap <= 16384 ->
  exists b, In b (A_minvA.scr_tailA la) /\ forall a, outp <= a < outp+cap -> inside b a.
Proof.
  intros scratch output address capacity.
  destruct (output_payload d outp cap scratch output address capacity) as (b & member & range).
  exists b;split;[exact member|intros a within;specialize (range a within);lia].
Qed.

Theorem from_driver d ps ha slot z ist pv sp outp cap hd' :
  LibRepFullA.librepFullAH ha m d ps la lbl ->
  (slot < 16)%nat -> DslState.h_p (nth slot (DState.d_h d) DslState.h_empty) = Some (DslZlibS.ZO_inf z ist) ->
  nth slot ps 0 = pv -> scratch_okA m d la ->
  rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (Z_to_bv 64 outp)] ->
  0 <= outp < 2^64 -> cap <= 16384 ->
  InflatePushReturnA.separated AI sp (ac_lb F ++ la) lbl (ac_fk F) (DState.d_blocks d) pv ist outp cap
    (InflatePushReturnA.caller_table (DState.d_t d) la ha (InflateState.is_head ist) hd').
Proof.
  intros (_ & [table slots] & _ & _ & streams & _) small selected word scratch output bounded capacity.
  destruct (output_owner d outp cap scratch output bounded capacity) as (outblock & tail & range).
  assert (out_in : In outblock (la ++ lbl)).
  { apply in_or_app; left. exact (A_minvA.In_scr_tailA outblock la tail). }
  intros a _ [covered _].
  assert (no_stream : ~ LibRepA.fp_strmA pv a).
  { intros used. eapply (streams slot a small); [right; now exists z,ist|now rewrite word|exact covered]. }
  assert (no_block : forall other, In other (A_minvA.scr_tailA la ++ lbl) -> In other (la ++ lbl) -> ~ inside other a).
  { intros other rest member touched.
    destruct (ZtRepLawsA.trepA_fp m (DState.d_t d) la ha a table covered) as [image|(b & arena & here)].
    - pose proof (lower other member). unfold LibRepA.ihdr_rangeA, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI in *. lia.
    - exact (distinct b other a arena rest here touched). }
  assert (client : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aclient_addr (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aci AI) (A_minvA.LBa F la lbl) (bv_unsigned sp) a /\ ~ A_hookStmt.hook_XA a).
  { destruct (ZtRepLawsA.trepA_fp m (DState.d_t d) la ha a table covered) as [image|(b & arena & here)].
    - split; [|apply hook_outside; now left]. right; left.
      destruct AciCellsStatSAU.cell_dslcSAU as (iv & member & lo & hi).
      exists iv. split.
      + rewrite AInstanceFSAU.AI_SA_aci. apply in_or_app; left.
        exact (AciLocaleSAU.drv_img_rangesL_incl iv member).
      + unfold A_DSLC_LO, A_DSLC_HI, LibRepA.ihdr_rangeA in *. lia.
    - assert (member : In b (la ++ lbl)) by (apply in_or_app; left; exact (A_minvA.In_lib_arenaA b la arena)).
      split.
      + right; right; left. exists (to_ablock b). split; [exact (listed b member)|].
        destruct b as [[p x] n]. exact here.
      + apply hook_outside; right. pose proof (lower b member). lia. }
  split; [rewrite <- app_assoc; exact (proj1 client)|]. split; [exact no_stream|]. split.
  - intros (id & b & _ & mapped & touched).
    pose proof (LibBlkMapA.bmapA_In _ _ _ _ mapped) as member.
    exact (no_block b (in_or_app _ _ _ (or_intror member)) (in_or_app _ _ _ (or_intror member)) touched).
  - split; [|exact (proj2 client)]. intros within.
    apply (no_block outblock (in_or_app _ _ _ (or_introl tail)) out_in).
    exact (range a within).
Qed.
End Caller.
