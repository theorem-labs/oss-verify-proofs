(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Step Cells Arr RunConst Mem InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg AddrAUS GzCallAU GzRepsCAU GzDeflInitCallSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA GzInHeapSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzDinitBrZcA2.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).

Lemma allocation (d d' : DS) nb :
  d_blocks d' = nb ++ d_blocks d -> d_alloc_n d <= d_alloc_n d' ->
  (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') ->
  List.NoDup (map fst nb) -> GzCallAU.gz_ids_okA (d_blocks d) (d_alloc_n d) ->
  GzCallAU.gz_ids_okA (d_blocks d') (d_alloc_n d') /\
  (forall x e, ZHooksD.blk_lookup x (d_blocks d) = Some e -> ZHooksD.blk_lookup x (d_blocks d') = Some e).
Proof.
  intros blocks monotone bounds distinct [older old_ids]. unfold GzCallAU.gz_ids_okA. rewrite blocks, map_app.
  assert (disjoint : forall b, In b (map fst nb) -> ~ In b (map fst (d_blocks d))).
  { intros b fresh old. apply in_map_iff in old as (v & <- & old). specialize (bounds _ fresh).
    rewrite Forall_forall in older. specialize (older _ old); lia. }
  split.
  - split.
    + apply Forall_app; split; rewrite Forall_forall in *; intros v member.
      * pose proof (bounds (fst v) (in_map fst nb v member)). lia.
      * specialize (older _ member). lia.
    + exact (@GzDinitBrZcA2.nodup_app_disjA N (map fst nb) (map fst (d_blocks d)) distinct old_ids disjoint).
  - intros x e lookup. rewrite GzDinitBrZcA2.blk_lookup_app_rA; [exact lookup|].
    intros fresh. apply (disjoint x fresh). eapply GzDinitBrZcA2.blk_lookup_in_mapA; exact lookup.
Qed.

Section Result.
  Context {rc : runConstT}.
  Lemma windows m pv : 0 < pv -> AddrAUS.img_hi <= pv -> wr_at DAUSImg.psegsAUS m pv 112 ->
    exists j k, rw_cells DAUSImg.psegsAUS m (pv+16) [CB 8 j] /\ rw_cells DAUSImg.psegsAUS m (pv+40) [CB 72 k].
  Proof.
    intros positive image writable. pose proof writable as (low & high & _).
    destruct (GzDinitBrZcA2.window_cellsA m (pv+16) 8) as [j first];
      [lia|lia|eapply wr_at_sub; [exact writable|lia|lia]|intros; right; lia|].
    destruct (GzDinitBrZcA2.window_cellsA m (pv+40) 72) as [k rest];
      [lia|lia|eapply wr_at_sub; [exact writable|lia|lia]|intros; right; lia|].
    exists j,k. tauto.
  Qed.

  Lemma stream pv (d d' : DS) LBL m' os zr nb fresh :
    d_blocks d' = nb ++ d_blocks d ->
    LibBlkMapA.lbl_relA nb fresh -> LibBlkMapA.lbl_relA (d_blocks d) LBL ->
    (forall b, In b (map fst nb) -> d_alloc_n d <= Z.of_N b < d_alloc_n d') ->
    (exists j k, rw_cells DAUSImg.psegsAUS m' (pv+16) [CB 8 j] /\ rw_cells DAUSImg.psegsAUS m' (pv+40) [CB 72 k]) ->
    (match os with
     | Some ds => ZIface.zr_rc zr = ZIface.Z_OK /\ map fst nb = rev (LibRepA.def_blksA ds) /\
         GzRepsCAU.gz_defrepCA m' (LibBlkMapA.bmapA (nb ++ d_blocks d) (fresh ++ LBL)) pv (ZIface.zr_strm zr) ds /\
         DeflateState.ds_gzhead ds = 0
     | None => ZIface.zr_rc zr <> ZIface.Z_OK /\ nb = [] /\ fresh = [] end) ->
    GzDeflInitCallSAU.gzdi_resAU GzRepsCAU.gz_defrepCA pv d d' LBL (fresh ++ LBL) m' os zr.
  Proof.
    intros blocks phys old bounds cells. destruct os as [ds|]; cbn [GzDeflInitCallSAU.gzdi_resAU].
    - intros (ok & ids & rep & head). rewrite blocks.
      split; [exact ok|]. split; [exact rep|]. split; [exact head|]. split.
      + intros b member. assert (listed : In b (map fst nb)).
        { rewrite ids. apply (proj1 (in_rev _ _)); exact member. }
        split; [exact (bounds b listed)|].
        destruct (GzInHeapSA.bmapA_some_of_inSA (nb ++ d_blocks d) (fresh ++ LBL) b
          (LibBlkMapA.lbl_relA_app _ _ _ _ phys old) ltac:(rewrite map_app; apply in_or_app; left; exact listed)) as [k mapk].
        exists k. split; [exact mapk|eapply LibBlkMapA.bmapA_In; exact mapk].
      + split; [exists nb, fresh; tauto|exact cells].
    - intros (bad & -> & ->). split; [exact bad|]. split; [reflexivity|exact cells].
  Qed.
End Result.
