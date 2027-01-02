(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipFinishModel GzipFinishFields.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzStateA GzRepsCA GzRepsCKeepA
  GzStateKeepA GzStateRebuildA GzWriteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipDirectHandleA GzipFlagStoreA GzipOutputHandleA
  GzipCompressErrorStateA.
Module FR := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Frame.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Section Clear.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
#[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).

Lemma after L R st L' R' st' lb lbl fk m m' d g p :
  let blocks := GzCallA.gz_blocksA lb lbl fk in
  Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L' R' st' blocks m' ->
  handle m d lbl p g -> gz_size g <> 0 -> 0 <= gz_avail_in g ->
  FR.munch (GzipFinishFields.stores p) m m' -> FR.wmono psegsAS m m' ->
  rw_cells psegsAS m' (p+108) [GzStateP.c4 0] -> rw_cells psegsAS m' (p+144) [GzStateP.c4 0] ->
  GzipCompressErrorStateA.state m d lbl g m' d lbl (GzipFinishModel.inner_handle g) p.
Proof.
  intros blocks heap heap' original size count changed mono finish avail.
  set (map := bmapA (DState.d_blocks d) lbl).
  set (h := GzipFinishModel.inner_handle g).
  assert (kept : forall a, gzfpA map p g a -> FR.outside (GzipFinishFields.stores p) a -> m' (wa a) = m (wa a)).
  { intros a fp outside. apply changed. rewrite (proj1 (GzipOutputHandleA.address _ _ _ _ _ _ _ _ _ _ _ heap original fp)).
    exact outside. }
  destruct original as (mode & rep & have & (well & cursor) & owned).
  pose proof rep as (pa & ma & ia & oa & nx & stw & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     self & cells & l1 & l2 & l3 & l4 & ranges & rest & missing & modes & apart & _).
  assert (rest' : GzStateA.gzrestA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m map p h pa ma ia oa).
  { destruct rest as (path & pathmem & shadow & msg & storage & stream).
    refine (conj path (conj pathmem (conj shadow (conj msg (conj _ stream))))).
    intros ready. destruct (storage ready) as [input output]. split; [|exact output].
    assert (empty : gz_in_live h = (0,0)).
    { unfold h,GzipFinishModel.inner_handle,gz_in_live. change (match gz_next_in g with
        | GpBuf _ => (0,0) | GpAt _ => (0,0) end = (0,0)). destruct (gz_next_in g); reflexivity. }
    rewrite empty. exact (GzipDirectHandleA.gzcm_buf_emptyA _ _ _ _ _ _ input). }
  assert (preserve : GzStateRebuildA.gz_stw_keepA map p g m m').
  { eapply GzipFlagStoreA.frame; [exact heap|exact heap'|exact self|exact owned|exact apart|].
    intros a fp off. apply kept; [exact fp|]. unfold GzStateP.gz_state_w in off.
    cbn [GzipFinishFields.stores FR.outside]. intuition lia. }
  set (saved := if gz_avail_in g =? 0 then ni else GzStateP.gz_ptr_val ia (gz_next_in g)).
  assert (physical : GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA m' map p h).
  { eapply (GzStateRebuildA.gzrepA_rebuild _ _ m m' map p g h pa ma ia oa nx stw jk hw ef rs fn saved no ao pad1 pad2 zr1 zr2);
      [apply GzStateKeepA.gz_defrep_frame_of_keepA; exact GzRepsCKeepA.gz_defrepCA_keepA|
       apply GzStateKeepA.gz_infrep_frame_of_keepA; exact GzRepsCKeepA.gz_infrepCA_keepA|
       exact rep|repeat split; try reflexivity; now left|exact rest'|apply GzipFinishFields.ranges; exact ranges|
       exact missing|exact modes|exact l1|exact l2|exact l3|exact l4|exact mono|exact preserve|].
    exact (GzipFinishFields.cells _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ mode cells changed mono finish avail). }
  assert (cursor' : gz_size h <> 0 -> exists b data k, gz_in h = Some (b,data) /\ map b = Some k /\
      rw_cells psegsAS m' (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in h))]).
  { intros sz. destruct (cursor sz) as (b & data & k & inp & found & ptr).
    exists b,data,k. split; [exact inp|]. split; [exact found|].
    eapply FR.rw_cells_transport; [exact ptr|exact changed|exact mono|].
    cbn [GzipFinishFields.stores FR.disjoint_from cells_size GzStateP.c8 csize]. intuition lia. }
  assert (inputs : GzWriteSA.in_bytes_keptA map g m m').
  { intros b data k a inp found inside. pose proof (GzStateP.in_owned_in g b data inp) as member.
    apply kept; [apply (GzipFlagStoreA.footprint _ _ _ apart self); right; exists b,k; auto|].
    destruct (apart b k member found); cbn [GzipFinishFields.stores FR.outside]; intuition lia. }
  destruct (GzipFinishFields.invariant g size) as [relaxed strict].
  split; [exact (conj mode (conj physical (conj have (conj (conj (relaxed well) cursor') owned))))|].
  split; [split; intros b data inp; exists data; exact (conj inp eq_refl)|]. split.
  - intros (_ & _ & _ & (valid & _) & _). exact (conj mode (conj physical (conj have (conj (conj (strict valid) cursor') owned)))).
  - split; [exact count|]. split; [intros q ptr _; now exists q|exact inputs].
Qed.
End Clear.
