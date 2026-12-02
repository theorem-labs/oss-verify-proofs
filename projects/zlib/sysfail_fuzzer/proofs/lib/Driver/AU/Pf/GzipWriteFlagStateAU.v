(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step Mem ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipWriteErrorFlags GzCompModelL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzCallAU GzRepsCAU GzRepsCKeepAU GzLeafKeepAU GzLeafRebuildAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipOutputHandleAU GzipFlagStoreAU GzipCompressErrorStateAU.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Import ListNotations.
Local Open Scope Z_scope.

Section Flags.
Context {rc : runConstT}.
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation handle := (GzWriteSAU.gz_whandle_cAU GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).

Lemma after L R st L' R' st' lb lbl fk m m' d g p flush ret errno :
  let h := GzCompModelL.comp_wrg flush ret errno g in
  let blocks := GzCallAU.gz_blocksA lb lbl fk in
  Heap.AHEAP AI L R st blocks m -> Heap.AHEAP AI L' R' st' blocks m' ->
  handle m d lbl p g -> gz_again g = 0 -> Frame.wmono psegsAUS m m' ->
  (forall x : word, (exists k, In k (lb ++ lbl) /\ ab3_addr k <= bv_unsigned x < ab3_addr k + ab3_size k) ->
     ~ (p+76 <= bv_unsigned x < p+80) -> ~ (p+104 <= bv_unsigned x < p+112) -> m' x = m x) ->
  rw_cells psegsAUS m' (p+76) [C4 (if errno =? 11 then wa 1 else wa 0)] ->
  rw_cells psegsAUS m' (p+104) [GzStateP.c4 (gz_reset h)] ->
  rw_cells psegsAUS m' (p+108) [GzStateP.c4 (gz_finish h)] ->
  GzipCompressErrorStateAU.state m d lbl g m' d lbl h p.
Proof.
  rewrite <- GzipWriteErrorFlags.model. intros h blocks heap heap' original cleared mono bytes f76 f104 f108.
  set (map := bmapA (DState.d_blocks d) lbl).
  assert (kept : forall a, gzfpA map p g a -> ~ GzipWriteErrorFlags.touched p a -> m' (wa a) = m (wa a)).
  { intros a fp off. destruct (GzipOutputHandleAU.address _ _ _ _ _ _ _ _ _ _ _ heap original fp) as [unsigned owned].
    apply bytes; rewrite unsigned; [exact owned| |]; unfold GzipWriteErrorFlags.touched in off; tauto. }
  destruct original as (mode & rep & have & (well & cursor) & owned).
  pose proof rep as (pa & ma & ia & oa & nx & stw & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
                     self & cells & l1 & l2 & l3 & l4 & ranges & rest & missing & modes & apart & _).
  assert (preserve : GzLeafRebuildAU.gz_stw_keepA map p g m m').
  { eapply GzipFlagStoreAU.frame; [exact heap|exact heap'|exact self|exact owned|exact apart|].
    intros a fp off. apply kept; [exact fp|]. unfold GzStateP.gz_state_w in off. unfold GzipWriteErrorFlags.touched. lia. }
  assert (physical : GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA m' map p h).
  { eapply (GzLeafRebuildAU.gzrepA_rebuild _ _ m m' map p g h pa ma ia oa nx stw jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2);
      [apply GzLeafKeepAU.gz_defrep_frame_of_keepA; exact GzRepsCKeepAU.gz_defrepCA_keepA|
       apply GzLeafKeepAU.gz_infrep_frame_of_keepA; exact GzRepsCKeepAU.gz_infrepCA_keepA|
       exact rep|repeat split; try reflexivity; now left|exact rest|apply GzipWriteErrorFlags.ranges; exact ranges|
       exact missing|exact modes|exact l1|exact l2|exact l3|exact l4|exact mono|exact preserve|].
    eapply GzipWriteErrorFlags.cells; [exact mode|exact cells|exact mono|intros a within; exact (kept a (or_introl within))|
      |exact f104|exact f108].
    change (rw_cells psegsAUS m' (p+76) [GzStateP.c4 (if errno =? 11 then 1 else gz_again g)]).
    rewrite cleared. destruct (errno =? 11); exact f76. }
  assert (cursor' : gz_size h <> 0 -> exists b data k, gz_in h = Some (b,data) /\ map b = Some k /\
      rw_cells psegsAUS m' (p+136) [GzStateP.c8 (GzStateP.gz_ptr_val (ab3_addr k) (gz_next_in h))]).
  { intros sz. destruct (cursor sz) as (b & data & k & inp & found & old).
    exists b,data,k. split; [exact inp|]. split; [exact found|]. apply (GzStateP.rw_cells_agree _ _ _ _ _ old mono).
    cbn [cells_size GzStateP.c8 csize]. intros a within. apply kept; [left; lia|unfold GzipWriteErrorFlags.touched; lia]. }
  assert (inputs : GzWriteSAU.in_bytes_keptAU map g m m').
  { intros b data k a inp found inside. pose proof (GzStateP.in_owned_in g b data inp) as member.
    apply kept; [apply (GzipFlagStoreAU.footprint _ _ _ apart self); right; exists b,k; auto|].
    destruct (apart b k member found); unfold GzipWriteErrorFlags.touched; lia. }
  destruct (GzipWriteErrorFlags.invariant flush ret errno g) as [relaxed strict].
  split; [exact (conj mode (conj physical (conj have (conj (conj (relaxed well) cursor') owned))))|].
  split; [split; intros b data inp; exists data; exact (conj inp eq_refl)|]. split.
  - intros (_ & _ & _ & (valid & _) & _). exact (conj mode (conj physical (conj have (conj (conj (strict valid) cursor') owned)))).
  - split; [apply Z.le_refl|]. split; [intros q ptr _; now exists q|exact inputs].
Qed.

Lemma checkpoint m0 d0 g0 m d g m' lbl p flush ret errno :
  let h := GzCompModelL.comp_wrg flush ret errno g in
  GzipCompressErrorStateAU.state m0 d0 lbl g0 m d lbl g p ->
  gz_size g = gz_size g0 -> gz_self g = gz_self g0 -> gz_blks g = gz_blks g0 ->
  GzipCompressErrorStateAU.state m d lbl g m' d lbl h p ->
  handle m' d lbl p h /\ GzipCompressErrorStateAU.state m0 d0 lbl g0 m' d lbl h p /\
  gz_size h = gz_size g0 /\ gz_self h = gz_self g0 /\ gz_blks h = gz_blks g0.
Proof.
  rewrite <- GzipWriteErrorFlags.model. intros h before size self blocks updated.
  exact (conj (proj1 updated) (conj (GzipCompressErrorStateAU.compose _ _ _ _ _ _ _ _ _ _ _ _ _ before updated size)
    (conj size (conj self blocks)))).
Qed.
End Flags.
