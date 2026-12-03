(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetModel GzipLookResetBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU GzLeafKeepAU GzLeafStateAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookResetCellsAU GzipLookResetKeepAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module Model:=GzipLookResetModel.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi). Local Notation rest:=(GzLeafStateAU.gzrestA gd gi).
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation effects:=GzipLookResetKeepAU.effects.

Lemma ranges g j ist z code :
  gz_ranges g -> gz_s32 j -> gz_ranges (Model.commit j g (ist,z,code)).
Proof.
  intros input junk;destruct input as (rh & rp & rm & rf & rs & rw & rd & rj & rhw & ra & rst & re & rpa & rl & rsg & rr & rfn & rsk & rer & rai & rao & valid & pos).
  unfold gz_ranges;repeat first [apply conj;[assumption|] | apply conj;[change (gz_s32 0);unfold gz_s32;lia|] |
      apply conj;[change (gz_s32 GZIP);unfold gz_s32,GZIP;lia|] | assumption].
Qed.

Theorem rebuild {rc:runConstT} L R m mf st bl lb lib fk p h z ist z' ist' code j lo q :
  let table:=bmapA bl lib in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m table p h -> gz_in_heapA table h (lb++lib) ->
  gz_mode h=GZ_READ -> gz_strm h=GzInf z ist -> Model.value ist z=(ist',z',code) -> gz_s32 j -> ATOP<=lo ->
  gi mf table (p+136) z' ist' ->
  munch (effects table p ist lo q) m mf -> wmono image m mf ->
  (forall a,p+136<=a<p+148 \/ p+160<=a<p+172 -> mf (wa a)=m (wa a)) ->
  rw_cells image mf (p+64) [C4 (wz 0)] -> rw_cells image mf (p+68) [C4 (wz j)] -> rw_cells image mf (p+72) [C4 (wz GZIP)] ->
  rep mf table p (Model.commit j h (ist',z',code)).
Proof.
  intros table hp original owned mode stream result in_range floor returned changed mono cursor direct junk how.
  destruct original as (pa & ma & ia & oa & nx & st_ & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & cells & len1 & len2 & _ & _ & ok & (path & bytes & shpath & msg & bufs & _) & dormant & modes & apart & (align & clean & band)).
  destruct self as (k & mapped & address & capacity).
  assert (member:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)) by
    (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact mapped).
  pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as above;
    change (AddrAUS.img_hi<=ab3_addr k) in above;rewrite address in above.
  pose proof (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member))) as cap;
    change (ab3_addr k+ab3_size k<=ATOP) in cap;rewrite address in cap.
  assert (end_:p+248<=ATOP) by lia.
  destruct (GzipLookResetKeepAU.preserve L R m mf st bl lb lib fk p h z ist lo q hp owned apart stream above end_ band floor changed mono)
    as (header & shadow & saved & external).
  assert (agree:forall a,GzipLookResetCellsAU.unchanged p a -> mf (wa a)=m (wa a)).
  { unfold GzipLookResetCellsAU.unchanged;intros a at_;destruct (Z_lt_ge_dec a (p+136));[apply header|apply cursor];lia. }
  destruct (GzipLookResetCellsAU.update m mf p h ist z ist' z' code j pa ma ia oa nx st_ jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2
    stream mode above cells mono agree direct junk how) as (fresh1 & fresh2 & cells').
  set (h':=Model.commit j h (ist',z',code)).
  set (outside:=gz_set_strm GzNoStrm h).
  assert (out_old:gz_out_live outside=gz_out_live h).
  { unfold gz_out_live;change (gz_mode outside) with (gz_mode h);rewrite mode,Z.eqb_refl;reflexivity. }
  assert (out_new:gz_out_live h'=gz_out_live h).
  { unfold gz_out_live;change (gz_mode h') with (gz_mode h);rewrite mode,Z.eqb_refl;reflexivity. }
  assert (before:rest m table 0 outside pa ma ia oa).
  { split;[exact path|]. split;[exact bytes|]. split;[exact shpath|]. split;[exact msg|].
    split;[intros allocated;rewrite out_old;exact (bufs allocated)|exact I]. }
  assert (other:rest mf table 0 outside pa ma ia oa).
  { eapply GzLeafRebuildAU.gzrestA_munch_fp_L;[eapply GzLeafKeepAU.gz_defrep_frame_of_keepA;exact GzRepsCKeepAU.gz_defrepCA_keepA|
      eapply GzLeafKeepAU.gz_infrep_frame_of_keepA;exact GzRepsCKeepAU.gz_infrepCA_keepA|exact before| |exact mono|reflexivity|exact external].
    intros id obj _ found;right. assert (listed:In (GzCallAU.to_ablockS obj) (GzCallAU.gz_blocksA lb lib fk)) by
      (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact found).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp listed) as lower;change (AddrAUS.img_hi<=ab3_addr obj) in lower.
    assert (248<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity);lia. }
  fold h' in cells'. pose proof (GzipLookResetBlocks.same h j z ist stream) as names;rewrite result in names;fold h' in names.
  exists pa,ma,ia,oa,nx,st_,jk,hw,ef,rs,fn,ni,no,ao,pd1,pd2,fresh1,fresh2.
  split;[exists k;exact (conj mapped (conj address capacity))|]. split;[exact cells'|].
  split;[exact len1|]. split;[exact len2|]. split;[exact (proj1 (proj1 (proj1 (GzqRepCellsP.rw_cells_slice image mf p _ 28 1 cells'))))|].
  split;[exact (proj1 (proj1 (proj1 (GzqRepCellsP.rw_cells_slice image mf p _ 31 1 cells'))))|].
  split;[apply ranges;assumption|]. split.
  - destruct other as (path' & bytes' & shpath' & msg' & buf' & _).
    split;[exact path'|]. split;[exact bytes'|]. split;[exact shpath'|]. split;[exact msg'|]. split;[|exact returned].
    intros on;fold h'. rewrite out_new,<-out_old;exact (buf' on).
  - split;[exact dormant|]. split;[exact modes|]. split.
    + intros id obj inside found;eapply (apart id obj);[unfold gz_ownedA in inside |- *;fold h' in inside;now rewrite names in inside|exact found].
    + split;[exact align|]. split;[|exact band]. eapply GzLeafStateAU.shz0_agreeA;[lia|lia|exact clean|intros;apply shadow;pose proof (@ATOP_hi rc);lia].
Qed.
