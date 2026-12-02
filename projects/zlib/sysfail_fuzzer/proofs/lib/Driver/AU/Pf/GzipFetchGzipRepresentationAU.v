(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU GzipFetchGzipDispatchAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module P:=GzStateP. Module RB:=GzLeafRebuildAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi). Local Notation writes:=GzipFetchGzipDispatchAU.writes.

Lemma fields m table p g : rep m table p g -> GzReadM.gz_rhinv g -> gz_how g=GZIP ->
  exists bo oo k oldptr oldcap, gz_out g=Some (bo,oo) /\ table bo=Some k /\ 0<gz_size g<=65536 /\
    rw_cells image m (p+72) [C4 (wz 2)] /\ rw_cells image m (p+40) [C4 (wz (gz_size g))] /\
    rw_cells image m (p+56) [C8 (wz (ab3_addr k))] /\ rw_cells image m (p+160) [C8 oldptr] /\ rw_cells image m (p+168) [C4 oldcap].
Proof.
  intros physical rh gzip. pose proof rh as (mode & _ & allocated & _ & _ & _ & _ & _ & _ & _ & _ & streams & _ & _ & _ & empty & _).
  destruct (streams gzip) as (z & ist & stream). assert (size:0<gz_size g).
  { destruct allocated as [[zero _]|[positive _]];[rewrite (empty zero) in stream;discriminate|exact positive]. }
  destruct (GzReadM.gz_rhinv_bufs g rh ltac:(lia)) as [_ [(bo & oo & output) _]].
  destruct physical as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & z1 & z2 &
      self & cells & _ & _ & _ & _ & _ & (_ & _ & _ & _ & bufs & _) & _).
  assert (active:P.gz_bufs g=true) by (unfold P.gz_bufs;apply Bool.negb_true_iff,Z.eqb_neq;lia).
  assert (found:exists k,table bo=Some k /\ oa=ab3_addr k).
  { pose proof (proj2 (bufs active)) as data;unfold GzLeafStateAU.buf_okA in data;rewrite output in data.
    destruct data as ((k & hit & at_ & _) & _);exists k;auto. }
  destruct found as (k & hit & ->). exists bo,oo,k,(wz no),(wz ao). split;[exact output|]. split;[exact hit|].
  split;[pose proof (GzReadM.gz_rhinv_want _ rh);lia|].
  pose proof (GzqRepCellsP.rw_cells_slice image m p _ 13 1 cells) as hwc.
  change (rw_cells image m (p+72) [C4 (wz (P.pick (P.gz_rd g) (gz_how g) hw))]) in hwc.
  unfold P.gz_rd,P.pick in hwc;rewrite mode,Z.eqb_refl,gzip in hwc;split;[exact hwc|].
  split;[exact (GzqRepCellsP.rw_cells_slice image m p _ 7 1 cells)|].
  split;[exact (GzqRepCellsP.rw_cells_slice image m p _ 10 1 cells)|].
  assert (off:P.gz_has_def g=false) by (unfold P.gz_has_def;rewrite stream;reflexivity).
  pose proof (GzqRepCellsP.rw_cells_slice image m p _ 29 1 cells) as ptr;pose proof (GzqRepCellsP.rw_cells_slice image m p _ 30 1 cells) as cap.
  change (rw_cells image m (p+160) [C8 (wz (if P.gz_has_def g then P.gz_ptr_val (ab3_addr k) (gz_next_out g) else no))]) in ptr.
  change (rw_cells image m (p+168) [C4 (wz (P.pick (P.gz_has_def g) (gz_avail_out g) ao))]) in cap;rewrite off in ptr,cap;auto.
Qed.

Theorem restore {rc:runConstT} L R m mf st bl lb lib fk p g dst size :
  let table:=bmapA bl lib in heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> rep m table p g -> P.gz_has_def g=false ->
  munch (writes p) m mf -> wmono image m mf -> rw_cells image mf (p+160) [C8 (wz dst)] -> rw_cells image mf (p+168) [C4 (wz size)] ->
  rep mf table p g.
Proof.
  intros table hp physical inactive changed mono ptr cap.
  pose proof physical as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & z1 & z2 &
     self & cells & l1 & l2 & l3 & l4 & ranges & rest & dormant & modes & apart & (align & clean & band)).
  assert (floor:0<=p /\ p+248<=2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in band;lia).
  assert (agrees:forall a,0<=a<2^64 -> ~(p+160<=a<p+172) -> mf (wa a)=m (wa a)).
  { intros a bound away;apply changed;rewrite wa_unsigned by lia;cbn [writes outside];intuition lia. }
  assert (bounds:forall id k,table id=Some k -> 0<ab3_addr k /\ ab3_addr k+ab3_size k<2^47).
  { intros id k hit;assert (member:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as high;change (AddrAUS.img_hi<=ab3_addr k) in high.
    pose proof (proj2 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member))) as ceil;change (ab3_addr k+ab3_size k<=ATOP) in ceil.
    assert (0<AddrAUS.img_hi) by (apply Z.ltb_lt;reflexivity);pose proof (@ATOP_hi rc);lia. }
  assert (address:forall a,p<=a<p+248 \/ gz_blks_fpA table (gz_ownedA g) a -> 0<=a<2^47).
  { intros a [header|(id & k & _ & hit & inside)];[lia|pose proof (bounds _ _ hit);lia]. }
  assert (shadow:forall a,0<=a<2^47 -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a below. assert (sb:SHB<=shadow_of a<HIGHMEM_LO) by (clear -below;unfold shadow_of,SHB,HIGHMEM_LO;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply agrees;unfold amem_rng,SHB,HIGHMEM_LO in *;lia. }
  assert (kept:RB.gz_stw_keepA table p g m mf).
  { split;[intros a reg free;apply agrees;[pose proof (address _ reg);lia|unfold P.gz_state_w in free;lia]|]. split.
    - intros a reg;apply shadow,address;exact reg.
    - intros id k _ hit;apply shadow. pose proof (bounds _ _ hit);pose proof (bmapA_In _ _ _ _ hit) as listed.
      assert (member:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
      pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ hp member) as facts. destruct k as [[ap base] sz];cbn in *;lia. }
  set (new:=P.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni dst size pd1 pd2 z1 z2).
  set (old:=P.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pd1 pd2 z1 z2) in cells.
  eapply (RB.gzrepA_rebuild gd gi m mf table p g g pa ma ia oa nx st0 jk hw ef rs fn ni dst size pd1 pd2 z1 z2).
  all:try first [eassumption|apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA|
       apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA|solve [unfold GzStateRebuildP.gz_same_blocks;repeat split;auto]].
  change (rw_cells image mf p (firstn 29 new++firstn 1 (skipn 29 new)++firstn 1 (skipn 30 new)++skipn 31 new)).
  apply (GzipAvailCellsAU.join _ p _ (p+160));[| |unfold new;cbn;lia].
  2:apply (GzipAvailCellsAU.join _ (p+160) _ (p+168));[| |unfold new;cbn;lia].
  3:apply (GzipAvailCellsAU.join _ (p+168) _ (p+172));[| |unfold new;cbn;lia].
  - assert (prefix:firstn 29 new=firstn 29 old) by reflexivity;rewrite prefix.
    eapply GzStateP.rw_cells_agree;[replace p with (p+0) at 1 by ring;exact (GzqRepCellsP.rw_cells_slice image m p old 0 29 cells)|exact mono|].
    intros a cut;apply agrees;change (p<=a<p+160) in cut;lia.
  - change (rw_cells image mf (p+160) [C8 (wz (if P.gz_has_def g then P.gz_ptr_val oa (gz_next_out g) else dst))]);rewrite inactive;exact ptr.
  - change (rw_cells image mf (p+168) [C4 (wz (P.pick (P.gz_has_def g) (gz_avail_out g) size))]);rewrite inactive;exact cap.
  - eapply GzStateP.rw_cells_agree;[exact (GzqRepCellsP.rw_cells_slice image m p old 31 1 cells)|exact mono|].
    intros a cut;apply agrees;change (p+172<=a<p+172+76) in cut;lia.
Qed.
