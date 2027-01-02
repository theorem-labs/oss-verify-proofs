(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP Pf.GzqRepCellsP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU GzReadSAUW2 GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU GzipDecompUserHandleAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module P:=GzStateP. Module RB:=GzLeafRebuildAU.
Module User:=GzipDecompUserHandleAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation img:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi).

Lemma writable {width:Z} m x a : wr_at img m a width -> a<=bv_unsigned x<a+width -> wview img m x<>None.
Proof.
  intros (_ & _ & write) at_byte. specialize (write (bv_unsigned x-a) ltac:(lia)).
  replace (a+(bv_unsigned x-a)) with (bv_unsigned x) in write by ring.
  unfold wa in write;now rewrite Z_to_bv_bv_unsigned in write.
Qed.

Theorem restore {rc:runConstT} L R original m final st bl lb lib fk p g dst :
  let table:=bmapA bl lib in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) original -> rep m table p g ->
  gz_have g=0 -> gz_mode g=GZ_READ ->
  (forall x:word,~(p<=bv_unsigned x<p+4 \/ p+8<=bv_unsigned x<p+16) -> final x=m x) ->
  rw_cells img final p [C4 (wz 0)] -> rw_cells img final (p+8) [C8 (wz dst)] ->
  rep final table p g.
Proof.
  intros table hp physical empty read agrees first next.
  pose proof physical as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pad1 & pad2 & zr1 & zr2 &
    self & cells & l1 & l2 & l3 & l4 & ranges & rest & dormant & modes & apart & (align & clean & band)).
  assert (floor:0<=p /\ p+248<=2^47) by (unfold amem_rng,SHB,HIGHMEM_LO in band;lia).
  assert (mono:wmono img m final).
  { intros x before. destruct (Z_le_dec p (bv_unsigned x)),(Z_lt_dec (bv_unsigned x) (p+4)).
    1:eapply writable;[exact (proj2 first)|cbn;lia].
    all:destruct (Z_le_dec (p+8) (bv_unsigned x)),(Z_lt_dec (bv_unsigned x) (p+16)).
    all:try solve [eapply writable;[exact (proj2 next)|cbn;lia]].
    all:unfold wview;rewrite agrees by lia;exact before. }
  assert (inrange:forall id k,table id=Some k -> 0<=ab3_addr k<2^47 /\ ab3_addr k+ab3_size k<=2^47).
  { intros id k found;assert (listed:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact found).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp listed) as above.
    pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp listed) as (_ & _ & ceil).
    pose proof (AMalloc_iface.AI_block_bounds AI _ _ _ _ _ _ hp listed) as valid.
    change (AddrAUS.img_hi<=ab3_addr k) in above;change (ab3_addr k+ab3_size k<=ATOP) in ceil.
    pose proof (@ATOP_hi rc);destruct k as [[ap base] size];cbn in *;lia. }
  assert (address:forall a,p<=a<p+248 \/ gz_blks_fpA table (gz_ownedA g) a -> 0<=a<2^47).
  { intros a [head|(id & k & _ & hit & inside)];[lia|pose proof (inrange _ _ hit);lia]. }
  assert (shadow:forall a,0<=a<2^47 -> final (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a valid;apply agrees;rewrite wa_unsigned by (apply User.shadow_rangeYA;exact valid).
    pose proof (User.shadow_lowYA p a band valid);lia. }
  assert (kept:RB.gz_stw_keepA table p g m final).
  { split;[|split].
    - intros a hit outside;apply agrees;rewrite wa_unsigned by (pose proof (address _ hit);lia).
      unfold P.gz_state_w in outside;lia.
    - intros a hit;apply shadow,address;exact hit.
    - intros id k _ hit;apply shadow;exact (proj1 (inrange id k hit)). }
  assert (inactive:P.gz_next_live g=false).
  { unfold P.gz_next_live,P.gz_rd;rewrite read,Z.eqb_refl,empty;reflexivity. }
  set (old:=P.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2) in cells.
  set (new:=P.gz_cells g pa ma ia oa dst st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
  eapply (RB.gzrepA_rebuild gd gi m final table p g g pa ma ia oa dst st0 jk hw ef rs fn ni no ao pad1 pad2 zr1 zr2).
  all:try first [eassumption|apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA|
     apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA|
     solve [unfold GzStateRebuildP.gz_same_blocks;repeat split;auto]].
  change (rw_cells img final p (firstn 1 new++firstn 1 (skipn 1 new)++firstn 1 (skipn 2 new)++skipn 3 new)).
  apply (GzipAvailCellsAU.join _ p _ (p+4));[| |unfold new;cbn;lia].
  2:apply (GzipAvailCellsAU.join _ (p+4) _ (p+8));[| |unfold new;cbn;lia].
  3:apply (GzipAvailCellsAU.join _ (p+8) _ (p+16));[| |unfold new;cbn;lia].
  - change (rw_cells img final p [C4 (wz (gz_have g))]);now rewrite empty.
  - change (rw_cells img final (p+4) (firstn 1 (skipn 1 old))).
    eapply P.rw_cells_agree;[exact (GzqRepCellsP.rw_cells_slice img m p old 1 1 cells)|exact mono|].
    intros a cut;apply agrees;change (p+4<=a<p+4+4) in cut;rewrite wa_unsigned by lia;lia.
  - change (rw_cells img final (p+8) [C8 (wz (if P.gz_next_live g then oa+gz_next g else dst))]).
    now rewrite inactive.
  - change (rw_cells img final (p+16) (skipn 3 old)).
    eapply P.rw_cells_agree;[exact (GzqRepCellsP.rw_cells_slice img m p old 3 29 cells)|exact mono|].
    intros a cut;apply agrees;change (p+16<=a<p+16+232) in cut;rewrite wa_unsigned by lia;lia.
Qed.

Theorem cleared {rc:runConstT} L R m final st bl lb lib fk p g dst count :
  let table:=bmapA bl lib in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m ->
  GzReadSAUW2.rep_hnWA gd gi m table p g count dst -> gz_mode g=GZ_READ ->
  munch [(p,p+4)] m final -> wmono img m final -> rw_cells img final p [C4 (wz 0)] ->
  rep final table p (gz_set_have 0 g).
Proof.
  intros table hp (old & represented & got & pointer & original) read writes mono empty.
  eapply (restore L R m old final st bl lb lib fk p (gz_set_have 0 g) dst);try eassumption.
  - reflexivity.
  - intros x away;rewrite writes by (cbn [outside];lia);apply original;exact away.
  - eapply rw_cells_transport;[exact pointer|exact writes|exact mono|]. cbn [disjoint_from cells_size csize];intuition lia.
Qed.
