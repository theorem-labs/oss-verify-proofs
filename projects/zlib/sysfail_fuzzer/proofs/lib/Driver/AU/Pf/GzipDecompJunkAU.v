(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Cells Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzDcV Pf.GzqRepCellsP GzStateRebuildP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU
   GzLeafStateAU GzLeafKeepAU GzLeafRebuildAU GzFreeRouteKitAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailCellsAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU. Module Call:=GzCallAU. Module P:=GzStateP.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation segs:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi).

Lemma stores {rc:runConstT} L R s m mf lb lib bl fk p g windows :
  let table:=bmapA bl lib in
  AMalloc_iface.AHEAP AI L R s (Call.gz_blocksA lb lib fk) m -> rep m table p g -> gz_in_heapA table g lib ->
  munch windows m mf -> Forall (fun iv=>forall a,fst iv<=a<snd iv -> P.gz_state_w p a) windows ->
  GzLeafRebuildAU.gz_stw_keepA table p g m mf.
Proof.
  intros table heap original owned writes within.
  pose proof original as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
    self & _ & _ & _ & _ & _ & _ & _ & _ & _ & apart & block).
  assert (bounds:forall k,In k lib -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros k member. assert (in_all:In (Call.to_ablockS k) (Call.gz_blocksA lb lib fk)) by (apply in_or_app;left;apply in_map,in_or_app;now right).
    destruct k as [[ptr base] size];exact (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ heap in_all). }
  assert (low:0<=p /\ p+248<=ATOP).
  { destruct self as (k & hit & loc & enough);specialize (bounds k (bmapA_In _ _ _ _ hit));lia. }
  eapply (GzFreeRouteKitAU.gz_stw_keep_munchA m mf table p g lib ATOP ATOP windows);
     first [exact writes|exact owned|exact bounds|exact apart|exact (proj2 (proj2 block))|lia|idtac].
  eapply Forall_impl;[|exact within];intros iv inside;now right.
Qed.

Theorem clear_flag {rc:runConstT} L R s m mf lb lib bl fk p g :
  let table:=bmapA bl lib in let all:=Call.gz_blocksA lb lib fk in
  AMalloc_iface.AHEAP AI L R s all m -> rep m table p g -> gz_in_heapA table g lib -> gz_mode g=GZ_READ ->
  munch [(p+68,p+72)] m mf -> wmono segs m mf -> rw_cells segs mf (p+68) [C4 (wz 0)] ->
  rep mf table p (gz_set_junk 0 g).
Proof.
  intros table all heap original owned read writes mono flag.
  pose proof original as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & z1 & z2 &
     self & cells & l1 & l2 & l3 & l4 & range & rest & buf & modes & apart & block).
  assert (kept:GzLeafRebuildAU.gz_stw_keepA table p g m mf).
  { eapply stores;[exact heap|exact original|exact owned|exact writes|].
    constructor;[cbn;unfold P.gz_state_w;intros;left;lia|constructor]. }
  eapply (GzLeafRebuildAU.gzrepA_rebuild gd gi m mf table p g (gz_set_junk 0 g)
    pa ma ia oa nx st0 jk hw ef rs fn ni no ao pd1 pd2 z1 z2);
    first [eassumption|apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA|
      apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA|
      solve [unfold GzStateRebuildP.gz_same_blocks;repeat split;auto]|now apply GzDcV.ranges_junk0|idtac].
  set (old:=P.gz_cells g pa ma ia oa nx st0 jk hw ef rs fn ni no ao pd1 pd2 z1 z2) in cells.
  set (new:=P.gz_cells (gz_set_junk 0 g) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pd1 pd2 z1 z2).
  change (rw_cells segs mf p (firstn 12 old++firstn 1 (skipn 12 new)++skipn 13 old)).
  apply (GzipAvailCellsAU.join _ p _ (p+68));[| |unfold old;cbn;lia].
  2:apply (GzipAvailCellsAU.join _ (p+68) _ (p+72));[| |unfold new;cbn;lia].
  - eapply rw_cells_transport;[replace p with (p+0) at 1 by ring;exact (GzqRepCellsP.rw_cells_slice segs m p old 0 12 cells)|exact writes|exact mono|].
    cbn [disjoint_from fst snd];change (cells_size (firstn 12 old)) with 68%nat;intuition lia.
  - change (rw_cells segs mf (p+68) [C4 (wz (P.pick (P.gz_rd g) 0 jk))]);unfold P.pick,P.gz_rd;now rewrite read,Z.eqb_refl.
  - eapply rw_cells_transport;[exact (GzqRepCellsP.rw_cells_slice segs m p old 13 19 cells)|exact writes|exact mono|].
    cbn [disjoint_from fst snd];intuition lia.
Qed.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDecompSlices.

Definition stopped g:=gz_set_how LOOK (gz_set_eof 1 (gz_set_avail_in 0 g)).
Definition changes p:=[(p+144,p+148);(p+88,p+92);(p+72,p+76)].
Definition cursor g ia ni:=if gz_avail_in g=?0 then ni else P.gz_ptr_val ia (gz_next_in g).

Lemma stopped_cells m mf p g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 z1 z2 :
  let cs:=P.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 z1 z2 in
  gz_mode g=GZ_READ -> rw_cells segs m p cs -> munch (changes p) m mf -> wmono segs m mf ->
  rw_cells segs mf (p+144) [C4 (wz 0)] -> rw_cells segs mf (p+88) [C4 (wz 1)] -> rw_cells segs mf (p+72) [C4 (wz 0)] ->
  rw_cells segs mf p (P.gz_cells (stopped g) pa ma ia oa nx st jk hw ef rs fn (cursor g ia ni) no ao pd1 pd2 z1 z2).
Proof.
  intros cs read before writes mono avail eof mode.
  set (new:=P.gz_cells (stopped g) pa ma ia oa nx st jk hw ef rs fn (cursor g ia ni) no ao pd1 pd2 z1 z2).
  assert (part:forall i j,disjoint_from (changes p) (p+Z.of_nat (cells_size (firstn i cs)))
      (Z.of_nat (cells_size (firstn j (skipn i cs)))) ->
    rw_cells segs mf (p+Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i j apart. eapply rw_cells_transport;[apply GzqRepCellsP.rw_cells_slice;exact before|exact writes|exact mono|exact apart]. }
  change (rw_cells segs mf p (firstn 13 new++firstn 1 (skipn 13 new)++firstn 2 (skipn 14 new)++
      firstn 1 (skipn 16 new)++firstn 10 (skipn 17 new)++firstn 1 (skipn 27 new)++skipn 28 new)).
  apply (GzipAvailCellsAU.join _ p _ (p+72));[| |reflexivity].
  1:replace p with (p+0) at 1 by ring.
  2:apply (GzipAvailCellsAU.join _ (p+72) _ (p+76));[| |unfold new;cbn;lia].
  2:change (rw_cells segs mf (p+72) [C4 (wz (P.pick (P.gz_rd g) LOOK hw))]);
     unfold P.pick,P.gz_rd;now rewrite read,Z.eqb_refl.
  2:apply (GzipAvailCellsAU.join _ (p+76) _ (p+88));[| |unfold new;cbn;lia].
  3:apply (GzipAvailCellsAU.join _ (p+88) _ (p+92));[| |unfold new;cbn;lia].
  3:change (rw_cells segs mf (p+88) [C4 (wz (P.pick (P.gz_rd g) 1 ef))]);unfold P.pick,P.gz_rd;now rewrite read,Z.eqb_refl.
  3:apply (GzipAvailCellsAU.join _ (p+92) _ (p+144));[| |unfold new;cbn;lia].
  4:apply (GzipAvailCellsAU.join _ (p+144) _ (p+148));[exact avail| |unfold new;cbn;lia].
  1:apply (part 0%nat 13%nat).
  2:apply (part 14%nat 2%nat).
  3:apply (part 17%nat 10%nat).
  4:apply (part 28%nat 4%nat).
  all:unfold changes,cs;cbn [P.gz_cells cells_size csize P.c4 P.c8 firstn skipn disjoint_from fst snd];intuition lia.
Qed.

Theorem stop {rc:runConstT} L R s m mf lb lib bl fk p g :
  let table:=bmapA bl lib in let all:=Call.gz_blocksA lb lib fk in
  AMalloc_iface.AHEAP AI L R s all m -> rep m table p g -> gz_in_heapA table g lib -> gz_mode g=GZ_READ ->
  munch (changes p) m mf -> wmono segs m mf -> rw_cells segs mf (p+144) [C4 (wz 0)] ->
  rw_cells segs mf (p+88) [C4 (wz 1)] -> rw_cells segs mf (p+72) [C4 (wz 0)] ->
  rep mf table p (stopped g).
Proof.
  intros table all heap original owned read writes mono avail eof mode.
  pose proof original as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & z1 & z2 &
     self & cells & l1 & l2 & l3 & l4 & range & (path & bytes & shadow & msg & buffers & stream) & buf & modes & apart & block).
  assert (rest:GzLeafStateAU.gzrestA gd gi m table p (stopped g) pa ma ia oa).
  { split;[exact path|]. split;[exact bytes|]. split;[exact shadow|]. split;[exact msg|]. split;[|exact stream].
    intros allocated;destruct (buffers allocated) as [input output];split;[|exact output].
    assert (inactive:gz_in_live (stopped g)=(0,0)) by
      (unfold gz_in_live;change (gz_avail_in (stopped g)) with 0;change (gz_next_in (stopped g)) with (gz_next_in g);destruct (gz_next_in g);reflexivity).
    rewrite inactive;change (gz_in (stopped g)) with (gz_in g).
    destruct (gz_in g) as [[bi items]|];[|exact I].
    destruct (gz_in_live g) as [first last];cbn [fst snd] in input.
    destruct input as (loc & limits & size & (pr & su & data) & sh).
    split;[exact loc|]. split;[cbn;lia|]. split;[cbn;lia|]. split;[|exact sh].
    eapply (GzipDecompSlices.inbuf_empty segs m ia items first (last-first) pr su);try lia.
    replace (first+(last-first)) with last by lia;exact data. }
  assert (kept:GzLeafRebuildAU.gz_stw_keepA table p g m mf).
  { eapply stores;[exact heap|exact original|exact owned|exact writes|].
    unfold changes;repeat (apply Forall_cons;[cbn;unfold P.gz_state_w;intros;left;lia|]);apply Forall_nil. }
  eapply (GzLeafRebuildAU.gzrepA_rebuild gd gi m mf table p g (stopped g)
    pa ma ia oa nx st jk hw ef rs fn (cursor g ia ni) no ao pd1 pd2 z1 z2);
    first [eassumption|apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA|
      apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA|
      solve [unfold GzStateRebuildP.gz_same_blocks;repeat split;auto]|now apply GzDcV.ranges_junkpath|idtac].
  eapply stopped_cells;eassumption.
Qed.
