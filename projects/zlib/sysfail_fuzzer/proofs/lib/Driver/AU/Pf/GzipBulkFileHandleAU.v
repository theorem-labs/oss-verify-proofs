(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Walk Frame Cells SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzStateRebuildP Pf.GzqRepCellsP TrampSysStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallAU GzCallInstSAU GzLeafStateAU GzLeafRebuildAU GzLeafKeepAU GzRepsCAU GzRepsCKeepAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipBulkFileLoadFileAU GzipBulkFileLoadRunAU GzipAvailCellsAU GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module P:=GzStateP. Module File:=GzipBulkFileLoadFileAU.
Local Notation wz:=(Z_to_bv 64). Local Notation img:=psegsAUS. Local Notation io:=AddrAUS.d_sc_io.
Local Notation gd:=GzRepsCAU.gz_defrepCA. Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation rep:=(GzLeafStateAU.gzrepA gd gi). Local Notation table d lib:=(bmapA (DState.d_blocks d) lib).
Definition flags g ag eof:=gz_set_eof eof (gz_set_again ag g).

Lemma fields m mf p g ag eof pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 :
  let cs:=P.gz_cells g pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  let new:=P.gz_cells (flags g ag eof) pa ma ia oa nx st jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2 in
  gz_mode g=GZ_READ -> rw_cells img m p cs -> wmono img m mf ->
  (forall a,p<=a<p+248 -> ~(p+76<=a<p+80 \/ p+88<=a<p+92) -> mf (wa a)=m (wa a)) ->
  rw_cells img mf (p+76) [C4 (wz ag)] -> rw_cells img mf (p+88) [C4 (wz eof)] ->
  rw_cells img mf p new.
Proof.
  intros cs new mode before mono agree retry ended.
  assert (part:forall i j,(forall a,p+Z.of_nat (cells_size (firstn i cs))<=a<
    p+Z.of_nat (cells_size (firstn i cs))+Z.of_nat (cells_size (firstn j (skipn i cs))) -> p<=a<p+248 /\ ~(p+76<=a<p+80 \/ p+88<=a<p+92)) ->
    rw_cells img mf (p+Z.of_nat (cells_size (firstn i cs))) (firstn j (skipn i cs))).
  { intros i j bounds;eapply P.rw_cells_agree;[eapply GzqRepCellsP.rw_cells_slice;exact before|exact mono|].
    intros a cut;destruct (bounds a cut);auto. }
  change (rw_cells img mf p (firstn 14 new++firstn 1 (skipn 14 new)++firstn 1 (skipn 15 new)++firstn 1 (skipn 16 new)++skipn 17 new)).
  apply (GzipAvailCellsAU.join _ p _ (p+76));[| |reflexivity].
  1:replace p with (p+0) at 1 by lia.
  2:apply (GzipAvailCellsAU.join _ (p+76) _ (p+80));[exact retry| |unfold new;cbn;lia].
  2:apply (GzipAvailCellsAU.join _ (p+80) _ (p+88));[| |unfold new;cbn;lia].
  3:apply (GzipAvailCellsAU.join _ (p+88) _ (p+92));[| |unfold new;cbn;lia].
  3:change (rw_cells img mf (p+88) [C4 (wz (P.pick (gz_mode g=?GZ_READ) eof ef))]);rewrite mode,Z.eqb_refl;exact ended.
  1:apply (part 0%nat 14%nat). 2:apply (part 15%nat 1%nat). 3:apply (part 17%nat 42%nat).
  all:intros a cut;unfold cs in cut;cbn [P.gz_cells cells_size csize P.c4 P.c8 firstn skipn] in cut;intuition lia.
Qed.

Theorem represented {rc:runConstT} resv D T L R m mf st d lb lib fk ra sp tp fc lo B p g offset n ag eof :
  let top:=bv_unsigned sp in let base:=io+offset in let tab:=table d lib in
  4512<=D -> 0<=offset -> 0<=n -> offset+n<=32768 -> AddrAUS.img_hi<=p -> p+248<=ATOP ->
  F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> rep m tab p g ->
  gz_mode g=GZ_READ -> gz_s32 ag -> gz_s32 eof ->
  munch (File.writes top tp p base n) m mf -> wmono img m mf ->
  rw_cells img mf (p+76) [C4 (wz ag)] -> rw_cells img mf (p+88) [C4 (wz eof)] ->
  rep mf tab p (flags g ag eof).
Proof.
  intros top base tab deep start width span lower upper pre physical mode ag32 eof32 stores mono retry ended.
  pose proof physical as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao & pd1 & pd2 & zr1 & zr2 &
    self & cells & l1 & l2 & l3 & l4 & ranges & rest & bufs & modes & apart & blk).
  pose proof pre as [(heap & _ & _ & _ & _ & sys & _ & _ & floor & _) (thread & _)].
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  change (lo<=top-D) in room. change (ATOP+4096<=lo) in floor. pose proof (@ATOP_hi rc). pose proof (@ATOP_lo rc).
  assert (fixed:TrampSysStmt.SYS_END AddrAUS.d_fabsent<=AddrAUS.img_hi /\ io+32768<=AddrAUS.img_hi /\ errno_addr (wz C.gzc_RATPA)+4<=AddrAUS.img_hi /\ AddrAUS.img_hi<=SHB)
    by (repeat split;apply Z.leb_le;reflexivity).
  assert (inrange:forall id k,tab id=Some k -> AddrAUS.img_hi<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k found;assert (listed:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
      by (apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact found).
    pose proof (C.gzc_aheap_above_imgA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed) as above.
    pose proof (C.gzc_aheap_below_lawA AInstanceFSAU.AI_SA _ _ _ _ _ _ heap listed) as (_ & ksize & limit). exact (conj above (conj ksize limit)). }
  assert (region:forall a,p<=a<p+248 \/ gz_blks_fpA tab (gz_ownedA g) a -> AddrAUS.img_hi<=a<ATOP).
  { intros a [inself|(id & k & live & hit & inside)];[lia|pose proof (inrange _ _ hit);lia]. }
  assert (same:forall a,AddrAUS.img_hi<=a<ATOP -> ~(p+76<=a<p+80 \/ p+88<=a<p+92) -> mf (wa a)=m (wa a)).
  { intros a valid off;apply stores;rewrite wa_unsigned by (unfold ATOP_MAX in *;lia).
    unfold File.writes,GzipBulkFileLoadRunAU.writes,F.writes,TrampSysStmt.errno_ivl,base;rewrite thread;cbn [outside];intuition lia. }
  assert (shadow:forall a,0<=a<=ATOP -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a bound. assert (band:SHB<=shadow_of a<HIGHMEM_LO) by
      (unfold shadow_of,HIGHMEM_LO,SHB,ATOP_MAX in *;rewrite Z.shiftr_div_pow2 by lia;Z.div_mod_to_equations;lia).
    apply stores;rewrite wa_unsigned by (unfold HIGHMEM_LO,SHB in band;lia).
    pose proof (proj2 (proj2 blk)) as place.
    unfold File.writes,GzipBulkFileLoadRunAU.writes,F.writes,TrampSysStmt.errno_ivl,base;rewrite thread;cbn [outside].
    unfold amem_rng,SHB,HIGHMEM_LO,ATOP_MIN in *;intuition lia. }
  assert (ranges':gz_ranges (flags g ag eof)).
  { unfold gz_ranges in ranges |- *. destruct ranges as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ?).
    repeat first [assumption|split;[assumption|]]. }
  eapply (GzLeafRebuildAU.gzrepA_rebuild gd gi m mf tab p g (flags g ag eof) pa ma ia oa nx st0 jk hw ef rs fn ni no ao pd1 pd2 zr1 zr2).
  all:try first [eassumption|apply GzLeafKeepAU.gz_defrep_frame_of_keepA,GzRepsCKeepAU.gz_defrepCA_keepA|
    apply GzLeafKeepAU.gz_infrep_frame_of_keepA,GzRepsCKeepAU.gz_infrepCA_keepA|
    solve [unfold GzStateRebuildP.gz_same_blocks;repeat split;auto]].
  - split;[|split].
    + intros a hit off;apply same;[apply region;exact hit|unfold P.gz_state_w in off;lia].
    + intros a hit;apply shadow;pose proof (region _ hit);lia.
    + intros id k _ hit;apply shadow;pose proof (inrange _ _ hit).
      lia.
  - eapply fields;first [exact mode|exact cells|exact mono|exact retry|exact ended|intros a cut off;eapply same;[lia|exact off]].
Qed.
