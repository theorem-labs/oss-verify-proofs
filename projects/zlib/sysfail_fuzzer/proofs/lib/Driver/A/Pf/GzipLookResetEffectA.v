(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzDpostSeqA GzStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require StreamAccessA GzipLookResetKeepA GzipLookResetReturnedA.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSA.
Local Notation AI:=AInstanceFSA.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI). Local Notation image:=psegsAS.
Local Notation effects:=GzipLookResetKeepA.effects.
Definition destination a:=AddrAS.d_sc_io<=a<AddrAS.d_sc_io+32769.

Theorem cover {rc:runConstT} L R m mf st bl lb lib fk old p h g z ist lo q top :
  let table:=bmapA bl lib in
  heap L R st (GzCallA.gz_blocksA lb lib fk) m -> blk_isA table (gz_self h) p 248 -> gz_apartA table h p ->
  gz_strm h=GzInf z ist -> gz_self h=gz_self g ->
  (forall b, In b (gz_inf_blks ist) -> In b (gz_blks g) /\ old b=table b) ->
  ATOP<=lo -> q<=top -> munch (effects table p ist lo q) m mf -> wmono image m mf ->
  GzDpostSeqA.gz_wfx_okA (GzCallA.gz_blocksA lb lib fk) lo top (gzfpA old p g) (effects table p ist lo q) /\
  LazyCallRegion.agrees image destination m mf.
Proof.
  intros table hp (obj & self & base & cap) apart stream identity keep floor room changed mono.
  assert (listed:forall id k,table id=Some k -> In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk)).
  { intros id k hit;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (within:forall l r,p<=l -> r<=p+248 ->
    (exists k,In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk) /\ ab3_addr k<=l /\ r<=ab3_addr k+ab3_size k) /\
    (forall a,l<=a<r -> gzfpA old p g a)).
  { intros l r lower upper;split;[exists obj;split;[exact (listed _ _ self)|lia]|intros a band;left;lia]. }
  assert (above:forall id k,table id=Some k -> AddrAS.img_hi<=ab3_addr k)
    by (intros id k hit;exact (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp (listed _ _ hit))).
  pose proof (above _ _ self) as lower;rewrite base in lower.
  split.
  - unfold GzDpostSeqA.gz_wfx_okA,effects,GzipLookResetReturnedA.writes,A_irwStmt.strm_ivlsIA.
    constructor;[right;apply within;cbn;lia|]. constructor;[right;apply within;cbn;lia|].
    apply Forall_app;split.
    + apply StreamAccessA.block_ranges. intros id k own hit;right;split.
      * exists k;split;[exact (listed _ _ hit)|split;apply Z.le_refl].
      * intros a in_range;right;exists id,k. destruct (keep _ own) as [member mapped]. split;[exact member|]. split;[|rewrite mapped;exact (conj hit in_range)].
        pose proof (GzStateP.in_owned_strm h id ltac:(rewrite stream;exact own)) as extra.
        rewrite <-identity;apply (GzStateA.owned_not_selfA table h p id apart);[exists obj;exact (conj self (conj base cap))|exact extra].
    + constructor;[left;cbn;lia|constructor].
  - eapply LazyCallRegion.munch_agrees;[|exact changed|exact mono]. intros a here;unfold destination in here.
    assert (static:0<=AddrAS.d_sc_io /\ AddrAS.d_sc_io+32769<=AddrAS.img_hi /\ AddrAS.img_hi<=ATOP).
    { repeat split;first [apply Z.leb_le;reflexivity|pose proof (@ATOP_lo rc);eapply Z.le_trans with (m:=0x7fff7f800000);[apply Z.leb_le;reflexivity|assumption]]. }
    split;[pose proof (@ATOP_hi rc);lia|]. apply GzipLookResetKeepA.away.
    unfold effects,GzipLookResetReturnedA.writes,A_irwStmt.strm_ivlsIA.
    constructor;[cbn;lia|]. constructor;[cbn;lia|]. apply Forall_app;split.
    + apply StreamAccessA.block_ranges;intros id k own hit;change (~(ab3_addr k<=a<ab3_addr k+ab3_size k));pose proof (above _ _ hit);lia.
    + constructor;[cbn;lia|constructor].
Qed.
