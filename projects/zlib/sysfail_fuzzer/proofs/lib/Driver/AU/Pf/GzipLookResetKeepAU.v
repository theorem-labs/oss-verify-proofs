(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamAccessAU WriterDirectAU GzipLookResetReturnedAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Definition effects table p ist lo q:=(p+64,p+76)::GzipLookResetReturnedAU.writes table p ist lo q.
Lemma away W a : Forall (fun v=>~(fst v<=a<snd v)) W -> outside W a.
Proof. induction 1 as [|[l h] tail here all IH];cbn;auto. Qed.

Theorem preserve {rc:runConstT} L R m mf st bl lb lib fk p h z ist lo q :
  let table:=bmapA bl lib in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> gz_in_heapA table h (lb++lib) -> gz_apartA table h p ->
  gz_strm h=GzInf z ist -> AddrAUS.img_hi<=p -> p+248<=ATOP -> amem_rng p 248 -> ATOP<=lo ->
  munch (effects table p ist lo q) m mf -> wmono image m mf ->
  (forall a,p<=a<p+64 \/ p+76<=a<p+136 -> mf (wa a)=m (wa a)) /\
  (forall a,0<=a<2^47 -> mf (wa (shadow_of a))=m (wa (shadow_of a))) /\
  (forall a,q<=a<2^64 -> ATOP<=q -> mf (wa a)=m (wa a)) /\
  GzLeafRebuildAU.gz_stw_keepA table 0 (gz_set_strm GzNoStrm h) m mf.
Proof.
  intros table hp (unique & present & ids) apart stream above cap band floor writes mono.
  pose proof (@ATOP_lo rc);pose proof (@ATOP_hi rc).
  assert (static:248<=AddrAUS.img_hi) by (apply Z.leb_le;reflexivity).
  assert (listed:forall id k,table id=Some k -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { intros id k hit;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (bounds:forall id k,table id=Some k -> AddrAUS.img_hi<=ab3_addr k /\ ab3_addr k+ab3_size k<=ATOP /\ amem_rng (ab3_addr k) (ab3_size k)).
  { intros id [[handle base] size] hit;pose proof (listed _ _ hit) as member.
    destruct (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member) as (_ & _ & ceil).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ hp member) as high.
    pose proof (proj1 (AMalloc_iface.AI_block AI _ _ _ _ m handle base size hp member)) as qty.
    pose proof (C.gzc_aheap_winA AI 0 ltac:(split;apply Z.leb_le;reflexivity) _ _ _ _ _ (handle,base,size) base size hp member (Z.le_refl _) (Z.le_refl _) ltac:(lia)) as win.
    split;[exact high|]. split;[exact ceil|]. change (amem_rng base size). pose proof (proj1 (proj1 win));unfold amem_rng in *;intuition lia. }
  assert (physical:forall id k,In id (gz_inf_blks ist) -> table id=Some k -> ab3_addr k+ab3_size k<=p \/ p+248<=ab3_addr k).
  { intros id k owned hit;apply (apart id k);[apply GzStateP.in_owned_strm;rewrite stream;exact owned|exact hit]. }
  assert (disjoint:forall a,0<=a<2^64 -> ~(p+64<=a<p+76) -> ~(p+136<=a<p+248) -> ~(lo<=a<q) ->
    (forall id k,In id (gz_inf_blks ist) -> table id=Some k -> ~(ab3_addr k<=a<ab3_addr k+ab3_size k)) ->
    mf (wa a)=m (wa a)).
  { intros a range mode embedded stack blocks.
    assert (hold:forall x,0<=x<2^64 /\ outside (effects table p ist lo q) x -> mf (wa x)=m (wa x)).
    { intros x proof;exact (proj1 (LazyCallRegion.munch_agrees image (effects table p ist lo q)
        (fun x=>0<=x<2^64 /\ outside (effects table p ist lo q) x) m mf (fun x in_area=>in_area) writes mono x proof)). }
    apply hold;split;[exact range|apply away]. unfold effects,GzipLookResetReturnedAU.writes,A_irwStmt.strm_ivlsIA.
    constructor;[exact mode|]. constructor;[cbn;lia|]. apply Forall_app;split.
    - apply StreamAccessAU.block_ranges;intros id k own hit;exact (blocks id k own hit).
    - constructor;[exact stack|constructor]. }
  assert (shadow:forall a,0<=a<2^47 -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a within;pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 a within) as shade.
    apply disjoint;try (unfold amem_rng,SHB,HIGHMEM_LO in *;intuition lia).
    intros id k _ hit;pose proof (bounds _ _ hit);unfold amem_rng,SHB,HIGHMEM_LO in *;intuition lia. }
  split.
  - intros a range;apply disjoint;try lia. intros id k own hit;pose proof (physical id k own hit);lia.
  - split;[exact shadow|]. split.
    + intros a range lower;apply disjoint;try lia. intros id k own hit;pose proof (bounds _ _ hit);lia.
    + split;[|split].
      * intros a [small|(id & k & owned & hit & range)] _.
        -- apply disjoint;try lia. intros b obj _ found;pose proof (bounds _ _ found);lia.
        -- pose proof (bounds _ _ hit) as lim. pose proof (GzipLookResetBlocks.member h id owned) as original.
           pose proof (apart _ _ original hit) as separate. apply disjoint;try lia.
           intros b obj member found overlap.
           pose proof (C.gzc_aheap_blk_eqA AI _ _ _ _ _ k obj a hp (listed _ _ hit) (listed _ _ found) range overlap) as same;subst obj.
           pose proof (GzStateP.in_owned_strm h b ltac:(rewrite stream;exact member)) as inner.
           assert (id=b) by (eapply ids;[right;exact original|right;exact inner|exact hit|exact found|reflexivity]).
           subst b;eapply (GzipLookResetBlocks.apart h z ist id stream (proj1 (stdpp.base.NoDup_ListNoDup _) unique) owned);exact member.
      * intros a [small|(id & k & owned & hit & range)];apply shadow;[lia|pose proof (bounds _ _ hit);lia].
      * intros id k owned hit;apply shadow;pose proof (bounds _ _ hit) as (min & max & mem).
        pose proof (proj1 (proj2 (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp (listed _ _ hit)))) as size;
          change (0<=ab3_size k) in size;lia.
Qed.
