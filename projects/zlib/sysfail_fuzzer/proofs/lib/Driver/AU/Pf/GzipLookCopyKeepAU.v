(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzFetchCopyRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzLeafRebuildAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyAU GzipLookCopyCellsAU WriterDirectAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLookCopyFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation writes:=GzipLookCopyFrameAU.effects.
Local Notation kept:=GzipLookCopyCellsAU.kept.

Lemma subset g bo oo id : gz_out g=Some (bo,oo) -> In id (gz_ownedA (gz_set_out None g)) -> In id (gz_ownedA g).
Proof.
  intros out inside. unfold gz_ownedA,gz_blks in *;rewrite out;cbn [gz_set_out gz_path_blk gz_self gz_in gz_out gz_msg gz_strm app tl] in *.
  destruct (gz_in g) as [[bi ii]|],(gz_msg g);cbn [app In] in *;tauto.
Qed.

Theorem preserve {rc:runConstT} L R m mf st bl lb lib fk p g q bo oo obj n :
  let table:=bmapA bl lib in let dst:=ab3_addr obj in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> gz_in_heapA table g (lb++lib) -> gz_apartA table g p ->
  gz_out g=Some (bo,oo) -> table bo=Some obj -> 0<=n<=ab3_size obj ->
  0<=p -> p+248<=ATOP -> amem_rng p 248 -> amem_rng dst n -> ATOP<=q-4096 ->
  munch (writes p dst n q) m mf -> wmono image m mf ->
  (forall a,p<=a<p+248 -> kept p a -> mf (wa a)=m (wa a)) /\
  (forall a,0<=a<2^47 -> mf (wa (shadow_of a))=m (wa (shadow_of a))) /\
  GzLeafRebuildAU.gz_stw_keepA table p (gz_set_out None g) m mf.
Proof.
  intros table dst hp (unique & present & ids) apart out mapped fit low cap pband dband room actual mono.
  pose proof (@ATOP_lo rc);pose proof (@ATOP_hi rc).
  assert (listed:forall id k,table id=Some k -> In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk)).
  { intros id k hit;apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (bounds:forall id k,table id=Some k -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k hit;exact (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp (listed _ _ hit)). }
  assert (output:In bo (gz_ownedA g)) by (exact (GzStateP.in_owned_out g bo oo out)).
  pose proof (apart _ _ output mapped) as away. fold dst in away.
  set (where_:=fun a=>0<=a<2^64 /\ outside (writes p dst n q) a).
  pose proof (LazyCallRegion.munch_agrees image (writes p dst n q) where_ m mf (fun x evidence=>evidence) actual mono) as kept_region.
  assert (hold:forall x,where_ x -> mf (wa x)=m (wa x)) by (intros x proof;exact (proj1 (kept_region x proof))).
  assert (state:forall a,p<=a<p+248 -> kept p a -> mf (wa a)=m (wa a)).
  { intros a range ok;apply hold. unfold where_,writes,kept in *;cbn [outside];intuition lia. }
  assert (shadow:forall a,0<=a<2^47 -> mf (wa (shadow_of a))=m (wa (shadow_of a))).
  { intros a range;apply hold.
    pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 a range) as band.
    pose proof (GzDpostSeqAU.sh_addrA a range). unfold where_,writes,amem_rng,HIGHMEM_LO,SHB in *;cbn [outside];intuition lia. }
  split;[exact state|]. split;[exact shadow|]. split;[|split].
  - intros a [inside|(id & k & own & hit & range)] unmoved.
    + apply state;[exact inside|unfold kept,GzStateP.gz_state_w in *;intuition lia].
    + pose proof (subset g bo oo id out own) as original. pose proof (apart _ _ original hit) as handle.
      pose proof (bounds _ _ hit) as interval.
      assert (dis:~(dst<=a<dst+n)).
      { intros overlap. pose proof (C.gzc_aheap_blk_eqA AI _ _ _ _ _ k obj a hp (listed _ _ hit) (listed _ _ mapped) range ltac:(unfold dst in *;lia)) as same.
        subst k;apply (GzFetchCopyRepP.cr_out_ne g bo oo id unique out own). eapply ids;[right;exact original|right;exact output|exact hit|exact mapped|reflexivity]. }
      apply hold. unfold where_,writes;cbn [outside];intuition lia.
  - intros a [inside|(id & k & own & hit & range)];[apply shadow;lia|pose proof (bounds _ _ hit);apply shadow;lia].
  - intros id k own hit;pose proof (bounds _ _ hit);apply shadow;lia.
Qed.
