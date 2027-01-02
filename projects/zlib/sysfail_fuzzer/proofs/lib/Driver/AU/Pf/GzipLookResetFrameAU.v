(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Cells RunConst Mem Step ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipLookResetBlocks GzipLookResetModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzRepsCKeepAU GzLeafKeepAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require StreamAccessAU WriterDirectAU GzipLookResetKeepAU GzipLookResetReturnedAU.
Import ListNotations. Local Open Scope Z_scope.
Module C:=GzCallInstSAU.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(AMalloc_iface.AHEAP AI).
Local Notation image:=psegsAUS.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation writes:=GzipLookResetReturnedAU.writes.
Local Notation effects:=GzipLookResetKeepAU.effects.
Definition stores p:=[(p+72,p+76);(p+68,p+72);(p+64,p+68)].

Lemma combine table p ist lo q m mx mf :
  munch (writes table p ist lo q) m mx -> munch (stores p) mx mf -> munch (effects table p ist lo q) m mf.
Proof.
  intros inner outer a [mode rest];rewrite outer;[apply inner;exact rest|].
  unfold stores;cbn [outside];intuition lia.
Qed.

Lemma before {rc:runConstT} table p h z ist lo q m mx :
  gz_apartA table h p -> gz_strm h=GzInf z ist -> 0<=p -> p+248<=ATOP -> ATOP<=lo ->
  munch (writes table p ist lo q) m mx -> forall x,p<=x<p+136 -> mx (wa x)=m (wa x).
Proof.
  intros apart stream below cap floor changes x range. apply changes;rewrite wa_unsigned by (pose proof (@ATOP_hi rc);lia).
  apply GzipLookResetKeepAU.away;unfold writes,A_irwStmt.strm_ivlsIA. constructor;[cbn;lia|].
  apply Forall_app;split.
  - apply StreamAccessAU.block_ranges. intros id k own hit;pose proof (GzStateP.in_owned_strm h id ltac:(rewrite stream;exact own)) as original.
    pose proof (apart _ _ original hit);change (~(ab3_addr k<=x<ab3_addr k+ab3_size k));lia.
  - constructor;[cbn;lia|constructor].
Qed.

Theorem after {rc:runConstT} L R m mf st bl lb lib fk p h z ist z' ist' code :
  let table:=bmapA bl lib in
  heap L R st (GzCallAU.gz_blocksA lb lib fk) m -> gz_apartA table h p -> gz_strm h=GzInf z ist ->
  GzipLookResetModel.value ist z=(ist',z',code) -> 0<=p -> p+248<=ATOP -> amem_rng p 248 ->
  gi m table (p+136) z' ist' -> munch (stores p) m mf -> wmono image m mf ->
  gi mf table (p+136) z' ist' /\ (forall x,p+136<=x<p+248 -> mf (wa x)=m (wa x)).
Proof.
  intros table hp apart stream answer low cap band original changed mono. pose proof (@ATOP_hi rc).
  pose proof (GzipLookResetBlocks.identities ist z) as keeps;rewrite answer in keeps;cbn [fst] in keeps.
  assert (ids:gz_inf_blks ist'=gz_inf_blks ist) by (unfold gz_inf_blks;rewrite (proj1 keeps),(proj2 keeps);reflexivity).
  assert (bounds:forall id k,table id=Some k -> 0<=ab3_addr k /\ 0<=ab3_size k /\ ab3_addr k+ab3_size k<=ATOP).
  { intros id k hit;apply (C.gzc_aheap_below_lawA AI _ _ _ _ _ (GzCallAU.to_ablockS k) hp).
    apply in_or_app;left;apply in_map,in_or_app;right;eapply bmapA_In;exact hit. }
  assert (hold:forall a,0<=a<2^64 -> ~(p+64<=a<p+76) -> mf (wa a)=m (wa a)).
  { intros x range away;apply changed;rewrite wa_unsigned by lia;unfold stores;cbn [outside];intuition lia. }
  assert (shadow:forall x,0<=x<2^47 -> mf (wa (shadow_of x))=m (wa (shadow_of x))).
  { intros x within;pose proof (WriterDirectAU.gwdA_shadow_band 0 0 0 0 0 0 0 0 x within) as shade.
    apply hold;unfold amem_rng,SHB,HIGHMEM_LO in *;intuition lia. }
  split;[|intros;apply hold;lia].
  eapply (GzLeafKeepAU.gz_infrep_frame_of_keepA gi GzRepsCKeepAU.gz_infrepCA_keepA);[exact original|reflexivity|exact mono| | |].
  - intros a [inside|(id & obj & own & hit & range)].
    + unfold GzStateP.gz_zs_kept in inside;split;[apply hold|apply shadow];lia.
    + rewrite ids in own;pose proof (GzStateP.in_owned_strm h id ltac:(rewrite stream;exact own)) as old.
      pose proof (apart _ _ old hit);pose proof (bounds _ _ hit);split;[apply hold|apply shadow];lia.
  - intros;apply shadow;lia.
  - intros id k own hit;apply shadow;pose proof (bounds _ _ hit);lia.
Qed.
