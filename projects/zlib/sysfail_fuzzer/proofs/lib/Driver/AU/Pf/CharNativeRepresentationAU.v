(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame Cells RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA DAUSImg GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzLeafStateAU GzRepsCAU GzLeafKeepAU GzRepsCKeepAU GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
Import ListNotations.
Open Scope Z_scope.
Local Notation gd:=GzRepsCAU.gz_defrepCA.
Local Notation gi:=GzRepsCAU.gz_infrepCA.
Local Notation handle:=(GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation wz z:=(Z_to_bv 64 z).
Lemma handle_kept m m' d LB LBL FK p g :
  handle m d LBL p g -> wmono psegsAUS m m' ->
  (forall id b n, In (ABase.mkABlock (ABase.ABHeap id) b n) (GzCallAU.gz_blocksA LB LBL FK) ->
    0<n /\ (forall a,b<=a<b+n -> m' (wz a)=m (wz a) /\ m' (wz (shadow_of a))=m (wz (shadow_of a)))) ->
  handle m' d LBL p g.
Proof.
  intros [[REP [RD WR]] IH] WM ALL.
  set (lm:=bmapA (DState.d_blocks d) LBL) in *.
  assert (block_keep:forall k,In k LBL ->
    0<ab3_size k /\ (forall a,ab3_addr k<=a<ab3_addr k+ab3_size k ->
      m' (wz a)=m (wz a) /\ m' (wz (shadow_of a))=m (wz (shadow_of a)))).
  { intros [[id b] n] I. apply (ALL id b n). unfold GzCallAU.gz_blocksA. apply in_or_app;left.
    apply (in_map GzCallAU.to_ablockS (LB++LBL) (id,b,n)). apply in_or_app;right;exact I. }
  assert (self:exists k,lm (gz_self g)=Some k /\ ab3_addr k=p /\ 248<=ab3_size k).
  { destruct REP as (pa & ma & ia & oa & nx & st & jk & hw & ef & rs & fn & ni & no & ao &
                       q1 & q2 & q3 & q4 & Hs & _). exact Hs. }
  destruct self as (k & KB & KA & SZ).
  assert (SELF:In k LBL) by (eapply GzLeafStateAU.gz_in_heapA_blk;[exact IH|left;reflexivity|exact KB]).
  pose proof (proj2 (block_keep k SELF)) as SELF_BYTES. rewrite KA in SELF_BYTES.
  assert (KEEP:GzLeafStateAU.gz_keepA lm p g m m').
  { split.
    - intros a [IN|(id & other & BL & _ & MAP & IN)].
      + apply SELF_BYTES;lia.
      + eapply (proj2 (block_keep other (GzLeafStateAU.gz_in_heapA_blk lm g LBL id other IH BL MAP)));exact IN.
    - intros id other BL MAP. destruct (block_keep other (GzLeafStateAU.gz_in_heapA_blk lm g LBL id other IH BL MAP)) as (S & K).
      apply K;lia. }
  split;[|exact IH]. split.
  - eapply GzLeafStateAU.gzrepA_agree;try solve [exact REP|exact KEEP|exact WM|intros;reflexivity].
    + apply GzLeafKeepAU.gz_defrep_frame_of_keepA;exact GzRepsCKeepAU.gz_defrepCA_keepA.
    + apply GzLeafKeepAU.gz_infrep_frame_of_keepA;exact GzRepsCKeepAU.gz_infrepCA_keepA.
  - split;[exact RD|]. intros MODE. destruct (WR MODE) as [HAVE [WOK BUF]]. split;[exact HAVE|]. split;[exact WOK|].
    intros NZ. destruct (BUF NZ) as (buf & bs & obj & BK & MAP & CELL).
    exists buf,bs,obj. split;[exact BK|]. split;[exact MAP|].
    eapply GzStateP.rw_cells_agree;[exact CELL|exact WM|]. intros a A.
    cbn [cells_size csize GzStateP.c8] in A. apply SELF_BYTES;lia.
Qed.

Lemma footprint {rc:runConstT} L R st m d LB LBL FK p g :
  handle m d LBL p g -> AMalloc_iface.AHEAP AInstanceFSAU.AI_SA L R st (GzCallAU.gz_blocksA LB LBL FK) m ->
  gz_fpA R p.
Proof.
  intros [[REP _] IH] AH. destruct REP as (pa & ma & ia & oa & nx & st0 & jk & hw & ef & rs & fn & ni & no & ao &
                q1 & q2 & q3 & q4 & (k & BK & BASE & SZ) & _).
  assert (MAP:In k LBL) by (eapply GzLeafStateAU.gz_in_heapA_blk;[exact IH|left;reflexivity|exact BK]).
  assert (IN:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA LB LBL FK)) by
    (unfold GzCallAU.gz_blocksA;apply in_or_app;left;apply in_map;apply in_or_app;right;exact MAP).
  destruct (GzCallInstSAU.gzc_aheap_fp_lawA AInstanceFSAU.AI_SA _ _ _ _ _ k AH IN) as (D & S).
  rewrite BASE in D,S. split.
  - eapply rng_sub;[exact D|lia|lia].
  - eapply rng_sub;[exact S|lia|]. unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. Z.div_mod_to_equations;lia.
Qed.
