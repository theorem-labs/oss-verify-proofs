(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipDecompGrowth.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzDpostSeqAU GzDpostMonoAU
  GzFpKeepSAU GzRclientInstSAU GzCallInstFkSAU GzPostFoldAU GzReadSAUW2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipAvailFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module F:=GzipAvailFrameAU. Module C:=GzCallInstSAU. Module W:=GzReadSAUW2.
Local Notation AI:=AInstanceFSAU.AI_SA. Local Notation heap:=(OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.AHEAP AI).
Local Notation tab d lib:=(bmapA (d_blocks d) lib).
Local Notation window d lib p g:=(fun a=>gzfpA (tab d lib) p g a \/ GzReadP.no_buf a).

Theorem joined {rc:runConstT} resv D T L R R1 R2 m m1 m2 st st1 st2 d d1 d2 lb lib lib1 lib2 fk lo B ra sp tp fc fc1 fc2 p g h g2 :
  0<=D -> F.pre resv D T L R m st d lb lib fk ra sp tp fc lo B -> gz_in_heapA (tab d lib) g (lb++lib) ->
  F.post D sp tp L R lb lib fk (fun a=>p<=a<p+248) lo m st1 d1 m1 lib1 fc1 B R1 ->
  GzipDecompGrowth.grew d d1 g h -> incl (gz_blks g) (gz_blks h) ->
  (forall id k,tab d lib id=Some k -> tab d1 lib1 id=Some k) ->
  F.post D sp tp L R1 lb lib1 fk (window d1 lib1 p h) lo m1 st2 d2 m2 lib2 fc2 B R2 ->
  GzCallAU.gz_lkeepA d1 d2 lib1 lib2 -> W.blk_mkeepA h g2 (tab d1 lib1) (tab d2 lib2) ->
  F.post D sp tp L R lb lib fk (window d lib p g) lo m st2 d2 m2 lib2 fc2 B R2 /\
  GzCallAU.gz_lkeepA d d2 lib lib2 /\ W.blk_mkeepA g g2 (tab d lib) (tab d2 lib2).
Proof.
  intros depth pre owned init (old & _ & self & added) includes grows after lists keys.
  pose proof pre as [(hp0 & order0 & n0 & _ & _ & sys & _ & _ & page & _) (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & ids & _)].
  pose proof init as [(_ & _ & _ & _ & hp1 & order1 & _ & _ & _ & _ & members & _) (_ & n1 & _)].
  pose proof (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room). change (ATOP+4096<=lo) in page.
  set (X:=window d lib p g). set (Y:=window d1 lib1 p h).
  assert (original:F.post D sp tp L R lb lib fk X lo m st1 d1 m1 lib1 fc1 B R1).
  { eapply GzDpostMonoAU.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact init|intros a inside;left;now left]. }
  assert (limited:forall a,Y a -> X a \/ ~C.gzc_aclientA AI (GzCallAU.gz_blocksA lb lib fk) (bv_unsigned sp) a).
  { intros a [place|outside];[|contradiction].
    eapply (GzPostFoldAU.gz_win_premiseA heap (C.gzc_aclientA AI)
      (GzFpKeepSAU.fpk_a_of heap (C.gzc_aheap_blk_eqA AI) (GzCallInstFkSAU.gzc_aheap_ptr_nodupA AI))
      (GzRclientInstSAU.gzc_aclient_freshA AI) (GzCallInstFkSAU.gzc_aheap_fk_apartA AI) (C.gzc_aheap_below_lawA AI)
      L L R R1 (ModelA.psa_m st) (ModelA.psa_m st1) d d1 lb lib lib1 fk m m1 p g h (fun a=>p<=a<p+248) X (bv_unsigned sp));
      first [eassumption|intros b e hit;left;now apply old|intros;now left|intros x in_self;left;now left|lia]. }
  split.
  - eapply GzPostFoldAU.gz_call_post_foldA;[apply GzRclientInstSAU.gzc_apres_nonclientA|apply C.gzc_aclient_heapA| |exact limited].
    eapply GzDpostSeqAU.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact original|exact after].
  - split.
    + intros id e k initial final found;apply (lists id e k (old _ _ initial) final (grows _ _ found)).
    + intros id was now_. rewrite (keys id (includes id was) now_).
      destruct (proj1 (proj2 owned) id was) as (k & hit & _);now rewrite (grows _ _ hit),hit.
Qed.
