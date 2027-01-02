(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzOpenSAU GzDpostSeqAU GzWriteSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require PublicWriteFrameAU.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := AMalloc_iface.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation thread := (Z_to_bv 64 C.gzc_RATPA).
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Section Frame.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation post := (@GzCallAU.gz_call_postA rc psegsAUS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation changes d lib p g := (GzOpenSAU.gz_error_xA (lm d lib) p g).

Lemma saved_for_rep D L R m st (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lb lib fk p g child lo sx dx mx libx fc B Rx at0 n :
  H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> GzOpenSAU.repA gd gi m (lm d lib) p g ->
  GzStateBlkA.gz_in_heapA (lm d lib) g lib ->
  post D child thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  bv_unsigned child<=at0 -> ATOP<=at0 -> at0+n<=2^47 ->
  LazyCallRegion.agrees psegsAUS (fun a=>at0<=a<at0+n) m mx.
Proof.
  intros hp rep owned after lower heap ceiling. intros a band. eapply (GzDpostSeqAU.gz_call_post_stk_sameA psegsAUS (H.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI));
      [exact after|lia|lia| |].
    - intros touched.
      destruct (PublicWriteFrameAU.w0_errx_blkA gd gi _ p g lib m a rep owned touched)
        as (k & live & in_k).
      assert (member:In (GzCallAU.to_ablockS k) (GzCallAU.gz_blocksA lb lib fk))
        by (apply in_or_app;left;apply in_map,in_or_app;now right).
      pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member) as (_ & _ & below).
      change (ab3_addr k+ab3_size k<=ATOP) in below;lia.
    - intros sys;pose proof (C.gzc_xsys_belowA _ sys);lia.
Qed.

Lemma saved D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx at0 n :
  H.AHEAP AI L R st (GzCallAU.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  post D child thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  bv_unsigned child<=at0 -> ATOP<=at0 -> at0+n<=2^47 ->
  LazyCallRegion.agrees psegsAUS (fun a=>at0<=a<at0+n) m mx.
Proof.
  intros heap hand post lower above high.
  exact (saved_for_rep D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx at0 n
    heap (proj1 (proj1 hand)) (proj2 hand) post lower above high).
Qed.
End Frame.
