(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import LibBlkMapA GzStateBlkA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA GzOpenSA GzDpostSeqA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require PublicWriteFrameA.
Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := AMalloc_iface.
Local Notation gd := GzRepsCA.gz_defrepCA.
Local Notation gi := GzRepsCA.gz_infrepCA.
Local Notation handle := (GzWriteSA.gz_ahandleA gd gi GzRhinvCA.gz_rhinvCA).
Local Notation thread := (Z_to_bv 64 C.gzc_RATPA).
Local Notation lm d lib := (bmapA (DState.d_blocks d) lib).
Section Frame.
Context {rc:runConstT}.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation post := (@GzCallA.gz_call_postA rc psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
  C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
  C.gzc_rt_cellsA C.gzc_glob_shzA).
Local Notation changes d lib p g := (GzOpenSA.gz_error_xA (lm d lib) p g).

Lemma saved_for_rep D L R m st (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) lb lib fk p g child lo sx dx mx libx fc B Rx at0 n :
  H.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> GzOpenSA.repA gd gi m (lm d lib) p g ->
  GzStateBlkA.gz_in_heapA (lm d lib) g lib ->
  post D child thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  bv_unsigned child<=at0 -> ATOP<=at0 -> at0+n<=2^47 ->
  LazyCallRegion.agrees psegsAS (fun a=>at0<=a<at0+n) m mx.
Proof.
  intros hp rep owned after lower heap ceiling. intros a band. eapply (GzDpostSeqA.gz_call_post_stk_sameA psegsAS (H.AHEAP AI) (C.gzc_apresA AI)
      C.gzc_sched_repA C.gzc_sched_fpA C.gzc_rauxv_okA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_sys_fpA
      C.gzc_rt_cellsA C.gzc_glob_shzA (C.gzc_aclientA AI) (C.gzc_apres_clientA AI) (C.gzc_aclient_aboveA AI));
      [exact after|lia|lia| |].
    - intros touched.
      destruct (PublicWriteFrameA.w0_errx_blkA gd gi _ p g lib m a rep owned touched)
        as (k & live & in_k).
      assert (member:In (GzCallA.to_ablockS k) (GzCallA.gz_blocksA lb lib fk))
        by (apply in_or_app;left;apply in_map,in_or_app;now right).
      pose proof (C.gzc_aheap_below_lawA AI _ _ _ _ _ _ hp member) as (_ & _ & below).
      change (ab3_addr k+ab3_size k<=ATOP) in below;lia.
    - intros sys;pose proof (C.gzc_xsys_belowA _ sys);lia.
Qed.

Lemma saved D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx at0 n :
  H.AHEAP AI L R st (GzCallA.gz_blocksA lb lib fk) m -> handle m d lib p g ->
  post D child thread L R lb lib fk (changes d lib p g) lo m sx dx mx libx fc B Rx ->
  bv_unsigned child<=at0 -> ATOP<=at0 -> at0+n<=2^47 ->
  LazyCallRegion.agrees psegsAS (fun a=>at0<=a<at0+n) m mx.
Proof.
  intros heap hand post lower above high.
  exact (saved_for_rep D L R m st d lb lib fk p g child lo sx dx mx libx fc B Rx at0 n
    heap (proj1 (proj1 hand)) (proj2 hand) post lower above high).
Qed.
End Frame.
