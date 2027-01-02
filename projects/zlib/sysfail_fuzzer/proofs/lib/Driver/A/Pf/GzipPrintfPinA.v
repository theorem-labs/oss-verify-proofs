(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg GzCallA GzCallInstSA LocPin0InstSA GzStateA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AMalloc_iface AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfMidA GzVprintfTopLawsA GzipRuntimePinA GzipPrintShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AciRowsSA.
Local Open Scope Z_scope.
Local Notation loc := AciLocaleSA.LOCP_SA.
Local Notation image := DASImg.psegsAS.
Local Notation thread := (Z_to_bv 64 GzCallInstSA.gzc_RATPA).
Local Notation blocks := GzCallA.gz_blocksA.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation table d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation fp d bs p g := (GzStateBlkA.gzfpA (table d bs) p g).
Section Phase.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSA.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation rep := (GzStateA.gzrepA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
Local Notation kept := (GzCallInstSA.gzc_apresA AI).

Lemma apart L R st LB LBL FK m (d : DS) g p a :
  heap L R st (blocks LB LBL FK) m -> rep m (table d LBL) p g ->
  GzStateBlkA.gz_in_heapA (table d LBL) g LBL -> GzipRuntimePinA.region loc thread a -> ~fp d LBL p g a.
Proof.
  intros allocated handle owned where_ touches.
  destruct handle as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
  destruct (GzVprintfMidA.gzv_md_fpblkA d LB LBL FK p g a self owned touches) as (k & live & inside).
  assert (away : GzipRuntimePinA.heap_law heap GzCallInstSA.gzc_RATPA loc).
  { apply GzipRuntimePinA.outside_heap. apply GzCallInstSA.gzc_aheap_off_localeA.
    split; apply Z.leb_le; reflexivity. }
  exact (away L R st _ m (GzCallA.to_ablockS k) a allocated live inside where_).
Qed.

Lemma after_phase L R R' s s' LB bs bs' FK m m' (d d' : DS) p g g' q tp :
  tp = thread ->
  heap L R s (blocks LB bs FK) m -> rep m (table d bs) p g -> GzStateBlkA.gz_in_heapA (table d bs) g bs ->
  heap L R' s' (blocks LB bs' FK) m' -> rep m' (table d' bs') p g' -> GzStateBlkA.gz_in_heapA (table d' bs') g' bs' ->
  kept (blocks LB bs FK) q
    (fun a => (fp d bs p g a \/ fp d' bs' p g' a) \/
      GzCallA.gz_xsysA GzCallInstSA.gzc_sched_fpA GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_sys_fpA tp a) m m' ->
  GzipRuntimePinA.pin image loc m tp -> GzipRuntimePinA.pin image loc m' tp.
Proof.
  intros -> old_heap old_rep old_owns new_heap new_rep new_owns agree pinned.
  assert (carry : GzipRuntimePinA.call_law image kept GzCallInstSA.gzc_RATPA loc).
  { apply GzipRuntimePinA.across_call; [|exact GzipPrintShadowA.prefix_client].
    eapply LocPin0InstSA.gzc_locpin0_apresA; first
      [solve [split; apply Z.leb_le; reflexivity]
      |solve [rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity]
      |solve [split; rewrite AInstanceFSA.AI_SA_aci; apply AciRowsSA.covb_ok; vm_compute; reflexivity]].
  }
  eapply carry; [exact pinned|exact agree|].
  intros a at_pin [[old|new]|control].
  - exact (apart L R s LB bs FK m d g p a old_heap old_rep old_owns at_pin old).
  - exact (apart L R' s' LB bs' FK m' d' g' p a new_heap new_rep new_owns at_pin new).
  - exact (GzipRuntimePinA.outside_controls loc GzVprintfTopLawsA.gzv_top_locpin_xsysA a at_pin control).
Qed.
End Phase.
