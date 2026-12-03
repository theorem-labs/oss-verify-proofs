(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require DAUSImg GzCallAU GzCallInstSAU LocPin0InstSAU GzStateAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU AMalloc_iface AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfFootprintAU GzipPrintfShadowAU GzipRuntimePinAU GzipPrintShadowAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GlobalShadowAU.
Local Open Scope Z_scope.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation image := DAUSImg.psegsAUS.
Local Notation thread := (Z_to_bv 64 GzCallInstSAU.gzc_RATPA).
Local Notation blocks := GzCallAU.gz_blocksA.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Local Notation table d bs := (LibBlkMapA.bmapA (DState.d_blocks d) bs).
Local Notation fp d bs p g := (GzStateBlkA.gzfpA (table d bs) p g).
Section Phase.
Context {rc : runConstT}.
Local Notation AI := (@AInstanceFSAU.AI_SA rc).
Local Notation heap := (AMalloc_iface.AHEAP AI).
Local Notation rep := (GzStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation kept := (GzCallInstSAU.gzc_apresA AI).

Lemma apart L R st LB LBL FK m (d : DS) g p a :
  heap L R st (blocks LB LBL FK) m -> rep m (table d LBL) p g ->
  GzStateBlkA.gz_in_heapA (table d LBL) g LBL -> GzipRuntimePinAU.region loc thread a -> ~fp d LBL p g a.
Proof.
  intros allocated handle owned where_ touches.
  destruct handle as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
  destruct (GzipPrintfFootprintAU.gzv_md_fpblkA d LB LBL FK p g a self owned touches) as (k & live & inside).
  assert (away : GzipRuntimePinAU.heap_law heap GzCallInstSAU.gzc_RATPA loc).
  { apply GzipRuntimePinAU.outside_heap. apply GzCallInstSAU.gzc_aheap_off_localeA.
    split; apply Z.leb_le; reflexivity. }
  exact (away L R st _ m (GzCallAU.to_ablockS k) a allocated live inside where_).
Qed.

Lemma after_phase L R R' s s' LB bs bs' FK m m' (d d' : DS) p g g' q tp :
  tp = thread ->
  heap L R s (blocks LB bs FK) m -> rep m (table d bs) p g -> GzStateBlkA.gz_in_heapA (table d bs) g bs ->
  heap L R' s' (blocks LB bs' FK) m' -> rep m' (table d' bs') p g' -> GzStateBlkA.gz_in_heapA (table d' bs') g' bs' ->
  kept (blocks LB bs FK) q
    (fun a => (fp d bs p g a \/ fp d' bs' p g' a) \/
      GzCallAU.gz_xsysA GzCallInstSAU.gzc_sched_fpA GzCallInstSAU.gzc_errno_addrA GzCallInstSAU.gzc_sys_fpA tp a) m m' ->
  GzipRuntimePinAU.pin image loc m tp -> GzipRuntimePinAU.pin image loc m' tp.
Proof.
  intros -> old_heap old_rep old_owns new_heap new_rep new_owns agree pinned.
  assert (carry : GzipRuntimePinAU.call_law image kept GzCallInstSAU.gzc_RATPA loc).
  { apply GzipRuntimePinAU.across_call; [|exact GzipRuntimePinAU.native_client].
    eapply LocPin0InstSAU.gzc_locpin0_apresA; first
      [solve [split; apply Z.leb_le; reflexivity]
      |solve [rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity]
      |solve [split; rewrite AInstanceFSAU.AI_SA_aci; apply GlobalShadowAU.covb_ok; vm_compute; reflexivity]].
  }
  eapply carry; [exact pinned|exact agree|].
  intros a at_pin [[old|new]|control].
  - exact (apart L R s LB bs FK m d g p a old_heap old_rep old_owns at_pin old).
  - exact (apart L R' s' LB bs' FK m' d' g' p a new_heap new_rep new_owns at_pin new).
  - exact (GzipRuntimePinAU.outside_controls loc GzipPrintfShadowAU.gzv_top_locpin_xsysA a at_pin control).
Qed.
End Phase.
