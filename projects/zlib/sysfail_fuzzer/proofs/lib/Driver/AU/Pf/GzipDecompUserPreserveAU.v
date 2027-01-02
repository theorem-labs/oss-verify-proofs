(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Frame Mem Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require LazyCallRegion.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzRepsCAU GzLeafStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require GzipUserPlacement.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A44_write_buf GzArmCallFsAU GzipDirectMemoryAU
  GzipGetcIdleAU GzipDecompStaticOutputAU GzipDecompUserHandleAU.
Open Scope Z_scope.
Module Heap:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface. Module C:=GzCallInstSAU. Module G:=GzCallAU.
Local Notation AI:=AInstanceFSAU.AI_SA.
Local Notation tab d lib:=(bmapA (DState.d_blocks d) lib).
Local Notation rep:=(GzLeafStateAU.gzrepA GzRepsCAU.gz_defrepCA GzRepsCAU.gz_infrepCA).
Local Notation io:=AddrAUS.d_sc_io.

Lemma prefix dest cap : LazyCallRegion.local_to DAUSImg.psegsAUS (fun a=>dest<=a<dest+cap)
  (fun m xs=>Z.of_nat (length xs)<=cap /\ rw_cells DAUSImg.psegsAUS m dest
     (CB (length xs) (Stdio.to_bytes xs)::nil)).
Proof.
  intros m mx xs area [limit bytes]. split;[exact limit|].
  eapply (GzipDecompUserHandleAU.cells_eq_onYA m mx _ _ bytes).
  intros a band;change (dest<=a<dest+Z.of_nat (length xs+0)) in band;rewrite Nat.add_0_r in band.
  apply (proj1 (area a (conj (proj1 band) (Z.lt_le_trans _ _ _ (proj2 band)
     (proj1 (Z.add_le_mono_l _ _ dest) limit))))).
Qed.

Theorem across {rc:runConstT} D sp tp L R lb lib fk Y lo m (d:DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) s sx dx mx libx fc B Rx p g dest cap :
  tp=Z_to_bv 64 C.gzc_RATPA -> Heap.AHEAP AI L R (ModelA.psa_m s) (G.gz_blocksA lb lib fk) m ->
  rep m (tab d lib) p g -> gz_in_heapA (tab d lib) g (lb++lib) ->
  GzipDecompStaticOutputAU.inside dest cap -> (forall a,Y a -> gzfpA (tab d lib) p g a) ->
  GzipGetcIdleAU.native_post D sp tp L R lb lib fk Y lo m sx dx mx libx fc B Rx ->
  LazyCallRegion.agrees DAUSImg.psegsAUS (fun a=>dest<=a<dest+cap) m mx.
Proof.
  intros thread heap physical owned fixed writes [(_ & _ & _ & _ & _ & _ & memory & _) _] a bounds.
  pose proof fixed as [lower upper].
  pose proof SAU_A44_write_buf.write_scio_range44 as (positive & small & below).
  apply memory;[lia|apply (GzipUserPlacement.client _ _ _ dest cap);[exact (conj GzipUserPlacement.concrete fixed)|assumption]|].
  intros [hit|system].
  - destruct physical as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & self & _).
    destruct (GzipDirectMemoryAU.footprint_block _ _ _ _ _ self owned (writes _ hit)) as (obj & member & field).
    assert (listed:In (G.to_ablockS obj) (G.gz_blocksA lb lib fk)) by (apply in_or_app;left;now apply in_map).
    pose proof (C.gzc_aheap_above_imgA AI _ _ _ _ _ _ heap listed) as hi.
    change (AddrAUS.img_hi<=ab3_addr obj) in hi. change (io+32769<=AddrAUS.img_hi) in below;lia.
  - rewrite thread,C.gzc_RATPA_eq in system.
    exact (GzArmCallFsAU.xoffb_ok io 32769 a ltac:(vm_compute;reflexivity) ltac:(lia) system).
Qed.
