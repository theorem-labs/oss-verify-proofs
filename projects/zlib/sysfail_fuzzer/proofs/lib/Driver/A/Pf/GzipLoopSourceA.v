(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Tac Cells Mem Frame Step MState ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS LibBlkMapA GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCompModelL GzWrite_m GzipOutputState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP ZliftSKitP.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateGz GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA GzHandleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA GzCallA GzDeflCvSA GzCallInstSA GzRepsCA GzWriteSA
  GzDpostSeqA AsanW.AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipLoopRoundA GzipLiveInputA GzipInputCursorA GzipExternalInvokeA.
Import ListNotations.
Local Open Scope Z_scope.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
#[local] Abbreviation wz z := (Z_to_bv 64 z).



Lemma select {rc : runConstT} L R m d LB LBL FK sp inner tp p g ext :
  bv_unsigned inner <= bv_unsigned sp -> 0 <= gz_avail_in g -> 0 < gz_avail_out g ->
  GzipInputCursorA.readable L R m d LB LBL FK sp tp p g ext ->
  (gz_avail_in g = 0 \/ exists off, gz_next_in g = GpBuf off) \/
    GzipExternalInvokeA.source L R m d LB LBL FK p g ext inner tp.
Proof.
  intros stack n out input. destruct (Z.eq_dec (gz_avail_in g) 0) as [empty|active]; [now left;left|].
  destruct (gz_next_in g) as [off|a] eqn:ptr; [left;right; now exists off|]. right. exists a.
  destruct (input a ptr ltac:(lia)) as [(pos & bound & count & bytes & physical & shadow & kept & _ & gap) apart].
  split; [exact ptr|]. split; [lia|]. split; [exact out|]. split; [exact pos|]. split; [lia|].
  split; [exact physical|]. split; [exact bytes|]. split; [exact count|]. split.
  - intros x range. destruct (kept x range) as [client safe]. split; [|exact safe].
    destruct client as [above|other]; [left; lia|right; exact other].
  - exact (conj shadow (conj apart gap)).
Qed.

Local Opaque deflate_gm.
Section Source.
  Context {rc : runConstT}.
  Variable resv : list (Z*Z).
  #[local] Abbreviation AI := (@AInstanceFSA.AI_SA rc).
  #[local] Abbreviation cpre := (@GzDeflCvSA.cpreA rc (Heap.AHEAP AI)
    GzCallInstSA.gzc_sched_repA GzCallInstSA.gzc_rauxv_okA GzCallInstSA.gzc_sys_preA GzCallInstSA.gzc_errno_preA
    GzCallInstSA.gzc_errno_addrA GzCallInstSA.gzc_RATPA GzCallInstSA.gzc_rt_cellsA GzCallInstSA.gzc_glob_shzA
    ArmStmtSA.atraces_okA (fun L => Heap.aresv_ok L resv)).

  #[local] Abbreviation handle := (GzWriteSA.gz_whandle_cA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA).
  #[local] Abbreviation footprint d lb p g := (gzfpA (bmapA (DState.d_blocks d) lb) p g).

  Definition baseline L R m0 (d0 : DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj) LB LBL FK sp tp p g0 g ext :=
    forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g ->
      GzipLiveInputA.window L R m0 LB LBL FK sp tp a (gz_avail_in g) ext /\
      forall x, a <= x < a+gz_avail_in g -> ~ footprint d0 LBL p g0 x.

  Lemma at_call D T L R st LB LBL FK sp tp caller fc0 fc lo B m0 d0 g0 p m d g ext inner :
    0<=D -> bv_unsigned inner <= bv_unsigned sp -> 0 < gz_avail_out g ->
    cpre D T L R m0 st d0 LB LBL FK caller sp tp fc0 lo B -> handle m0 d0 LBL p g0 ->
    GzipLoopRoundA.checkpoint D sp tp L R LB LBL FK lo B m0 st d0 g0 p m d g fc ->
    baseline L R m0 d0 LB LBL FK sp tp p g0 g ext ->
    (gz_avail_in g=0 \/ exists off, gz_next_in g=GpBuf off) \/
      GzipExternalInvokeA.source L R m d LB LBL FK p g ext inner tp.
  Proof.
    intros depth frame cap pre h0 (post & saved & _ & _ & _ & blocks & _ & self & ids) prior.
    apply select with (sp:=sp); [exact frame| |exact cap|].
    - pose proof (proj1 (proj2 (proj1 saved))) as (? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? & ? &
        _ & _ & _ & _ & _ & _ & ranges & _).
      unfold gz_ranges,gz_u32 in ranges. tauto.
    - intros a ptr active. destruct (prior a ptr active) as [old apart]. split.
      + eapply GzipLiveInputA.across; [exact pre|exact depth|exact post|exact old|exact apart|].
        eapply GzipInputCursorA.app_memory; [exact (proj1 (proj1 pre))|exact h0].
      + unfold gzfpA. rewrite blocks,ids,self. exact apart.
  Qed.

  Lemma output L R m0 d0 LB LBL FK sp tp p g0 g ext op :
    baseline L R m0 d0 LB LBL FK sp tp p g0 g ext ->
    baseline L R m0 d0 LB LBL FK sp tp p g0 (GzipOutputState.result op g) ext.
  Proof. destruct op; exact (fun prior => prior). Qed.

  Lemma reuse L R m0 d0 LB LBL FK sp tp p g0 g ext :
    baseline L R m0 d0 LB LBL FK sp tp p g0 g ext ->
    baseline L R m0 d0 LB LBL FK sp tp p g0 (GzCompModelL.comp_g2 g) ext.
  Proof. unfold GzCompModelL.comp_g2. destruct (gz_avail_out g =? 0); exact (fun prior => prior). Qed.

  Lemma advance L R m0 d0 LB LBL FK sp tp p g0 g g' ext rest flush ret made z ds :
    gz_strm g = GzDef z ds -> GzWrite_m.defl_step g ext flush = (g',rest,ret,made) ->
    gz_avail_in g' <= gz_avail_in g -> baseline L R m0 d0 LB LBL FK sp tp p g0 g ext ->
    baseline L R m0 d0 LB LBL FK sp tp p g0 g' rest.
  Proof.
    intros stream step. rewrite (GzCompModelL.defl_step_dupd _ _ _ _ _ stream) in step.
    destruct (deflate_gm gz_header_zero ds (mkZCall (GzWrite_m.in_src g ext) (gz_avail_out g) z) flush) as [ds' zr].
    injection step as <- <- <- <-. intros monotone prior a ptr active.
    change (gz_avail_in g-zr_consumed zr<=gz_avail_in g) in monotone.
    change (0<gz_avail_in g-zr_consumed zr) in active.
    change (GzWrite_m.ptr_add (gz_next_in g) (zr_consumed zr)=GpAt a) in ptr.
    destruct (gz_next_in g) as [off|addr] eqn:original; [discriminate ptr|]. injection ptr as <-.
    destruct (prior addr original ltac:(lia)) as [bytes apart]. split.
    - change (GzipLiveInputA.window L R m0 LB LBL FK sp tp (addr+zr_consumed zr) (gz_avail_in g-zr_consumed zr)
          (GzWrite_m.zskip (zr_consumed zr) ext)).
      apply GzipLiveInputA.consume; [exact bytes|lia].
    - intros x within. apply apart. change (addr+zr_consumed zr<=x<addr+zr_consumed zr+(gz_avail_in g-zr_consumed zr)) in within. lia.
  Qed.
End Source.
