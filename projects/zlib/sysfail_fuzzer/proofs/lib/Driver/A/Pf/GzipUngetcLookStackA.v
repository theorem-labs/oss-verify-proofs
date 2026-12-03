(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ArmStmtSA RTlsA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzCallA GzCallInstSA GzDpostSeqA GzDpostMonoA GzWriteSA GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzRhinvCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA AInstanceFSA AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipGetcIdleA GzipGetcCallerA GzipRuntimePinA GzipReadRetryReportA
  GzipGetsMemchrWindowA.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSA.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSA.AI_SA.
Local Notation wz := (Z_to_bv 64).
Local Notation thread := (wz RATP_A).
Local Notation image := psegsAS.
Local Notation pre := GzipGetcCallerA.pre.
Local Notation post := GzipGetcIdleA.native_post.
Local Notation pin m := (GzipRuntimePinA.pin image AciLocaleSA.LOCP_SA m thread).
Local Notation fp d lib p g := (GzStateBlkA.gzfpA (LibBlkMapA.bmapA (DState.d_blocks d) lib) p g).
Local Notation handle := (GzWriteSA.gz_ahandleA GzRepsCA.gz_defrepCA GzRepsCA.gz_infrepCA GzRhinvCA.gz_rhinvCA).

Theorem restore {rc:runConstT} resv D T L R Rx m mm final st sx d dx lb lib libx fk ra sp fc fcx lo B p g h :
  0<D -> 0<=bv_unsigned sp<=2^47 -> ATOP+4096<=bv_unsigned sp-192 -> lo<=bv_unsigned sp-192 ->
  bv_unsigned ra mod 2=0 -> pre resv D T L R m st d lb lib fk ra sp thread fc lo B -> pin m -> handle m d lib p g ->
  post D sp thread L R lb lib fk (fp d lib p g) lo m sx dx mm libx fcx B Rx -> handle mm dx libx p h ->
  DState.d_sched32 dx=DState.d_sched32 d -> DState.d_cfg dx=DState.d_cfg d ->
  DState.d_alloc_n d<=DState.d_alloc_n dx -> DState.d_alloc_n dx<2^31 ->
  munch [(bv_unsigned sp-192,bv_unsigned sp)] mm final -> wmono image mm final -> mem_inv image final -> stk image final lo (bv_unsigned sp) ->
  post D sp thread L R lb lib fk (fp d lib p g) lo m sx dx final libx fcx B Rx /\ handle final dx libx p h.
Proof.
  intros deep top floor fits even entry pinned hand outer current schedule config older ticks edits writes valid stack.
  assert (widened:post D sp thread L R lb lib fk
    (fun a=>fp d lib p g a \/ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.GzReadP.in_buf AddrAS.d_sc_io 0 a) lo m sx dx mm libx fcx B Rx).
  { eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact outer|intros;now left]. }
  destruct (GzipReadRetryReportA.next_budget resv D T 0 L R Rx m mm st sx d dx lb lib libx fk ra sp fc fcx lo B p g 0 ra
    even deep ltac:(lia) entry pinned hand widened schedule config older ltac:(lia)) as [next _].
  split.
  - assert (back:post D sp thread L Rx lb libx fk (fun _=>False) lo mm sx dx final libx fcx B Rx).
    { eapply GzDpostSeqA.gz_call_post_frameA;[apply C.gzc_pre_frameA|apply C.gzc_sys_pre_lawA|
        apply C.gzc_errno_cell_lawA|apply C.gzc_aheap_below_lawA|apply C.gzc_apres_stk_lawA|exact next| |exact valid|exact stack].
      split;[exact writes|]. intros x outside. apply edits.
      change (~(bv_unsigned sp-192<=bv_unsigned x<bv_unsigned sp) /\ True).
      split;[intros hit;apply outside;lia|exact I]. }
    assert (both:post D sp thread L R lb lib fk (fun a=>fp d lib p g a \/ False) lo m sx dx final libx fcx B Rx).
    { eapply GzDpostSeqA.gz_call_post_transA;[apply C.gzc_apres_transA|apply C.gzc_apres_monoA|apply C.gzc_apres_listA|exact outer|exact back]. }
    eapply GzDpostMonoA.gz_call_post_monoA;[apply C.gzc_apres_monoA|exact both|intros a [hit|never];tauto].
  - destruct (proj1 outer) as (_ & _ & _ & _ & heap & _).
    exact (proj2 (GzipGetsMemchrWindowA.stack_preserves L Rx (ModelA.psa_m sx) lb libx fk mm final dx p h
      (bv_unsigned sp-192) (bv_unsigned sp) heap current floor (proj2 top) edits writes)).
Qed.
