(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Mem Walk Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA DslZlibS GzStateBlkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzCallInstSAU GzOpenSAU GzRepsCAU GzWriteSAU GzDpostSeqAU GzDpostMonoAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AciLocaleSAU AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzStackDepthsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzOpenS GzReadP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzGetcAgainP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetsNativeFetchAU GzipGetcCallerAU GzipGetcRetryAU GzipRuntimePinAU GzipGetcIdleAU PublicWriteFrameAU.
Import ListNotations. Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation heap := (H.AHEAP AI).
Local Notation impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation image := psegsAUS.
Local Notation loc := AciLocaleSAU.LOCP_SAU.
Local Notation wz := (Z_to_bv 64).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation table d lib := (LibBlkMapA.bmapA (DState.d_blocks d) lib).
Local Notation pin := (GzipRuntimePinAU.pin image loc).
Local Notation depth := GzStackDepthsSA.GZERROR_STACK_SA.
Local Notation charge := GzOpenS.GZERROR_TICKS.
Local Notation frame := GzipGetsNativeFetchAU.frame_size.
Local Notation pre := GzipGetcCallerAU.pre.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcFullModel GzUngetcRunS GzErrorS GzRdOpsM ZHooksS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require ZliftTblA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipGetcRefillModelAU GzipReadRetryFactsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
Local Notation room_message := (Some GzRdOpsM.msg_ungetc_room).

Lemma pushed {rc:runConstT} resv saved_size D T L R m st d lb lib fk ra link sp tp fc lo B :
  0<=saved_size -> saved_size mod 16=0 -> depth<=D-saved_size -> charge<=T ->
  bv_unsigned link mod 2=0 -> mem_inv image m -> stk image m lo (bv_unsigned sp-saved_size) ->
  pre resv D T L R m st d lb lib fk ra sp tp fc lo B ->
  pre resv depth charge L R m st d lb lib fk link (wz (bv_unsigned sp-saved_size)) tp fc lo B.
Proof.
  intros size_nonnegative size_aligned fits time aligned valid stack before.
  assert (positive:0<depth) by (apply Z.ltb_lt;reflexivity).
  pose proof (proj1 before) as (_ & _ & _ & _ & cap & sys & _).
  destruct (C.gzc_sys_pre_lawA _ _ _ _ _ _ sys) as (_ & _ & room).
  eapply (GzDpostSeqAU.gz_call_pre_pushA image AddrAUS.img_lo AddrAUS.img_hi heap C.gzc_sched_repA
      C.gzc_rauxv_okA C.gzc_sys_preA C.gzc_errno_preA C.gzc_sys_cellsA C.gzc_errno_addrA C.gzc_RATPA C.gzc_rt_cellsA
      C.gzc_glob_shzA atraces_okA (fun l=>H.aresv_ok l resv) (C.gzc_pre_frameA AI _ _) C.gzc_sys_pre_lawA C.gzc_sys_pushA C.gzc_errno_pushA
      D T depth charge L R m m st d lb lib fk ra link sp tp fc (bv_unsigned sp-saved_size) lo B).
  - exact before.
  - apply Z.ltb_lt;reflexivity.
  - lia.
  - lia.
  - lia.
  - replace (bv_unsigned sp-(bv_unsigned sp-saved_size)) with saved_size by ring;exact size_aligned.
  - exact time.
  - exact aligned.
  - split;[apply wmono_refl|reflexivity].
  - exact valid.
  - exact stack.
Qed.


Lemma after_clear {rc:runConstT} resv sf f ch h R m d lib p st ms Q :
  gz_skip h=0 -> 0<=ch -> 0<gz_size h -> gz_have h=2*gz_size h -> gz_err h=0 ->
  handle m d lib p h -> gz_mode h=GZ_READ -> SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d)) ->
  0<=DState.d_alloc_n d -> DState.d_alloc_n d+1<2^31 -> List.NoDup (map fst (DState.d_blocks d)) ->
  impl R (GzOpenSAU.gz_error_zA resv h ZIface.Z_DATA_ERROR room_message d) st
    (fun '(gx,dx) sx Rx last=>GzipReadRetryFactsAU.fresh d dx ->
      (exists alloc,gx=gz_error_m h ZIface.Z_DATA_ERROR room_message alloc) -> Q ((-1,gx),dx) sx Rx last) ms ->
  impl R (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0 (GzUngetcRunS.ug_after_ac sf f ch h) d) st Q ms.
Proof.
  intros zero positive size full old active read sys low budget unique native.
  set (err:=fun hk:ZHooksS.gzhooks ZHooksS.zgS=>GzErrorS.gz_error_h hk h ZIface.Z_DATA_ERROR room_message).
  set (finish:=fun hx:gzst=>@ZIface.sret ZHooksS.zgS _ (-1,hx)).
  eapply ZliftTblA.zliftS_eqrunA with (m1:=fun hk=>ZIface.sbind (err hk) finish).
  - intros. symmetry;apply GzipUngetcFullModel.after_clear;assumption.
  - apply (GzipGetcRefillModelAU.map_result resv R _ _ (fun hx=>(-1,hx)) finish);[intros;reflexivity|].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + exact (GzipReadRetryFactsAU.outcome resv R h d m lib p st ms _ ZIface.Z_DATA_ERROR room_message
        active read sys low budget unique ltac:(intros msg same;injection same as <-;vm_compute;lia) native).
    + intros [gx dx] sx Rx last (returned & fresh & actual);exact (returned fresh actual).
Qed.
