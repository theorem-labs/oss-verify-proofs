(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcStoreModel.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Cells MState FP Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS GzStateBlkA LibBlkMapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipBufferedUngetc GzipUngetcNoRoom GzipUngetcOperation GzBoundS GzBoundS_proof GzReadM GzRdWBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzStateP GzReadP GzRdOpsP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA RTlsA SAUSpFrame ArmStmtSAU GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzLeafStateAU GzRdOpsKSAU GzRepsCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Spec Require DriverAstrUngetcSiteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A42_walk GzHeapCloseAU GzipFreadInertAU GzipGetcIdleAU GzipGetcCallerAU
  GzipGetcInvokeAU BufferContractAU DriverAstrRepAU DriverAstrUngetcRoomSiteAU GzipUngetcEmptyAU
  GzipUngetcInsertAU GzipUngetcHandleAU GzipUngetcInputsAU GzipUngetcBufferPostAU DriverAstrUngetcBufferFiledAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzRdOpsM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require GzUngetcInvP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzUngetcShadowA GzUngetcCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcSlideAU GzipUngetcSlideInputsAU GzipUngetcSlideHandleAU GzipUngetcRoomReturnAU.
Import ListNotations. Local Open Scope Z_scope.
Module Site := DriverAstrUngetcSiteAU.
Local Notation wz := (Z_to_bv 64).
Local Notation ret := (wz SAU_A42_walk.SA42_RET_UNG).
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzWriteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferedEntryAU GzRdOpsNrLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi GzRhinvCAU.gz_rhinvCA).
Local Notation image := psegsAUS.
Local Notation thread := (wz RATP_A).
Local Notation win F FB := (ac_fk (arm_ctxA F FB)).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferedMainAU GzipUngetcSlideMainAU.
Theorem push {rc:runConstT} resv D F FB R d s m la lib g p ch low link t0 t1 t2 z1 z2 z3 a4 a5 a6 a7 u3 u4 u5 s8 s9 s10 t3 t4 t5 t6 fr fc Q :
  0<=ch<2^31 -> 0<p<2^64 -> 0<=ac_s1 F<2^64 -> ATOP<=ac_s1 F-64 -> p+248<=ac_s1 F-64 ->
  GzipGetcCallerAU.pre resv D GzRdOpsP.GZUNGETC_TICKS_W (ac_L F) R m s d (ac_lb F++la) lib (win F FB) ret (wz(ac_s1 F)) thread fc (ac_lo F) (ac_ab F) ->
  handle m d lib p g -> GzBoundS.gz_bndU g -> GzipUngetcTail.space g -> GzipGetcInvokeAU.conditions g -> 
  mem_inv image m -> stk image m (ac_lo F) (ac_s1 F + -64) -> GzRdOpsNrLeafPfAU.nrl_geoA 64 (ac_s1 F) (ac_lo F) ->
  GzRdOpsNrLeafPfAU.nrl_fpA R 64 (ac_s1 F) -> gz_fpA R p ->
  rw_cells image m (ac_s1 F + -64) (GzipUngetcRoomReturnAU.saves low ret (wz(ac_sp F)) (wz(ac_s1 F)) (wz FB) (wz(shadow_of FB)) (wz FB) (wz(FB+224))) ->
  (forall mm i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6,
     GzRdOpsKSAU.rdo_hpostWRKA gd gi snd p (ch,GzipBufferedUngetc.pushed ch g) m (bmapA (d_blocks d) lib) mm (bmapA (d_blocks d) lib) ->
     GzipGetcIdleAU.native_post D (wz(ac_s1 F)) thread (ac_L F) R (ac_lb F++la) lib (win F FB)
       (fun x=>gzfpA (bmapA (d_blocks d) lib) p g x \/ GzReadP.no_buf x) (ac_lo F) m s d mm lib fc (ac_ab F) R ->
     Q (MS (arm_regsSAU F FB (wz(FB+224)) ret (wz(ac_gp F)) thread i0 i1 i2 (wz ch) b1 b2 b3 b4 b5 b6 b7
       (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) i3 i4 i5 i6) fr (ret_pc ret) fc None mm (seg_rom image))) ->
  ExecF.evtF image R Q (MS (mkR link (wz(ac_s1 F + -64)) (wz(ac_gp F)) thread t0 t1 t2 (wz p) (wz(p+120)) (wz ch)
    z1 z2 z3 a4 a5 a6 a7 (wz SHB) u3 u4 u5 (wz p) (wz ch) s8 s9 s10 (wz(V_A F)) t3 t4 t5 t6)
    fr (wz (addr! (AddrAUS.f_gzungetc+0x174))) fc None m (seg_rom image)).
Proof.
  intros crange ptr top heap_stack below native hand bounded space conditions valid st geo footprint area saved finish.
  pose proof (proj1 (proj1 (proj2 (proj1 hand)) (proj1 space))) as read.
  destruct (GzipUngetcStoreModel.position g read) as [direct|[used zero]].
  - eapply GzipUngetcBufferedMainAU.push_in_space;try eassumption.
    intros mm i0 i1 b1 b2 b3 b4 b5 b6 b7 put post;apply finish;assumption.
  - eapply GzipUngetcSlideMainAU.push; eassumption.
Qed.
