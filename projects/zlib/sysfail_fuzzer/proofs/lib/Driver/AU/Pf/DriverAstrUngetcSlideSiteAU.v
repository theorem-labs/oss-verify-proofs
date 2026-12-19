(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipUngetcBufferedEntryAU GzipUngetcSlideMainAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipUngetcTail.
Definition sliding ch g := GzipBufferedUngetc.initialized g /\ 0<=ch /\ 0<gz_have g /\ gz_next g=0.
Section Buffer.
Context {rc:runConstT} (resv:list (Z*Z)).
Theorem call : Site.call resv sliding.
Proof.
  apply (DriverAstrUngetcRoomSiteAU.from_prepared resv sliding (fun ch g chosen=>GzipUngetcNoRoom.initialized _ (proj1 chosen))).
  intros F FB R d s m c sv idx e g p ch low t0 t1 t2 z1 z2 z3 a4 a5 a6 a7 s8 s9 s10 t3 t4 t5 t6 fr fc
    ok sp block len fp memory frame fake inv cursor alloc frm crange src steps run file reserved kit
    (ready & chpos & positive_have & next) positioned top valid st geo foot saved.
  pose proof positioned as (mode & again & skip & size & bypass).
  pose proof ready as (_ & _ & _ & _ & room & _).
  destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) memory) as [plain held].
  destruct (GzipGetcCallerAU.source F FB R d s m c idx e g p plain inv src) as (la & lib & opened & hand).
  pose proof opened as (_ & _ & _ & _ & _ & _ & library & _).
  pose proof (GzHeapCloseAU.change_rep _ DriverAstrRepAU.rep _ _ _ _ _ _ _ _ _ opened (conj library held)) as strong.
  destruct (GzipGetcCallerAU.ready resv F FB R d s m c la lib ret fc 64 GzRdOpsP.GZUNGETC_TICKS_W
    ok sp fp opened inv ltac:(split;[apply Z.ltb_lt|apply Z.leb_le];reflexivity)
    ltac:(unfold GzRdOpsP.GZUNGETC_TICKS_W,ARM_TICKS_MAX in *;lia) frm ltac:(vm_compute;reflexivity) reserved kit) as [native _].
  pose proof (di_wf _ inv) as wf. pose proof (vw_steps _ wf);pose proof (vw_budget _ wf);pose proof (vw_step_max _ wf).
  assert (bounded:GzBoundS.gz_bndU g) by (apply (GzBoundS_proof.gz_runU_bnd (d_steps d-1));[unfold GzBoundS.GZ_STEPS_MAX;lia|exact run]).
  destruct (GzipFreadInertAU.native_frame F FB R d s m c idx e g p ok sp block fp plain inv src)
    as (_ & _ & _ & _ & _ & _ & below & _ & _ & hf & spword & _).
  pose proof ok as (_ & floor & deep & _ & _ & _ & _ & atop & _).
  assert (heap_stack:ATOP<=ac_s1 F-64) by (unfold ARM_STACK_A,SAU_DS_FRAME in *;lia).
  eapply (BufferContractAU.implMDA_run37 R _ (fun x=>((ch,GzipBufferedUngetc.pushed ch g),x))).
  { intro sx. unfold Site.push. rewrite GzipUngetcOperation.lifted by exact ready.
    unfold GzipBufferedUngetc.result;rewrite (proj2 (Z.ltb_ge _ _) chpos);reflexivity. }
  eapply GzipUngetcBufferedEntryAU.advance with (ch:=ch);[lia|exact (proj1 foot)|].
  eapply (GzipUngetcSlideMainAU.push resv 64 F FB R d s m la lib g p ch low);try solve [eassumption|lia|exact (proj1 src)].
  - exact (GzipUngetcTail.space_at_entry g ready).
  - apply GzipGetcInvokeAU.no_retry;[exact again|lia].
  -
  intros mm i0 i1 i2 b1 b2 b3 b4 b5 b6 b7 i3 i4 i5 i6 updated exit.
  replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity).
  eapply (DriverAstrUngetcBufferFiledAU.all F FB R d s m mm c la lib sv idx e p g ch 64 fc ret);
    first [eassumption|unfold ARM_STACK_A,SAU_DS_FRAME;lia|idtac].
  destruct run as (low_bound & sum). split;[exact low_bound|]. unfold GzBoundS.GZ_STEP in sum |- *;lia.
Qed.
End Buffer.
