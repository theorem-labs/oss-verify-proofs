(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState FP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA SAUSpFrame ArmStmtSAU RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzCallInstSAU GzWriteSAU LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require FrameOccA RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA ArmFrameEntSA LibRepA DriverRuntimeKitA GzRhinvCAU LibLawsStateA LibRepAP LblNoDupA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipLocaleAU GzArmCallSAU GzipRestoreAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
Import ListNotations.
Local Open Scope Z_scope.
Module C := GzCallInstSAU.
Module H := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Module B := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module M := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Kit := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.
Module O := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.FrameOccA.
Module Rt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.
Module Law := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibLawsStateA.
Module Lib := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepAP.
Module Id := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LblNoDupA.
Module Zd := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.ZdRepA.
Module Zi := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi.ZiRepA.
Module Zt := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.ZtRepA.
Module AF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameEntSA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation gd := GzRepsCAU.gz_defrepCA.
Local Notation gi := GzRepsCAU.gz_infrepCA.
Local Notation rh := GzRhinvCAU.gz_rhinvCA.
Local Notation wz := (Z_to_bv 64).
Local Notation image := psegsAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Cells Mem Frame Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzHeapWriteAU GzipGetcBufferAU GzipGetcBufferedFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA.
Local Open Scope Z_scope.
Module W := GzHeapWriteAU.
Module K := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd.A_dkitF.
Local Notation stores := GzipGetcBufferAU.stores.
Local Notation handle := (GzWriteSAU.gz_ahandleAU gd gi rh).
Section Macro.
Context {rc:runConstT}.
Lemma apply_stores F FB R d s m mm c la lib fc p g :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> fpA F R ->
  M.MemInvAo lr hp AI (arm_ctxA F FB) R d s m c la lib (wz (zt_errno (d_t d))) -> dinv d -> frm0 fc ->
  handle m d lib p g -> munch (stores p) m mm -> wmono image m mm -> mem_inv image mm ->
  W.call_post 16 (wz (ac_s1 F)) (wz RATP_A) (ac_L F) R (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))
     (fun a=>p<=a<p+24) (ac_lo F) m s d mm lib fc (ac_ab F) R.
Proof.
  intros ok base fp mem inv frm hand mu wm inv'.
  pose proof ok as (_ & floor & room & ab & ab47 & _).
  pose proof (@ATOP_lo rc) as lower. unfold ATOP_MIN in lower.
  assert (bounds:0<=ac_s1 F<2^64 /\ ac_lo F<=ac_s1 F<=ac_sp F /\ ac_sp F-ARM_STACK_A+16<=ac_s1 F)
    by (unfold SAU_DS_FRAME,ARM_STACK_A in *;lia).
  pose proof (W.make_pre F FB R d s m c la lib _ (ac_s1 F) 16 ok base fp mem inv ltac:(lia) ltac:(lia) ltac:(lia)) as pre.
  pose proof (W.write_post 16 _ _ m mm s d _ lib _ _ fc _ _ (fun a=>p<=a<p+24) (stores p) pre ab47 frm (di_ids _ inv) mu wm) as make.
  rewrite wa_unsigned in make by lia.
  destruct (GzipGetcBufferedFrameAU.block m d lib p g hand) as (b & member & addr & size).
  assert (known:In (GzCallAU.to_ablockS b) (GzCallAU.gz_blocksA (ac_lb F++la) lib (ac_fk (arm_ctxA F FB))))
     by (apply in_or_app;left;apply in_map,in_or_app;right;exact member).
  apply make.
  - unfold GzCallAU.gz_wr_okA,stores. constructor;[right;exists b;split;[exact known|cbn;lia]|]. constructor;[right;exists b;split;[exact known|cbn;lia]|constructor].
  - unfold stores. constructor;[right;cbn;intros;lia|]. constructor;[right;cbn;intros;lia|constructor].
  - exact inv'.
  - assert (stk0:stk image m (ac_lo F) (ac_sp F)) by (unfold M.MemInvAo in mem;tauto).
    eapply K.stk_wmonoA;[apply (proj1 (stk_split image m (ac_lo F) (ac_s1 F) (ac_sp F) stk0 ltac:(lia)))| |exact wm].
    assert (AddrAUS.img_hi<ATOP_MIN) by (apply Z.ltb_lt;vm_compute;reflexivity). unfold ATOP_MIN in *;lia.
Qed.
End Macro.
