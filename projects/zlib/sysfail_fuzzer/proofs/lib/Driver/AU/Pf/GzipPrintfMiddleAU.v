(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfInnerSpecAU.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step PropExec Frame Cells FP ZBridge.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Printf_model Printf_bytes2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DState ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS ZHooksS GzipPrintfFormats.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AciLocaleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzVprintfKitAU GzVprintfPhasesAU GzipPrintfHeadFrameAU
  GzipPrintfHeadEntryAU GzipPrintfPinAU GzipRuntimePinAU GzipPrintfMiddleNativeAU.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameAU.
Module Native := GzipPrintfMiddleNativeAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module DriverModel := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.
Module NativeBase := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Local Notation mem := (word->option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation cut := GzVprintfPhasesAU.gzv_msA.
Local Notation DS := (DState.dstate AsanCtrl.aptr DslZlibS.zt DslZlibS.zobj).
Section Middle.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 a0 a1 a2:word)
  (fc:bv 32) (m:mem) (L:NativeBase.alayout) (R:footprint) (st:DriverModel.PStateA) (d:DS)
  (LB bs:list (AsanCtrl.aptr*Z*Z)) (FK:list NativeBase.ablock) (p:Z) (g:gzst) (lo B A VA:Z)
  (fmt:list Z) (slots:list word) (args:list OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL.Printf_model.parg)
  (ps:list (list Z)) (r:Z) (canary:word).
Variables (T:Z) (mx:mem) (sx:DriverModel.PStateA) (dx:DS) (lib:list (AsanCtrl.aptr*Z*Z)) (gx:gzst) (fx:bv 32) (Rx:footprint).
Variables (rax u0 u1 u2 c0 c1 c2 c3 c4 c7 w4 w11 u3 u4 u5 u6:word) (F:bvmap 5 word).
Local Notation out := (concat ps).
Local Notation start := (cut 0x2ec p rax sp gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 (wz (p+144)) w11
  c7 a2 a1 w4 (wz (p+136)) (wz (p+48)) (wz (shadow_of (p+136))) u3 u4 u5 u6 F fx mx).

Local Notation post := (GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d).
Local Notation pin mm := (GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU mm tp).
Local Notation body ms := (I.implMDA Rx (ZHooksS.zliftS (DriverModel.amallocD resv) DriverModel.afreeD ZHooksD.G0
  (fun hk=>GzVprintfPhasesAU.gzv_bodyA hk gx out r) dx) sx post ms).
Local Notation pre := (E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary).
Local Notation state := (E.state resv (fun g=>gz_size g<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK
  p g lo B A VA fmt slots args r T mx sx dx lib gx fx Rx).

Lemma state_pin : pre -> pin m -> state -> pin mx.
Proof.
  intros before pinned after.
  pose proof before as (_ & _ & _ & _ & _ & ((rep0 & _) & owned0) & _ & _ & [(heap0 & _) (thread & _)] & _).
  pose proof after as (_ & _ & (_ & rep1 & _ & _ & owned1) & _ &
    [(_ & _ & _ & _ & heap1 & _ & kept & _) _] & _).
  eapply GzipPrintfPinAU.after_phase; [exact thread|exact heap0|exact rep0|exact owned0|exact heap1|exact rep1|exact owned1|exact kept|exact pinned].
Qed.

Lemma return_pin res s' R' ms : pre -> pin m -> post res s' R' ms -> pin (ms_mem ms).
Proof.
  intros before pinned done.
  pose proof before as (_ & _ & _ & _ & _ & ((rep0 & _) & owned0) & _ & _ & [(heap0 & _) (thread & _)] & _).
  destruct res as [[code g'] d']. unfold GzipPrintfHeadEntryAU.post,GzipPrintfInnerSpecAU.post,GzVprintfSAU.gzv_postA in done.
  destruct done as (b0 & b1 & b2 & x1 & x2 & x3 & x4 & x5 & x6 & x7 & b3 & b4 & b5 & b6 & F' & fc' & mf & bs' &
    -> & [(_ & _ & _ & _ & heap1 & _ & kept & _) _] & _ & _ & (rep1 & _) & owned1).
  cbn [MS ms_mem]. eapply GzipPrintfPinAU.after_phase; [exact thread|exact heap0|exact rep0|exact owned0|exact heap1|exact rep1|exact owned1|exact kept|exact pinned].
Qed.

Theorem run : pre -> pin m -> state -> GzVprintfPhasesAU.gzv_saved_avail mx sp p ->
  (forall v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Ft fc' mf, Native.formatted sp p ps r mx dx lib gx mf fc' -> r=0 \/ gz_size gx<=r ->
    body (MS (mkR ra sp gp tp v0 v1 v2 s0 s1 (wz 0) e1 e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 v3 v4 v5 v6)
    Ft (ret_pc ra) fc' None mf (seg_rom psegsAUS))) ->
  (forall v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 Ft fc' mf, Native.formatted sp p ps r mx dx lib gx mf fc' -> GzVprintfPhasesAU.gzv_saved_avail mf sp p -> 0<r<gz_size gx ->
    body (cut 0x470 p (wz (AddrAUS.f_gzvprintf+0x3ec)) sp gp tp v0 v1 v2 a0 (wz r) e1 e2 e3 e4 e5 e6 e7 a2 a1 (wz (shadow_of (p+144))) x6
      (wz (p+48)) (wz (shadow_of (p+136))) v3 v4 v5 v6 Ft fc' mf)) -> body start.
Proof.
  intros input pinned after slot stop fit.
  pose proof (state_pin input pinned after) as [_ [_ prefix]].
  assert (range : 0<=r<2^31).
  { pose proof input as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ &
       (k & v & str & wid & parts & _ & _ & _ & pieces & _ & _) & _).
    pose proof (Printf_bytes2.printf_pieces2_r_max _ _ _ _ pieces) as bound. change (0<=r<=2147483647) in bound. lia. }
  apply GzVprintfKitAU.gzv_implMDA_prefixA.
  eapply Native.run; [exact input|exact after|exact slot|exact prefix|exact range| |].
  - intros. apply evtF_done. apply stop; assumption.
  - intros. apply evtF_done. apply fit; assumption.
Qed.
End Middle.
