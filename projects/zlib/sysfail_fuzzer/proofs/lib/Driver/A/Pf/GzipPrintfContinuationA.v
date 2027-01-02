(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzPrintf_m GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS GzVprintfSA GzWriteSA GzRepsCA ZliftSKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AciLocaleSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzVprintfKitA GzVprintfPhasesA GzipPrintfHeadFrameA
  GzipPrintfHeadEntryA GzipRuntimePinA GzipPrintfMiddleNativeA GzipPrintfMiddleA GzipPrintfFormatEffectsA GzipPrintfOutputA GzipPrintfHeadCompA GzVprintfTailA.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameA.
Module Native := GzipPrintfMiddleNativeA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Module DriverModel := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.ModelA.
Module NativeBase := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.
Local Notation mem := (word->option byte).
Local Notation wz := (Z_to_bv 64).
Local Notation cut := GzVprintfPhasesA.gzv_msA.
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
Local Notation start := (cut 0x298 p rax sp gp tp u0 u1 u2 a0 c0 c1 c2 c3 c4 (wz (p+144)) (wz (shadow_of (p+136)))
  c7 a2 a1 w4 (wz (p+136)) (wz (p+48)) w11 u3 u4 u5 u6 F fx mx).

Local Notation post := (GzipPrintfHeadEntryA.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d).
Local Notation pin mm := (GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA mm tp).
Local Notation pre := (E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r canary).
Local Notation saved mf gy fy := (E.state resv (fun g=>gz_size g<>0) ra sp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L R m d LB bs FK
  p g lo B A VA fmt slots args r T mf sx dx lib gy fy Rx).


Local Notation body_op := (fun hk=>GzVprintfPhasesA.gzv_bodyA hk gx out r).
Local Notation tail_op gy := (fun hk=>GzPrintf_m.gzv_tail hk gy r).
Local Notation model op := (I.implMDA Rx (ZHooksS.zliftS (DriverModel.amallocD resv) DriverModel.afreeD ZHooksD.G0 op dx) sx post).
Local Notation avail mf gy := (GzVprintfPhasesA.gzv_inlive mf dx lib gy r).
Local Notation updated mf fy := (Native.formatted sp p ps r mx dx lib gx mf fy).
Local Notation guard := ((r=?0) || (gz_size gx<=?r))%bool.
Local Notation at_tail v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 Ft fy mf := (cut 0x40c p (wz (AddrAS.f_gzvprintf+0x338))
  sp gp tp v0 v1 v2 a0 (wz r) e1 e2 e3 e4 e5 e6 e7 a2 a1 w4 x6 (wz (p+144)) (wz (shadow_of (p+144))) v3 v4 v5 v6 Ft fy mf).

Theorem run : pre -> pin m -> saved mx gx fx -> 0<=T ->
  (forall v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 Ft fy mf gy, saved mf gy fy -> 0<r<gz_size gy -> avail mf gy ->
     model (tail_op gy) (at_tail v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 Ft fy mf)) ->
  model body_op start.
Proof.
  intros input pinned at_format ticks tail.
  assert (prepared : forall mf fy, updated mf fy -> exists gy, saved mf gy fy /\ gz_size gy=gz_size gx /\
      (body_op (ZHooksS.hooksS ZHooksD.G0)=if guard then ZIface.sret (0,gy) else tail_op gy (ZHooksS.hooksS ZHooksD.G0)) /\
      (0<r<gz_size gx -> avail mf gy)).
  { intros mf fy effect. destruct (GzipPrintfOutputA.handle input at_format effect) as (gy & wh & size & self & blocks & position & program & live).
    exists gy. split; [|exact (conj size (conj (program _ _) live))].
    pose proof at_format as (_ & _ & _ & sz & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & bound & _).
    eapply GzipPrintfFormatEffectsA.restore; [exact input|exact at_format|exact pinned|exact ticks|exact effect|exact wh
      |now rewrite size|exact self|exact blocks|lia]. }
  eapply GzipPrintfMiddleA.run;[exact input|exact pinned|exact at_format| |].
  - intros v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 v3 v4 v5 v6 Ft fy mf effect stop.
    destruct (prepared mf fy effect) as (gy & after & size & program & _).
    assert (test:guard=true) by (rewrite Bool.orb_true_iff,Z.eqb_eq,Z.leb_le;exact stop).
    apply (ZliftSKitA.zliftS_idleA (DriverModel.amallocD resv) DriverModel.afreeD Rx _ ZHooksD.G0 _ (0,gy) dx sx).
    + cbv beta. now rewrite program,test.
    + apply evtF_done. pose proof after as (_ & _ & wh & _ & cp & bk & lk & _).
      unfold GzipPrintfHeadEntryA.post,GzVprintfSA.gzv_postA.
      exists v0,v1,v2,e1,e2,e3,e4,e5,e6,e7,v3,v4,v5,v6,Ft,fy,mf,lib. split;[reflexivity|].
      split;[exact cp|]. split;[exact bk|]. split;[exact lk|]. eapply GzVprintfTailA.gzv_tl_ahandleA;exact wh.
  - intros v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 Ft fy mf effect fits.
    destruct (prepared mf fy effect) as (gy & after & size & program & live).
    assert (test:guard=false) by (rewrite Bool.orb_false_iff,Z.eqb_neq,Z.leb_gt;lia).
    eapply GzipPrintfHeadCompA.same_run with (two:=tail_op gy); [cbv beta; now rewrite program,test|].
    eapply tail; [exact after|now rewrite size|exact (live fits)].
Qed.
End Middle.
