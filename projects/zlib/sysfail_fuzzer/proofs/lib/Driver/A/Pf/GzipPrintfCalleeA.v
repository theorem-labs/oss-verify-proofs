(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfLinkA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Spec.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzVprintfSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipPrintfHeadFrameA GzipPrintfHeadEntryA GzipPrintfHeadA
  GzipPrintfMiddleA GzipPrintfContinuationA GzipPrintfTailA GzVprintfKitA GzipPrintfHeadCallsA GzipRuntimePinA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require PinnedGzipCloseA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AciLocaleSA.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameA.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Section Callee.
Context {rc:runConstT}.
Theorem run resv (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv)
  ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn :
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  let post := GzipPrintfHeadEntryA.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  I.implMDA R (lift resv (fun hk=>GzPrintf_m.gzvprintf_x hk g (concat ps) r) d) st post
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAS.f_gzvprintf) fc None m (seg_rom psegsAS)).
Proof.
  intros input pin post. eapply (GzipPrintfHeadA.run resv comp init);[exact input|exact pin|].
  intros rax u0 u1 u2 c0 c1 c2 c3 c4 c7 w4 w11 u3 u4 u5 u6 F' fy my sy dy bys gy Ry at_format valid.
  eapply GzipPrintfContinuationA.run; [exact input|exact pin|exact at_format|apply Z.leb_le;reflexivity|].
  intros v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 Ft ff mf gf after fits live.
  eapply (GzipPrintfTailA.run resv comp); [exact input|exact pin|exact after| |exact (proj1 fits)|exact (proj2 fits)|exact live].
  apply Mem.wa_unsigned. pose proof (GzipPrintfHeadCallsA.data input after) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & size & _). lia.
Qed.

Theorem pinned resv (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv)
  ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn :
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA m tp ->
  let post := GzipPrintfHeadEntryA.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  I.implMDA R (lift resv (fun hk=>GzPrintf_m.gzvprintf_x hk g (concat ps) r) d) st
    (fun res s R ms=>post res s R ms /\ GzipRuntimePinA.pin psegsAS AciLocaleSA.LOCP_SA (ms_mem ms) tp)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAS.f_gzvprintf) fc None m (seg_rom psegsAS)).
Proof.
  intros input pin post. eapply GzVprintfKitA.gzv_implMDA_thenA.
  - eapply (run resv comp init);[exact input|exact pin].
  - intros result sy Ry ms returned. apply evtF_done. split;[exact returned|].
    eapply GzipPrintfMiddleA.return_pin;[exact input|exact pin|exact returned].
Qed.

Theorem linked resv (comp : PinnedGzipCloseA.compress resv) (init : PinnedGzipCloseA.initialize resv) :
  GzipPrint.Spec.contract (GzipPrintfLinkA.image resv).
Proof.
  apply GzipPrintfLinkA.lift. exact (pinned resv comp init).
Qed.
End Callee.
