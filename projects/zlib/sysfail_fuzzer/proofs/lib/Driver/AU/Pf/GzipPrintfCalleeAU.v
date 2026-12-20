(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfWrapperAU GzipWriterCompressionAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitNativeA GzipInitializeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfLinkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipPrint Require Spec.
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst MState Mem Step Frame Cells PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzVprintfSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfHeadFrameAU GzipPrintfHeadEntryAU GzipPrintfHeadAU
  GzipPrintfMiddleAU GzipPrintfContinuationAU GzipPrintfTailAU GzVprintfKitAU GzipPrintfHeadCallsAU GzipRuntimePinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzipPrintfFormats GzPrintf_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AciLocaleSAU.
Local Open Scope Z_scope.
Module E := GzipPrintfHeadFrameAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Local Notation wz := (Z_to_bv 64).
Local Notation lift resv := (ZHooksS.zliftS (ModelA.amallocD resv) ModelA.afreeD ZHooksD.G0).
Section Callee.
Context {rc:runConstT}.
Theorem run resv (comp:PinnedGzipCloseAU.compress resv) (init:PinnedGzipCloseAU.initialize resv)
  ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn :
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  let post := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  I.implMDA R (lift resv (fun hk=>GzPrintf_m.gzvprintf_x hk g (concat ps) r) d) st post
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).
Proof.
  intros input pin post. eapply (GzipPrintfHeadAU.run resv comp init);[exact input|exact pin|].
  intros rax u0 u1 u2 c0 c1 c2 c3 c4 c7 w4 w11 u3 u4 u5 u6 F' fy my sy dy bys gy Ry at_format slot valid.
  eapply GzipPrintfContinuationAU.run; [exact input|exact pin|exact at_format|exact slot|apply Z.leb_le;reflexivity|].
  intros v0 v1 v2 e1 e2 e3 e4 e5 e6 e7 x6 v3 v4 v5 v6 Ft ff mf gf after current_slot fits live.
  eapply (GzipPrintfTailAU.run resv comp); [exact input|exact pin|exact after|exact current_slot| |exact (proj1 fits)|exact (proj2 fits)|exact live].
  apply Mem.wa_unsigned. pose proof (GzipPrintfHeadCallsAU.data input after) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & size & _). lia.
Qed.

Theorem pinned resv (comp:PinnedGzipCloseAU.compress resv) (init:PinnedGzipCloseAU.initialize resv)
  ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m L R st d LB bs FK
  p g lo B A VA fmt slots args ps r cn :
  E.pre resv GzipPrintfFormats.format_result ra sp tp a0 a1 a2 fc m L R st d LB bs FK p g lo B A VA fmt slots args ps r cn ->
  GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU m tp ->
  let post := GzipPrintfHeadEntryAU.post ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 L LB bs FK lo B p m R g d in
  I.implMDA R (lift resv (fun hk=>GzPrintf_m.gzvprintf_x hk g (concat ps) r) d) st
    (fun res s R ms=>post res s R ms /\ GzipRuntimePinAU.pin psegsAUS AciLocaleSAU.LOCP_SAU (ms_mem ms) tp)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
      F (wz AddrAUS.f_gzvprintf) fc None m (seg_rom psegsAUS)).
Proof.
  intros input pin post. eapply GzVprintfKitAU.gzv_implMDA_thenA.
  - eapply (run resv comp init);[exact input|exact pin].
  - intros result sy Ry ms returned. apply evtF_done. split;[exact returned|].
    eapply GzipPrintfMiddleAU.return_pin;[exact input|exact pin|exact returned].
Qed.

Theorem linked resv (comp : PinnedGzipCloseAU.compress resv) (init : PinnedGzipCloseAU.initialize resv) :
  GzipPrint.Spec.contract (GzipPrintfLinkAU.image resv).
Proof.
  apply GzipPrintfLinkAU.lift. exact (pinned resv comp init).
Qed.
Theorem driver resv : GzipPrintfWrapperAU.inner resv.
Proof.
  apply GzipPrintfLinkAU.lower. exact (linked resv (GzipWriterCompressionAU.remaining resv)
    (GzipInitializeAU.initialize resv (GzipInitNativeA.initialize resv))).
Qed.
End Callee.
