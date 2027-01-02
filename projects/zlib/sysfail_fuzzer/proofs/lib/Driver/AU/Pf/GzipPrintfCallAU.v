(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Walk Arr Cells Frame Mem Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState KitFacts VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA A_zallocA LibRepA ArmFrameKitSA AFpZoneSAU KeepDefsSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit RtCellsHeapA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzStateS GzPrintf_m GzipPrintfFormats GzipPrintfRegisters GzipPrintfStrings.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS GzPutArmsS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfNoteAU GzipPrintfStringAU GzipPrintfDispatchAU GzipPrintfPrepareAU SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Module Impl := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.
Module Zone := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.
Module Region := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.
Module P := GzipPrintfPrefixAU.
Module I := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.
Module Heap := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation lr := LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation invariant := KeepDefsSAU.astr_okSAU.
Local Notation state := GzipPrintfNoteAU.state.
Local Notation frame FB lo mid sv := (CB 96 lo :: C8 (wz FB) :: CB 16 mid :: map C8 sv).

Module Dispatch := GzipPrintfDispatchAU.
Module Reg := GzipPrintfRegisters.
Module State := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.SAU_A53_state.
Local Notation faddr := GzipPrintfFormats.AU.address.
Local Notation lift resv := (ZHooksS.zliftS (amallocD resv) afreeD ZHooksD.G0).
Definition model {rc:runConstT} resv g k n raw width :=
  lift resv (fun hk=>GzPrintf_m.gzprintf_x hk g (GzPrintfArmS.pf_fmt k)
    (GzPrintfArmS.pf_args k n (GzPutArmsS.cstr_before_nul raw) width)).
Definition stored slot hn g (d:DS) :=
  sd_h d (set_nthN slot (d_h d) {|h_kind:=K_GZ;h_p:=Some (ZO_gz g);h_n:=hn|}).

Section Native.
  Context {rc:runConstT}.
  Variable resv:list (Z*Z).
  Variables (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc)
    (lo mid:list BvBase.byte) (sv:list word) (slot:N) (hn pv:Z) (g:GzStateS.gzst)
    (k n width ptr:Z) (raw:list Z).
  Local Notation regs link u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 :=
    (arm_regsSAU F FB (wz k) link (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7
       (wz pv) (wz width) (wz (FB+128)) (wz n) (wz ptr) (wz (V_A F)) u3 u4 u5 u6).
  Definition post (v: Z*GzStateS.gzst*DS) sx Rx ms :=
    let '((ret,gx),dx) := v in
    Zone.fpk (ac_L F) R Rx /\ -2^31<=ret<2^31 /\
    exists ra q0 q1 q2 b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6 fr fc mx cx lox midx,
      ms=MS (regs ra q0 q1 q2 (wz ret) b1 b2 b3 b4 b5 b6 b7 q3 q4 q5 q6)
         fr (wz (Dispatch.return_address (Z.to_N k))) fc None mx (seg_rom psegsAUS) /\ frm0 fc /\
      state F FB Rx (stored slot hn gx dx) sx mx cx lox midx sv /\ dinv (stored slot hn gx dx) /\
      nthN slot (d_h (stored slot hn gx dx)) h_empty={|h_kind:=K_GZ;h_p:=Some (ZO_gz gx);h_n:=hn|} /\
      nthN slot (pws cx) 0=pv /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\
      mfSA 16 d (stored slot hn gx dx) /\ invariant mx.

  Definition site := forall (u0 u1 u2 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6:word) fr fc,
    State.ctx53 resv F FB sv -> state F FB R d s m c lo mid sv -> dinv d -> gz_roomSAU d ->
    d_alloc_n d+42<2^31 -> DriverRuntimeKitA.kit m -> frm0 fc ->
    (slot<16)%N -> nthN slot (d_h d) h_empty={|h_kind:=K_GZ;h_p:=Some (ZO_gz g);h_n:=hn|} ->
    nthN slot (pws c) 0=pv -> hp (Some (ZO_gz g)) pv -> 0<pv<2^64 ->
    0<=k<9 -> 0<=n<2^32 -> 0<=width<=GzPrintfArmS.ASTR_MAX ->
    GzipPrintfStringAU.data (Some raw) d c m ptr ->
    GzipPrintfStrings.precision_memory psegsAUS m AddrAUS.d_sc_astr -> invariant m ->
    Reg.registers (Z.to_N k) n ptr AddrAUS.d_sc_astr width b2 b3 b4 ->
    Impl.implMDA R (model resv g (Z.to_N k) n raw width d) s post
       (MS (regs (wz (Dispatch.return_address (Z.to_N k))) u0 u1 u2 (wz pv)
               (wz (faddr (Z.to_N k))) b2 b3 b4 b5 b6 b7 u3 u4 u5 u6)
          fr (wz AddrAUS.f_gzprintf) fc None m (seg_rom psegsAUS)).
End Native.

Definition native {rc:runConstT} resv := forall F FB R d s m c lo mid sv slot hn pv g k n width ptr raw,
  site resv F FB R d s m c lo mid sv slot hn pv g k n width ptr raw.
