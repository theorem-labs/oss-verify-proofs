(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipQuery Require InspectCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Strings.String.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge SysStep Walk ITree Nodes Decode Arr FP RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
#[local] Abbreviation mfSA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmKitPA.mfSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LblNoDupA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzRepsCAU GzStateAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferHeapPostAU BufferMachineAU GzErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBufferS.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl2 GzReadOperationsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmGzLeafRetStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrQueryAU.
Section Eof.
  Context {rc:runConstT}.
  Lemma eof_call_frame F FB RNG (d:DS) (s:PStateA) (m:mem) c sv slot g pv
      (Q:machine_state->Prop) (FR:bvmap 5 word) (fc:bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> 0<pv ->
    (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_gz g) -> nthN slot (pws c) 0=pv ->
    (forall (y11 y12 y13:word) m',
      (fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\ (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m') ->
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' -> -2^31<=GzqS.gzeof_m g<2^31 ->
      munch [(ac_s1 F-16,ac_s1 F)] m m' ->
      ExecF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (GzqS.gzeof_m g)) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAUS.f_gzeof) fc None m (seg_rom psegsAUS)).
  Proof.
    intros AOK ESP BK LSV FPA MC (lo & mid & DF) DK DI PV SL HPG PWS K.
    destruct (DriverAstrQueryAU.query F FB RNG d s m c lo mid sv slot g pv AOK ESP BK LSV FPA MC DF DK DI SL HPG PWS ltac:(lia))
      as ((MI & S1R & STK & LDEP & ALO & RLO & RIMG & EOFC & TELLC & ERRC & SHB & GZB & GZF & PVB) & RET).
    unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmGzLeafRetStmtSA.GZLEAF_DEPTH_A in LDEP, PVB, RET.
    assert (U2 : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.MState.unsigned_lit (ac_s1 F) S1R).
    assert (S32 : -2^31 <= GzqS.gzeof_m g < 2^31).
    { pose proof EOFC as (_ & _ & _ & S32P & _). unfold GzStateS.gz_s32 in S32P.
      unfold GzqS.gzeof_m. match goal with |- context [if ?b then _ else _] => destruct b end; lia. }
    eapply (@InspectCombined.eof rc RNG Q pv
              (GzStateS.gz_mode g) (GzStateS.gz_past g) (ac_lo F) m FR fc).
    - exact MI.
    - rewrite U2. exact STK.
    - rewrite U2. exact LDEP.
    - exact ALO.
    - rewrite U2. exact RLO.
    - exact RIMG.
    - right. rewrite U2. exact (conj EOFC (conj SHB (conj GZB (conj GZF (or_introl (proj1 PVB)))))).
    - intros m' y11 y12 y13 MU WM MI' STK'.
      rewrite U2 in MU, STK'.
      destruct (RET m' MU WM MI' STK') as (MC' & DF' & DK' & PR').
      rewrite (SAU_A54_cl2.eof_val54 pv g ltac:(lia)).
      apply (K y11 y12 y13 m').
      + exact (conj FPA (conj MC' (conj (ex_intro _ lo (ex_intro _ mid DF')) DK'))).
      + exact PR'.
      + exact S32.
      + exact MU.
  Qed.
  Lemma eof_call F FB RNG (d:DS) (s:PStateA) (m:mem) c sv slot g pv
      (Q:machine_state->Prop) (FR:bvmap 5 word) (fc:bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31:word) :
    actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m -> dinv d -> 0<pv ->
    (slot<16)%N -> h_p (nthN slot (d_h d) h_empty)=Some (ZO_gz g) -> nthN slot (pws c) 0=pv ->
    (forall (y11 y12 y13:word) m',
      (fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m' c /\ (exists lo mid,dframeA F FB lo mid sv m') /\ dfkA FB m') ->
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' -> -2^31<=GzqS.gzeof_m g<2^31 ->
      ExecF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz (GzqS.gzeof_m g)) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz pv) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
          FR (wz AddrAUS.f_gzeof) fc None m (seg_rom psegsAUS)).
  Proof.
    intros. eapply eof_call_frame;try eassumption.
    intros. eauto.
  Qed.
End Eof.
