(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZSerDI ZSerS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
  Ltac premise n T :=
    lazymatch n with
    | O => lazymatch T with ?A -> _ => exact A end
    | S ?k => lazymatch T with _ -> ?B => premise k B end
    end.

Section Slot.
  Context {rc : runConstT}.
  Variables (F:actxA) (FB:Z) (RNG:footprint) (d:DS) (s:PStateA) (c:vmc) (sv:list word) (off:Z).
  Local Notation k := (off/8).
  Definition at_slot (m:mem) (sb:bv 8) (w:word) := LK.arm_slotA librep hp AI F FB RNG d s m c sv off k [C4 w] [sb].
  Hypothesis OK : actx_okA F.
  Hypothesis ESP : ac_sp F=ac_s1 F+SAU_DS_FRAME.
  Hypothesis BK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024).
  Hypothesis F64 : FB mod 64=0.
  Hypothesis LSV : length sv=13%nat.
  Hypothesis SLOT : LK.slot_okA off 4 k 1.
  Lemma open_slot m :
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c ->
    (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m ->
    exists sb w, at_slot m sb w.
  Proof. exact (LK.arm_slot_open4A librep hp AI F FB RNG d s m c sv off k SLOT). Qed.
  Lemma cells m sb w : at_slot m sb w ->
    mem_inv psegsAUS m /\ rw_cells psegsAUS m (shadow_of FB+k) [C1 sb] /\ rw_cells psegsAUS m (FB+off) [C4 w]
    /\ ExecF.rng RNG (shadow_of FB+k) 1 /\ ExecF.rng RNG (FB+off) 4.
  Proof.
    intros EE. destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE) as (FP & MC & MI & GS & RL & RS).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG d s m c off 4 k 1 SLOT FP MC) as (R1 & R2).
    exact (conj MI (conj RS (conj RL (conj R2 R1)))).
  Qed.
  Lemma shadow m m' sb sb' w : at_slot m sb w ->
    munch [(shadow_of FB+k,shadow_of FB+k+1)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
    rw_cells psegsAUS m' (shadow_of FB+k) [C1 sb'] ->
    at_slot m' sb' w /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof.
    intros EE MU WM MI C.
    exact (LK.arm_slot_shA librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(operation_cell) ltac:(operation_cell)
      F FB RNG d s m m' c sv off k [C4 w] [sb] [sb'] OK ESP BK F64 LSV SLOT EE MU WM MI C eq_refl).
  Qed.
  Lemma store_preserves_frame m m' sb w w' : at_slot m sb w ->
    munch [(FB+off,FB+off+4)] m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' -> rw_cells psegsAUS m' (FB+off) [C4 w'] ->
    at_slot m' sb w' /\ presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m'.
  Proof.
    intros EE MU WM MI C.
    exact (LK.arm_slot_locA librep hp AI ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(DriverAstrCallsAU.operation_frame) ltac:(operation_cell) ltac:(operation_cell)
      F FB RNG d s m m' c sv off k [C4 w] [C4 w'] [sb] OK ESP BK F64 LSV SLOT EE MU WM MI C eq_refl).
  Qed.
  Lemma close_slot m w : nth (Z.to_nat k) SAU_DS_SHPAT 0 = -8 -> at_slot m (Z_to_bv 8 (-8)) w ->
    fpA F RNG /\ MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c /\ (exists ll mid,dframeA F FB ll mid sv m) /\ dfkA FB m.
  Proof. intros E EE. rewrite <- E in EE. exact (LK.arm_slot_close1A librep hp AI F FB RNG d s m c sv off k [C4 w] SLOT EE). Qed.
End Slot.
