(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Api14.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AMalloc_iface AFake_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SA_A50_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation ctx50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.ctx50.
#[local] Abbreviation st50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_proof.st50.
#[local] Abbreviation out_mid50 := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_mid50.
Local Notation wz z := (Z_to_bv 64 z).

Tactic Notation "dbgO" string(tag) := idtac tag; match goal with |- ?G => idtac G end.

Section OUT50cl.
  Context {rc : runConstT}.
  Variable RESV : list (Z * Z).
  Variable librep : mem -> DS -> list Z -> list ablk3 -> list ablk3 -> Prop.
  Variable hp : option zobj -> Z -> Prop.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Hypothesis KEEPO50 : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m m1 : mem) (c : vmc),
    actx_okA F -> ac_sp F = ac_s1 F + SA_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB + OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFake_iface.fk_fsize SA_DS_FKC) ->
    fpA F RNG -> MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m c -> dfkA FB m ->
    munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
    MemInvAc librep hp AI (arm_ctxA F FB) RNG d s m1 c /\ dfkA FB m1
    /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.

   
  Theorem OUT50_cl : forall (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA) (m : mem)
      (lo mid : list byte) (sv : list word),
    ctx50 RESV F FB sv -> fpA F RNG -> MemInvA librep hp AI (arm_ctxA F FB) RNG d s m -> dframeA F FB lo mid sv m -> dfkA FB m ->
    exists w0 : word,
      mem_inv psegsAS m /\ rw_cells psegsAS m (ac_s1 F + 112) [C8 w0]
      /\ forall m1 : mem, munch [(ac_s1 F + 112, ac_s1 F + 120)] m m1 -> wmono psegsAS m m1 -> mem_inv psegsAS m1 ->
           rw_cells psegsAS m1 (ac_s1 F + 112) [C8 (wz 0)] ->
           st50 librep hp AI F FB RNG d s m1 sv (wz 0) /\ presFA AI (arm_ctxA F FB) (winArmSA F FB) m m1.
  Proof.
    intros F FB RNG d s m lo mid sv CTX FPA (c & MC) DF DK.
    pose proof CTX as (AOK & ESP & BK & LSV & RSV).
    pose proof MC as MC2.
    destruct MC2 as (LA & LBL & errv & V0 & REL0 & WF0 & CH0 & SCR & HP & LR & AEF & SO & PAY & CFG & IB1 & IB2 & IB3 & ERR
                     & SPC & MI0 & REST).
    exists (le_bytes_to_word (firstn 8 (skipn 8 mid))).
    split; [exact MI0|].
    split; [exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_cell50 F FB lo mid sv m DF)|].
    intros m1 MU WM MI1 C1.
    destruct (KEEPO50 F FB RNG d s m m1 c AOK ESP BK FPA MC DK MU WM MI1) as (MC1 & DK1 & PR1).
    split; [| exact PR1].
    exists c.
    assert (DF1 : dframeA F FB lo (out_mid50 mid (wz 0)) sv m1).
    { first [ eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_frame.out_frame50 F FB lo mid sv m m1 _ (wz 0) LSV DF MU WM)
            | dbgO "OUT_FRAME_U"; fail 1 ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; dbgO "OUT_FRAME_L"; fail 1) ].
      - first [ (cbn [disjoint_from fst snd]; repeat (split; [lia|]); exact I)
              | (simpl; repeat (split; [lia|]); exact I)
              | (cbn [disjoint_from fst snd]; dbgO "OUT_FRAME_R"; fail 1) ].
      - exact C1. }
    pose proof MC1 as MC3.
    destruct MC3 as (LA' & LBL' & errv' & V0' & REL0' & WF0' & CH0' & SCR' & HP' & LR' & AEF' & SO' & PAY' & CFG' & IB1' & IB2'
                     & IB3' & ERR' & SPC' & MI0' & STK0' & AUX' & RTC' & SZ0' & SW' & SHZV' & GLOB' & REST').
    first [ exact (conj FPA (conj MC1 (conj (conj (ex_intro _ lo (ex_intro _ (out_mid50 mid (wz 0)) DF1)) C1)
                     (conj DK1 (conj MI1 GLOB')))))
          | dbgO "OUT_ST"; fail 1 ].
  Qed.
End OUT50cl.
