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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMapA GzStateBlkA GzqLeaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import GzHandleSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzStateAU GzqStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzqLeafPfAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA LblNoDupA GzSlotLeafSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmLocalKitSA ArmSlotCallSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.    
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation footprint := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.footprint.
#[local] Abbreviation gzst := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.GzStateS.gzst.
#[local] Abbreviation KGZ := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslZlibS.K_GZ.
#[local] Abbreviation wz z := (Z_to_bv 64 z).
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Module SC := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmSlotCallSA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA GzRepsCAU ZtRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require ZiRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA LibRepAP GzRhinvCAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation gz_defrep := GzRepsCAU.gz_defrepCA.
Local Notation gz_infrep := GzRepsCAU.gz_infrepCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrorCallAU.
Section ErrorCall.
  Context {rc : runConstT}.
  Lemma gzerror_value_call (F : actxA) (FB : Z) (RNG : footprint) (d : DS) (s : PStateA)
      (m : mem) (c : vmc) (sv : list word) (i : N) (g : gzst) (pv off : Z)
      (Q : machine_state -> Prop) (fr : bvmap 5 word) (fc : bv 32)
      (x1 x3 x4 x5 x6 x7 x8 x9 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word) :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB + 1024) -> FB mod 64 = 0 -> length sv = 13%nat ->
    dinv d -> 0 < pv -> (i < 16)%N -> h_p (nthN i (d_h d) h_empty) = Some (ZO_gz g) ->
    nthN i (pws c) 0 = pv ->
    off mod 8 = 0 -> LK.slot_okA off 4 (off / 8) 1 ->
    LK.arm_slotA librep hp AI F FB RNG d s m c sv off (off/8) [C4 (wz 0)] [Z_to_bv 8 4] ->
    (forall (m' : mem) (a0 y11 y12 y13 y14 y15 y16 : word),
        (exists msg, rw_cells psegsAUS m' (pv+128) [C8 (wz msg)] /\ 0<=msg<2^64 /\ a0=wz (GzqLeaf.gzerror_ret AddrAUS.d_gzlib____str__1 AddrAUS.d_gzlib____str__2 pv (GzStateS.gz_mode g) (GzStateS.gz_err g) msg)) ->
        -2^31 <= GzStateS.gz_err g < 2^31 ->
        LK.arm_slotA librep hp AI F FB RNG d s m' c sv off (off/8) [C4 (wz (GzStateS.gz_err g))] [Z_to_bv 8 4] ->
        presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' ->
        munch [(FB+off,FB+off+4);(ac_s1 F-16,ac_s1 F)] m m' ->
        ExecF.evtF psegsAUS RNG Q
          (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 a0 y11 y12 y13 y14 y15 y16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
             fr (ret_pc x1) fc None m' (seg_rom psegsAUS))) ->
    ExecF.evtF psegsAUS RNG Q
      (MS (mkR x1 (wz (ac_s1 F)) x3 x4 x5 x6 x7 x8 x9 (wz pv) (wz (FB + off)) x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
         fr (wz AddrAUS.f_gzerror) fc None m (seg_rom psegsAUS)).
  Proof.
    intros AOK ESP BK F64 LSV DI PV SL HG PW O8 SLOT EE POST.
    pose proof SLOT as BOUND. unfold LK.slot_okA, SAU_DS_LOC, SAU_DS_FKN in BOUND.
    destruct (LK.arm_slot_cellsA librep hp AI _ _ _ _ _ _ _ _ _ _ _ _ EE) as (FP & MC & MI & GS & RL & RS).
    destruct (LK.arm_slot_rngA librep hp AI F FB RNG d s m c off 4 (off/8) 1 SLOT FP MC) as (R1 & R2).
    destruct (LK.arm_slot_numA FB BK) as (N1 & N2 & N3 & N4).
    pose proof (LK.slot_bandsA FB BK) as (B1 & B2 & B3 & B4 & B5 & B6).
    pose proof AOK as (A32 & ALO & LOS & SPAB & AB47 & FR32 & INBUF & ATP & _).
    pose proof (@ATOP_lo rc) as AL. pose proof (@ATOP_hi rc) as AH.
    assert (I0 : 0 <= AddrAUS.img_hi) by (vm_compute; discriminate).
    destruct (GzErrorCallAU.handle_cells F FB RNG d s m c i g pv BK (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC)) DI PV SL HG PW)
      as ((msg & GC) & SHBK & GB & GF & PTOP & VALID & PAP & STK).
    pose proof GC as (_ & _ & _ & ES & _). unfold GzStateS.gz_s32 in ES.
    assert (S1B : ac_lo F + 4096 + 16 <= ac_s1 F /\ ac_s1 F + 224 = ac_sp F /\ 0 <= ac_s1 F /\ ac_s1 F < 2 ^ 64).
    { unfold ARM_STACK_A, SAU_DS_FRAME in *. lia. }
    destruct S1B as (S1a & S1b & S1c & S1d).
    assert (US : bv_unsigned (wz (ac_s1 F)) = ac_s1 F) by (apply Mem.wa_unsigned; lia).
    destruct (stk_split psegsAUS m (ac_lo F) (ac_s1 F) (ac_sp F) STK ltac:(lia)) as (STL & STU).
    assert (P0 : (pv =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (Q0 : (FB + off =? 0) = false) by (apply Z.eqb_neq; lia).
    assert (NZ : nshz (FB + off) 4 = 1%nat).
    { unfold nshz. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
      assert (E : (FB + off + 4 - 1) / 8 = (FB + off) / 8) by (clear - F64 O8; Z.div_mod_to_equations; lia).
      rewrite E. replace ((FB + off) / 8 - (FB + off) / 8 + 1) with 1 by lia. reflexivity. }
    assert (ESH : shadow_of (FB + off) = shadow_of FB + off/8)
      by (rewrite !shadow_of_div; clear - F64 O8; Z.div_mod_to_equations; lia).
    assert (WSL : LK.slot_winA FB (FB + off) (FB + off + 4))
      by (unfold LK.slot_winA; left; unfold SAU_DS_LOC, SAU_DS_FKN; lia).
    eapply (GzqLeafPfAU.gzerror_stmtSAU_proof RNG _ pv (FB + off) (GzStateS.gz_mode g) (GzStateS.gz_err g) msg (ac_lo F) m fr fc); rewrite ?US.
    - exact MI.
    - exact STL.
    - lia.
    - lia.
    - destruct FP as (FP1 & _). eapply ExecF.rng_sub; [exact FP1|lia|lia].
    - exact (proj1 (proj2 (proj2 FP))).
    - right. split; [exact GC|]. split; [exact SHBK|]. split; [exact GB|]. split; [exact GF|]. left. lia.
    - right. split; [lia|]. split; [lia|]. split; [exists (wz 0); exact RL|].
      split; [clear - F64 O8; Z.div_mod_to_equations; lia|].
      split; [apply LK.shz_scope4A; [exact F64|exact O8|lia|lia|exact RS]|].
      split; [unfold amem_rng, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.KLS, OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.AIMG_HI, HIGHMEM_LO, SHB in *; lia|].
      split; [exact R1|]. split; [rewrite ESH, NZ; exact R2|].
      split; [destruct (PAP _ _ WSL) as [X|X]; [left;lia|right;lia]|]. left. lia.
    - intros m' y11 y12 y13 y14 y15 y16 NST. unfold GzqLeaf.gzerror_stores in NST.
      rewrite P0, Q0 in NST. change (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) && true = false) in NST.
      change (GzqLeaf.gz_mode_ok (GzStateS.gz_mode g) = true) in VALID.
      rewrite VALID in NST. discriminate.
    - intros m' y11 y12 y13 y14 y15 y16 ST RLS MU WM MI' STK'. rewrite ?US in *.
      destruct (SC.arm_slot_call2A librep hp AI ltac:(first [DriverAstrCallsAU.operation_frame |operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame |operation_cell])
                ltac:(first [DriverAstrCallsAU.operation_frame |operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame |operation_cell]) ltac:(first [DriverAstrCallsAU.operation_frame |operation_cell])
                F FB RNG d s m m' c sv off (off/8) [C4 (wz 0)] [C4 (wz (GzStateS.gz_err g))]
                [Z_to_bv 8 4] (ac_s1 F - 16) (ac_s1 F) AOK ESP BK F64 LSV SLOT EE
                ltac:(lia) ltac:(lia) ltac:(lia) MU WM MI' STK' RLS eq_refl) as (SL' & PR).
      apply POST; try assumption. exists msg. destruct GC as (_ & _ & _ & _ & MR & _ & _ & CM).
      split;[|split;[exact MR|reflexivity]]. eapply rw_cells_transport;[exact CM|exact MU|exact WM|].
      destruct (PAP _ _ WSL) as [HA|HA];cbn [disjoint_from cells_size csize];repeat split;first [left;lia|right;lia|exact I].

  Qed.
End ErrorCall.
