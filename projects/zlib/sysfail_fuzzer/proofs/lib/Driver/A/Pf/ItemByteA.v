(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A49_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A49_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzStateS GzqS GzqM SysState SysAbsentOk.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A45_proof SA_A45_sites ItemFlagFrameA.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit FrameOccA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import StdioFilesA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA StackA ShadowWrA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_hsiteS ArmKit25SA AFpZoneSA LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sites Require hget0_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A54_cl SA_A37_proof SA_A37_tab_rng GzErrorCallA BufferSlotsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA SA_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require GzEntA LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.   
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

Local Notation librep := LibRepFullA.librepFullA.
Local Notation hp := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmReadKitSA ArmKitM1SA A_hsiteSA A_hsiteS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Section Buffer.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).
  Lemma choice_read : SA_A45_proof.RD45_stmt resv librep hp AI SA_A45_sites.io45.
  Proof.
    intros F FB RNG d0 d s m c sv zw bs (OK & ESP & BK & LSV & RSV)
      (FP & MC & ((lo & mid & DF) & CELL) & DK & MI0 & GS0) IO (ROOM & GZR & MF & DI & CAP).
    pose proof (actx_site_pushA F FB OK BK) as SITE.
    assert (PL : 0 < zlength (d_prog d)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF); exact (proj2 ROOM)).
    pose proof (ArmKitM1SA.rd_pre_ofA librep hp AI (arm_ctxA F FB) RNG d s m c SITE MC PL)
      as (WFC & PRE & RO & SHB0 & SZV & SZP & RV & RP & VIM & PLP).
    pose proof MC as MCo. apply MemInvAc_iff in MCo. destruct MCo as (LA & LBL & errv & MO).
    pose proof MO as (VAT & REL & WF & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & _).
    pose proof FP as (_ & _ & _ & _ & _ & FRV & FSV & _).
    destruct (ArmReadKitSA.prog_rngA librep hp AI (arm_ctxA F FB) RNG d s m c SITE MC PL) as (FPR & FPS).
    exists (to_bytes (d_prog d)). split.
    { unfold SA_A45_proof.rd_ok45. repeat first [assumption | split]. }
    assert (U0 : 0 <= U_u8.u8_val c (to_bytes (d_prog d)) < 256).
    { unfold U_u8.u8_val. destruct (mv_pc c <? mv_frame_end c); [apply USpTac.zbyte_at_range|lia]. }
    split; [exact U0|]. split. 
    { unfold A_hsiteSA.choiceDA.
      pose proof (A_hsiteSA.u8_simA hp _ _ d c REL WF) as (UV & _).
      destruct (A_hsiteS.u8DA d) as [b dd]. cbn [fst] in UV |- *. rewrite UV. reflexivity. }
    pose proof REL as (_ & _ & PC & _ & FE & _).
    rewrite (ArmReadKitSA.choice_stateA 17 d c PC FE). split; [destruct d; reflexivity|]. split; [reflexivity|].
    intros m' VAT' RO' MI' SV' SP' MU WM. pose proof (ArmReadKitSA.choice_pcA d c PC FE WF) as (R & MONO).
    assert (STEP : ArmKit25SA.prstep d (sd_pc d (U_u8.u8_pc c))).
    { rewrite <- (ArmReadKitSA.u8_stateA d c PC FE). apply ArmKit25SA.u8D_prstep. }
    destruct (ArmReadKitSA.ADV50 librep hp AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_frame) ltac:(operation_frame) F FB RNG d (sd_pc d (U_u8.u8_pc c)) s m m' c _ lo mid sv
      OK BK LSV FP MC DF DK MU WM MI' VAT'
      (ArmReadKitSA.vm_rel_sd_pcA _ _ _ d c _ REL) (ArmReadKitSA.vm_wf_sd_pcA d _ WF R)
      ltac:(unfold A_hsiteSA.dkeepA; destruct d; repeat split; reflexivity) STEP ESP)
      as (MC' & DF' & DK' & PR).
    pose proof (SA_A49_proof.minvc_mi_glob49 librep hp AI _ _ _ _ _ _ MC') as [M2 G2].
    assert (C1:rw_cells psegsAS m' (ac_s1 F+80) [C8 zw]).
    { eapply rw_cells_transport;[exact CELL|exact MU|exact WM|].
      pose proof (ArmReadKitSA.v_belowA F (actx_okA_site F OK)) as VL.
      pose proof OK as (_ & _ & STK & _). unfold ARM_STACK_A,SA_DS_FRAME in *.
      change (disjoint_from [(V_A F+16,V_A F+24)] (ac_s1 F+80) 8).
      cbn [disjoint_from]. unfold SA_V_SIZE in VL. split;[right;lia|exact I]. }
    split; [exact (conj FP (conj MC' (conj (conj (ex_intro _ lo (ex_intro _ mid DF')) C1) (conj DK' (conj M2 G2)))))|].
    split.
    { destruct IO as (BY & BA & BN). split;[|exact (conj BA BN)].
      eapply bytes_at_transport;[exact BY|exact MU|].
      change (AddrAS.img_hi <= V_A F) in VIM.
      unfold to_bytes;rewrite length_map;cbn [disjoint_from]. split;[left|exact I].
      assert (AddrAS.d_sc_io+32768<=AddrAS.img_hi) by (apply Z.leb_le;vm_compute;reflexivity);lia. }
    split; [exact PR|]. split; [exact ROOM|]. split; [exact GZR|]. split.
    - apply (ArmKitPA.mf_transA 0 0 d0 d _ MF); [|lia|lia].
      assert (EQ : U_u8.u8_pc c = (if d_pc d <? d_fe d then d_pc d + 1 else d_pc d))
        by (unfold U_u8.u8_pc; rewrite PC, FE; reflexivity).
      rewrite EQ. apply SA_A54_cl.mf_pc1_54. destruct MF; lia.
    - exact (conj (ArmReadKitSA.dinv_sd_pcA d _ DI R) CAP).
  Qed.

End Buffer.
