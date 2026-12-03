(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Arr Image Mem Cells Frame RunConst Walk Tac ZBridge SysStep ITree Nodes Decode FP AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA.Sp Require Import FpKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg LayoutA ShadowA StackA RTlsA SASpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ProgramInputA LocalCursorA LibRepA ASpPresSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzipSettingsBranchA GzipSettingsNoteA GzipSettingsLevelA GzipSettingsStrategyA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
Module U := U_u8.
Module B := GzipSettingsBranchA.
Module N := GzipSettingsNoteA.
Definition next (c : vmc) := set_pc c (U.u8_pc c).
Definition arg (c : vmc) (p : list BvBase.byte) modulus := U.u8_val c p mod modulus - 2.

Section Driver.
  Context {rc:runConstT}.
  Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (s : PStateA) (lo mid : list BvBase.byte) (sv : list word).
  Local Notation st d m c := (N.state F FB R d s m c lo mid sv).
  Local Notation pres m m' := (presFA AI (arm_ctxA F FB) (winArmSA F FB) m m').
  Variables (OK : actx_okA F) (SP : ac_sp F = ac_s1 F + SA_DS_FRAME)
    (BK : ABase.ablk FB (FB+1024)) (LS : length sv = 13%nat).
  Local Lemma advance d m dcell (c:vmc) :
    st d m c -> 0 < zlength (d_prog d) ->
    VmCells.VAT psegsAS dcell (V_A F) (next c) ->
    munch [(V_A F+16,V_A F+24)] m dcell -> wmono psegsAS m dcell -> mem_inv psegsAS dcell ->
    d_pc d <= U.u8_pc c <= d_fe d /\ st (sd_pc d (U.u8_pc c)) dcell (next c) /\ pres m dcell.
  Proof.
    intros (FP & MC & DF & FK) PL VT MU WM MI.
    destruct (ProgramInputA.available LR HP AI F FB R d s m c OK SP BK FP MC PL)
      as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & REL & WF).
    pose proof REL as (_ & _ & PC & _ & FE & _). pose proof (vw_cur _ WF) as bound.
    assert (B : d_pc d <= U.u8_pc c <= d_fe d) by (unfold U.u8_pc; destruct (Z.ltb_spec (mv_pc c) (mv_frame_end c)); lia).
    assert (W : munch (LocalCursorA.writes F 0) m dcell).
    { eapply munch_weaken; [|exact MU]. intros x H. simpl in H |- *. tauto. }
    destruct (LocalCursorA.advance LR HP AI ltac:(operation_frame) ltac:(operation_frame) ltac:(operation_frame)
      ltac:(operation_frame) ltac:(operation_frame) F FB R d s m dcell c sv lo mid (U.u8_pc c) 0
      OK SP BK LS MC DF FK ltac:(lia) B VT W WM MI) as (MC' & DF' & FK' & PR).
    exact (conj B (conj (conj FP (conj MC' (conj DF' FK'))) PR)).
  Qed.


  Definition post d c m pv (ms : machine_state) :=
    let p := to_bytes (d_prog d) in
    let l := arg c p 14 in let strategy := arg (next c) p 9 in
    let c' := next (next c) in let d' := sd_pc d (mv_pc c') in
    exists m' fr fc,
      st d' m' c' /\ pres m m' /\ d_pc d <= mv_pc c' <= d_fe d /\
      frm0 fc /\
      if pv =? 0 then
        exists (link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r7 r8 s9 s10 t3 t4 t5 t6 : word), ms = MS (arm_regsSA F FB (wz 2) link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
          a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) r7 r8 s9 s10 (wz SHB) t3 t4 t5 t6)
          fr (wz SA_DEPI) fc None m' (seg_rom psegsAS)
      else exists (t0 t1 t2 a3 a4 a5 a6 a7 s9 s10 t3 t4 t5 t6 : word), ms = MS (arm_regsSA F FB (wz (FB+288)) (wz B.params_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
          (wz pv) (wz l) (wz strategy) a3 a4 a5 a6 a7 (wz pv) (wz l) (wz strategy) s9 s10 (wz SHB) t3 t4 t5 t6)
          fr (wz AddrAS.f_gzsetparams) fc None m' (seg_rom psegsAS).

  Theorem read (d:DS) c m pv ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 fr fc :
    st d m c -> 0 < zlength (d_prog d) -> 0 <= pv < 2^64 -> frm0 fc ->
    ExecF.evtF psegsAS R (post d c m pv)
      (MS (arm_regsSA F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
        (wz pv) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz SHB) t3 t4 t5 t6)
        fr (wz B.lookup_return) fc None m (seg_rom psegsAS)).
  Proof.
    intros (FP & MC & DF & FK) PL PV FRM. set (bytes := to_bytes (d_prog d)) in *.
    set (d1 := sd_pc d (U.u8_pc c)). set (c1 := next c).
    assert (P1 : 0 < zlength (d_prog d1)) by exact PL.
    unfold arm_regsSA.
    destruct (ProgramInputA.available LR HP AI F FB R d s m c OK SP BK FP MC PL)
      as (VT & P & MI & PRE & _ & _ & _ & _ & _ & PL0 & _ & SV & PS & VR & PR & _ & _ & _ & FV & FVS & RP & RPS & _). fold bytes in P, PRE.
    eapply (GzipSettingsLevelA.read _ R (V_A F) c bytes); try eassumption.
    intros m1 b0 b4 b5 choice -> VT1 P1' MI1 _ _ MU1 WM1.
    destruct (advance d m m1 c (conj FP (conj MC (conj DF FK))) PL VT1 MU1 WM1 MI1) as (B1 & ST1 & PR1).
    pose proof ST1 as (_ & MC1 & DF1 & FK1).
    destruct (ProgramInputA.available LR HP AI F FB R d1 s m1 c1 OK SP BK FP MC1 P1)
      as (VT' & P' & MI' & PRE' & _ & _ & _ & _ & _ & PL' & _ & SV' & PS' & VR' & PR' & _ & _ & _ & FV' & FVS' & RP' & RPS' & _).
    change (to_bytes (d_prog d1)) with bytes in P', PRE'.
    eapply (GzipSettingsStrategyA.read _ R (V_A F) c1 bytes); try eassumption.
    intros m2 j0 j1 j2 j3 choice -> VT2 P2 MI2 _ _ MU2 WM2.
    destruct (advance d1 m1 m2 c1 ST1 P1 VT2 MU2 WM2 MI2) as (B2 & (_ & MC2 & DF2 & FK2) & PR2).
    assert (kept : pres m m2) by (eapply ASpPresSA.presFA_trans; [exact PR1|exact PR2]).
    assert (range : d_pc d <= U.u8_pc c1 <= d_fe d) by (unfold d1 in B2; cbn in B2; lia).
    assert (ST : st (sd_pc d (U.u8_pc c1)) m2 (next c1)).
    { replace (sd_pc d (U.u8_pc c1)) with (sd_pc d1 (U.u8_pc c1)) by (unfold d1; destruct d; reflexivity).
      exact (conj FP (conj MC2 (conj DF2 FK2))). }
    set (l := arg c bytes 14). set (strategy := arg c1 bytes 9).
    eapply B.dispatch; [exact PV| |].
    - intro null. apply ExecF.evtF_done. unfold post. fold bytes c1. change (mv_pc (next c1)) with (U.u8_pc c1).
      exists m2, fr, fc. split; [exact ST|]. split; [exact kept|]. split; [exact range|]. split; [exact FRM|].
      rewrite (proj2 (Z.eqb_eq pv 0) null). repeat match goal with |- ex _ => eexists end. reflexivity.
    - intros nz scratch. apply ExecF.evtF_done. unfold post. fold bytes c1. change (mv_pc (next c1)) with (U.u8_pc c1).
      exists m2, fr, fc. split; [exact ST|]. split; [exact kept|]. split; [exact range|]. split; [exact FRM|].
      rewrite (proj2 (Z.eqb_neq pv 0) nz). repeat match goal with |- ex _ => eexists end. reflexivity.
  Qed.
End Driver.
