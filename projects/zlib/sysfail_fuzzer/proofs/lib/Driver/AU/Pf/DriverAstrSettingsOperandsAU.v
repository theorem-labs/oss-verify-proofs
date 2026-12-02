(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA StackA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipSettingsBranchAU DriverAstrSettingsNoteAU DriverAstrInputAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation LR := DriverAstrRepAU.rep.
Local Notation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Module U := U_u8.
Module B := GzipSettingsBranchAU.
Module N := DriverAstrSettingsNoteAU.
Definition next (c : vmc) := set_pc c (U.u8_pc c).
Definition arg (c : vmc) (p : list BvBase.byte) modulus := U.u8_val c p mod modulus - 2.

Section Driver.
  Context {rc:runConstT}.
  Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (s : PStateA) (lo mid : list BvBase.byte) (sv : list word).
  Local Notation st d m c := (N.state F FB R d s m c lo mid sv).
  Local Notation pres m m' := (presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m').
  Variables (OK : actx_okA F) (SP : ac_sp F = ac_s1 F + SAU_DS_FRAME)
    (BK : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024)) (LS : length sv = 13%nat).
  

  Definition post d c m pv (ms : machine_state) :=
    let p := to_bytes (d_prog d) in
    let l := arg c p 14 in let strategy := arg (next c) p 9 in
    let c' := next (next c) in let d' := sd_pc d (mv_pc c') in
    exists m' fr fc,
      st d' m' c' /\ pres m m' /\ d_pc d <= mv_pc c' <= d_fe d /\
      frm0 fc /\
      if pv =? 0 then
        exists (link t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 r7 r8 s9  t3 t4 t5 t6 : word), ms = MS (arm_regsSAU F FB (wz 2) link (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
          a0 a1 a2 a3 a4 a5 a6 a7 (wz pv) r7 r8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
          fr (wz SAU_DEPI) fc None m' (seg_rom psegsAUS)
      else exists (t0 t1 t2 a3 a4 a5 a6 a7 s9  t3 t4 t5 t6 : word), ms = MS (arm_regsSAU F FB (wz (FB+288)) (wz B.params_return) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
          (wz pv) (wz l) (wz strategy) a3 a4 a5 a6 a7 (wz pv) (wz l) (wz strategy) s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
          fr (wz AddrAUS.f_gzsetparams) fc None m' (seg_rom psegsAUS).

  Theorem read (d:DS) c m pv ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9  t3 t4 t5 t6 fr fc :
    st d m c -> 0 < zlength (d_prog d) -> 0 <= pv < 2^64 -> frm0 fc ->
    ExecF.evtF psegsAUS R (post d c m pv)
      (MS (arm_regsSAU F FB (wz 2) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2
        (wz pv) a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
        fr (wz B.lookup_return) fc None m (seg_rom psegsAUS)).
  Proof.
    intros (FP & MC & DF & FK) PL PV FRM. set (bytes := to_bytes (d_prog d)) in *.
    set (d1 := sd_pc d (U.u8_pc c)). set (c1 := next c).
    assert (P1 : 0 < zlength (d_prog d1)) by exact PL.
    unfold arm_regsSAU, B.lookup_return. do 3 zstep.
    eapply ExecF.evtF_cut.
    { eapply (DriverAstrInputAU.read_frame false F FB R d s m c sv lo mid); eassumption. }
    intros ms (u1 & u11 & u12 & u13 & u14 & u15 & u16 & u17 & m1 & -> & B1 & val1 & MC1 & DF1 & FK1 & _ & PR1).
    cbn [DriverAstrInputAU.value DriverAstrInputAU.cursor] in *. assert (ret1 : ret_pc (wz (addr! (AddrAUS.f_dsl_step+0x2a34))) = wz (addr! (AddrAUS.f_dsl_step+0x2a34))) by (apply bv_eq; vm_compute; reflexivity).
    rewrite ret1.
    do 3 zstep. eapply ExecF.evtF_cut.
    { eapply (DriverAstrInputAU.read_frame false F FB R d1 s m1 c1 sv lo mid); eassumption. }
    intros ms (v1 & v11 & v12 & v13 & v14 & v15 & v16 & v17 & m2 & -> & B2 & val2 & MC2 & DF2 & FK2 & _ & PR2).
    cbn [DriverAstrInputAU.value DriverAstrInputAU.cursor] in *. change (to_bytes (d_prog d1)) with bytes in *.
    assert (ret2 : ret_pc (wz (addr! (AddrAUS.f_dsl_step+0x2a40))) = wz B.choice_end) by (apply bv_eq; vm_compute; reflexivity).
    rewrite ret2.
    assert (kept : pres m m2) by (eapply ASpPresSAU.presFA_trans; [exact PR1|exact PR2]).
    assert (range : d_pc d <= U.u8_pc c1 <= d_fe d) by (unfold d1 in B2; cbn in B2; lia).
    assert (ST : st (sd_pc d (U.u8_pc c1)) m2 (next c1)).
    { replace (sd_pc d (U.u8_pc c1)) with (sd_pc d1 (U.u8_pc c1)) by (unfold d1; destruct d; reflexivity).
      exact (conj FP (conj MC2 (conj DF2 FK2))). }
    set (l := arg c bytes 14). set (strategy := arg c1 bytes 9).
    eapply B.dispatch; [exact PV|exact val1|exact val2| |].
    - intro null. apply ExecF.evtF_done. unfold post. fold bytes c1. change (mv_pc (next c1)) with (U.u8_pc c1).
      exists m2, fr, fc. split; [exact ST|]. split; [exact kept|]. split; [exact range|]. split; [exact FRM|].
      rewrite (proj2 (Z.eqb_eq pv 0) null). repeat match goal with |- ex _ => eexists end. reflexivity.
    - intros nz scratch. apply ExecF.evtF_done. unfold post. fold bytes c1. change (mv_pc (next c1)) with (U.u8_pc c1).
      exists m2, fr, fc. split; [exact ST|]. split; [exact kept|]. split; [exact range|]. split; [exact FRM|].
      rewrite (proj2 (Z.eqb_neq pv 0) nz). repeat match goal with |- ex _ => eexists end. reflexivity.
  Qed.
End Driver.
