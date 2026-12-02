(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFileBindingsAU DriverAstrFileHandleAU DriverAstrFileNoteAU DriverAstrFileStackAU DriverAstrFileTakeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS ArmFrameKitSA ArmNoteRetStmtSA ArmNoteRetSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGzqS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCfgArmsS.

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

Local Notation librep := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileWalkAU FileJoinAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileSourceSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A29_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA A_u16f A_vop_libA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import Startup_kit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ArmFrameKitSA A_take ShadowKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmKitM1SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_take H_stage.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileHeapAU RealOutFrameAU RealHandleAU SAU_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require FileTakeModelA SA_A28_proof.
Module AKM:=ArmKitM1SA. Module O:=SA_A28_proof.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileBindingsAU FileNoteAU FileTakeAU FileBoundAU FileStackAU FileHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import FileHandleSpecAU FileSourceSpecAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Local Notation fpk := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk.
Local Notation implMDA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Local Notation join := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileJoinAU.join29 librep hp AI DriverAstrFileBindingsAU.set_call DriverAstrFileBindingsAU.digest_call DriverAstrFileNoteAU.note_call).
Section Sources.
Context {rc:runConstT}.
  Lemma take29 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d1 : DS) (s : PStateA) (m0 m1 : mem) (c1 : vmc)
      (sv : list word) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d1 s m1 c1 sv -> fpk (ac_L F) RNG0 RNG -> room29 d0 0 d1 -> frm0 fc ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m1 ->
    implMDA RNG (bindD (bindD (dsl_take OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz SC_FILE) (fun e => ret (Some e)))
                       (fun po => fset_tail29 0%N po) d1) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postSAU librep hp AI F FB 29%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 0) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz SA29_TAKE) fc None m1 (seg_rom psegsAUS)).
  Proof.
    intros F FB RNG0 RNG d0 d1 s m0 m1 c1 sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc
           CTX S1 FK0 RM1 FRM PR0.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_bindD_cps.
    apply implMDA_prefix29j. unfold arm_regsSAU.
    destruct (DriverAstrFileStackAU.cell F FB RNG d1 s m1 c1 sv 112 CTX S1 ltac:(lia)) as (BR & _).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.take;[exact BR|].
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD29.
    { eapply (DriverAstrFileTakeAU.take_call F FB RNG d0 d1 s m1 c1 sv (wz 0) t0 t1 t2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6 FR fc);
        [exact CTX| exact S1| exact RM1| exact FRM]. }
    cbv beta. intros e d2 s2 RNG2 ms2 PO2. cbn [fst snd] in PO2. unfold tk_post29 in PO2.
    destruct PO2 as (FK2 & P & fc2 & m2 & c2 & RT2 & FRM2 & S2 & PR2 & RM2 & CNT2 & BYE & LENE & PRNG & BAT & WIN).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    apply (implMDA_run29 RNG2 _ (fun dd : DS => (Some e, dd))); [intros s0; reflexivity|].
    unfold arm_regsSAU.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.taken.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    cbv beta. cbn [fst snd].
    eapply (join F FB RNG0 RNG2 d0 d2 s2 m0 m2 c2 sv 0%N e P ra2 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 (wz P) s7 s8 s9 s10 (wz (V_A F))
              u3 u4 u5 u6 FR2 fc2);
      [ exact CTX | exact S2 | exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK2)
      | exact RM2 | exact FRM2 | exact (presFA_trans29 AI _ _ _ _ _ PR0 PR2) | lia | exact BYE | exact LENE | exact PRNG
      | exact CNT2 | exact BAT | exact WIN | reflexivity ].
  Qed.
  Lemma hget29 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d1 : DS) (s : PStateA) (m0 m1 : mem) (c1 : vmc)
      (sv : list word) (src : N) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d1 s m1 c1 sv -> fpk (ac_L F) RNG0 RNG -> room29 d0 0 d1 -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ArmSpecSA.dinv d1 -> frm0 fc ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m1 -> (src = 2%N \/ src = 3%N) ->
    implMDA RNG (bindD (bindD (dsl_hget OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz
                                 (if (src =? 2)%N then OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_RAW
                                  else OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.K_ZBUF))
                              (fun w => ret (hsrc29 w)))
                       (fun po => fset_tail29 src po) d1) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postSAU librep hp AI F FB 29%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms')
      (MS (arm_regsSAU F FB (wz (Z.of_N src)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6
             s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz SA29_HGET) fc None m1 (seg_rom psegsAUS)).
  Proof.
    intros F FB RNG0 RNG d0 d1 s m0 m1 c1 sv src ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc
           CTX S1 FK0 RM1 DI FRM PR0 SRC.
    destruct (DriverAstrFileStackAU.cell F FB RNG d1 s m1 c1 sv 104 CTX S1 ltac:(lia)) as (BR & AL & MI & WR & RG & _).
    destruct (DriverAstrFileStackAU.store F FB RNG d1 s m1 c1 sv 104 (wz 0) CTX S1 ltac:(lia)) as (S2 & PR12 & C104' & MU2 & WM2).
    set (m2:=write_to_mem m1 (wa (ac_s1 F+104)) (le8 (wz 0))) in *.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_bindD_cps.
    apply implMDA_prefix29j. unfold arm_regsSAU.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.clear_source;[exact BR|exact AL|exact MI|exact WR|exact RG|].
    assert (KIND: forall (Q : machine_state -> Prop),
        ExecF.evtF psegsAUS RNG Q (MS (arm_regsSAU F FB (wz (Z.of_N src)) (wz SA29_RET_HGET) (wz (ac_gp F)) (wz RATP_A)
          t0 t1 t2 (wz (V_A F)) (wz (if Z.of_N src=?2 then 1 else 2)) (wz (ac_s1 F+104)) a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_hget) fc None m2 (seg_rom psegsAUS)) ->
        ExecF.evtF psegsAUS RNG Q (MS (arm_regsSAU F FB (wz (Z.of_N src)) ra (wz (ac_gp F)) (wz RATP_A)
          t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz SA29_SLOTTED) fc None m2 (seg_rom psegsAUS))).
    { intros Q K. destruct SRC as [->| ->];unfold arm_regsSAU;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.get_2|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.get_3];first [exact BR|exact K]. }
    eapply KIND. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done; eapply implMDA_bindD29.
    { eapply (DriverAstrFileHandleAU.source_call F FB RNG d0 d1 s m2 c1 sv src s6 t0 t1 t2 a3 a4 a5 a6 a7 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6 FR fc);
         [exact CTX|exact S2|exact RM1|exact DI|exact FRM|exact SRC|exact C104']. }
    cbv beta. intros w d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold hg_post29 in PO3.
    destruct PO3 as (FK3 & pv & fc3 & m3 & c3 & RT3 & FRM3 & S3 & PR3 & RM3 & HS3).
    destruct RT3 as (ra3 & u0' & u1' & u2' & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3' & u4' & u5' & u6' & FR3 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK3) as FK03.
    pose proof (presFA_trans29 AI _ _ _ _ _ PR0 (presFA_trans29 AI _ _ _ _ _ PR12 PR3)) as PR03.
    apply (implMDA_run29 RNG3 _ (fun dd : DS => (hsrc29 w, dd))); [intros s0; reflexivity|].
    cbv beta. cbn [fst snd].
    revert HS3. destruct (hsrc29 w) as [p|] eqn:HW; intros HS3.
    - destruct HS3 as (PVR & C104p & BYP & LENP & PAY). unfold arm_regsSAU.
      destruct (DriverAstrFileStackAU.cell F FB RNG3 d3 s3 m3 c3 sv 104 CTX S3 ltac:(lia)) as (BR3 & AL3 & MI3 & WR3 & RG3 & _).
      destruct (DriverAstrFileStackAU.cell F FB RNG3 d3 s3 m3 c3 sv 112 CTX S3 ltac:(lia)) as (_ & _ & _ & WR12 & RG12 & _).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.hit;[exact PVR|exact MI3|exact C104p|exact RG3|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.copy_count;[exact BR3|exact AL3|exact MI3|exact WR12|exact RG12|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.copied.
      destruct (DriverAstrFileStackAU.store F FB RNG3 d3 s3 m3 c3 sv 112 (wz (Z.of_nat (List.length p))) CTX S3 ltac:(lia))
         as (S4 & PR34 & C112' & MU4 & WM4).
      set (m4:=write_to_mem m3 (wa (ac_s1 F+112)) (le8 (wz (Z.of_nat (List.length p))))) in *.
      destruct (PAY m4 MU4 WM4) as (BAT4 & WIN4).
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      assert (SRC4 : (src < 4)%N) by (destruct SRC as [-> | ->]; lia).
      eapply (join F FB RNG0 RNG3 d0 d3 s3 m0 m4 c3 sv src p pv ra3 u0' u1' u2' b1 b2 b3 b4 b5 b6 b7
               (wz (Z.of_nat (List.length p))) s7 s8 s9 s10 (wz (V_A F)) u3' u4' u5' u6' FR3 fc3);
        [exact CTX|exact S4|exact FK03|exact RM3|exact FRM3|exact (presFA_trans29 AI _ _ _ _ _ PR03 PR34)|
         destruct SRC as [->| ->];lia| exact BYP|exact LENP|exact PVR|exact C112'|exact BAT4|exact WIN4|reflexivity].
    -  
      subst pv.
      unfold arm_regsSAU.
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.miss.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      cbn [fset_tail29].
      apply (implMDA_run29 RNG3 _ (fun dd : DS => (DSL_SKIP, dd))); [intros s0; reflexivity|].
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
      change (Z_to_bv 64 2) with (Z_to_bv 64 DSL_SKIP).
      eapply (post29 librep hp AI F FB RNG0 RNG3 d0 d3 s3 m0 m3 sv _ _ DSL_SKIP 0);
        [exact FK03| exists c3; exact S3| exact FRM3| cbv [DSL_SKIP]; lia| exact PR03| exact RM3| lia].
  Qed.
End Sources.
