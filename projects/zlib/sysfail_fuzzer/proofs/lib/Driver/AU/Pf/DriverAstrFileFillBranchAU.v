(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFileBindingsAU DriverAstrFileBoundAU DriverAstrFileNativeFillAU DriverAstrFileNoteAU DriverAstrFileStackAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require FileNativeFillAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_stageSU PA_stageSU.
Section FillBranch.
Context {rc:runConstT}.
  Lemma fill29 : forall (F : actxA) (FB : Z) (RNG0 RNG : footprint) (d0 d1 : DS) (s : PStateA) (m0 m1 : mem) (c1 : vmc)
      (sv : list word) (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 : word)
      (FR : bvmap 5 word) (fc : bv 32),
    ctx29 F FB sv -> st29c librep hp AI F FB RNG d1 s m1 c1 sv -> fpk (ac_L F) RNG0 RNG -> room29 d0 0 d1 -> frm0 fc ->
    presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m1 ->
    implMDA RNG (bindD (bindD (dsl_bounded OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslZlib.Lz SC_FILE)
                              (fun n => if (n =? 0)%N then ret (Some [])
                                        else bindD (dsl_fill n) (fun bs => ret (Some bs))))
                       (fun po => fset_tail29 1%N po) d1) s
      (fun r s' RNG' ms' => fpk (ac_L F) RNG0 RNG'
                            /\ arm_postSAU librep hp AI F FB 29%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r s' RNG' ms')
      (MS (arm_regsSAU F FB (wz 1) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6
             s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6)
          FR (wz SA29_FILL) fc None m1 (seg_rom psegsAUS)).
  Proof.
    intros F FB RNG0 RNG d0 d1 s m0 m1 c1 sv ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 t3 t4 t5 t6 FR fc
           CTX S1 FK0 RM1 FRM PR0.
    pose proof CTX as (AOK & ESP & BK & LSV).
    pose proof sc_file_facts29 as (Q0 & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_bindD_cps.
    apply implMDA_prefix29j. unfold arm_regsSAU.
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.bound.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.evtF_done.
    eapply implMDA_bindD29.
    { eapply (DriverAstrFileBoundAU.read_count F FB RNG d0 d1 s m1 c1 sv (wz 1) t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 s10 (wz (V_A F)) t3 t4 t5 t6
                FR fc);
        [exact CTX| exact S1| exact RM1| exact FRM]. }
    cbv beta. intros n d3 s3 RNG3 ms3 PO3. cbn [fst snd] in PO3. unfold bd_post29 in PO3.
    destruct PO3 as (FK3 & fc3 & m3 & c3 & RT3 & FRM3 & S3 & PR3 & RM3 & NB & RNGE).
    destruct RT3 as (ra3 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR3 & ->).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ FK0 FK3) as FK03.
    pose proof (presFA_trans29 AI _ _ _ _ _ PR0 PR3) as PR03.

    destruct (DriverAstrFileStackAU.cell F FB RNG3 d3 s3 m3 c3 sv 112 CTX S3 ltac:(lia)) as (BR & AL & MI & WR & RG & _).
    destruct (DriverAstrFileStackAU.store F FB RNG3 d3 s3 m3 c3 sv 112 (wz (Z.of_N n)) CTX S3 ltac:(lia)) as (S4 & PR34 & COUNT & _).
    set (m4:=write_to_mem m3 (wa (ac_s1 F+112)) (le8 (wz (Z.of_N n)))) in *.
    pose proof (presFA_trans29 AI _ _ _ _ _ PR03 PR34) as PR04.
    apply implMDA_prefix29j. unfold arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.save_count;
      [exact BR|exact AL|exact MI|exact WR|exact RG|]. apply ExecF.evtF_done.
    destruct (N.eq_dec n 0) as [->|NZ].
    - cbn [N.eqb Z.of_N]. apply (implMDA_run29 RNG3 _ (fun dd : DS => (Some [],dd)));[intros;reflexivity|].
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.fill_zero. intros a.
      apply ExecF.evtF_done. eapply (join F FB RNG0 RNG3 d0 d3 s3 m0 m4 c3 sv 1%N [] OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_file
        ra3 u0 u1 u2 b1 b2 b3 b4 b5 b6 b7 a s7 s8 s9 s10 (wz (V_A F)) u3 u4 u5 u6 FR3 fc3);
        [exact CTX|exact S4|exact FK03|exact RM3|exact FRM3|exact PR04|lia|constructor|unfold SysState.FILE_MAX;cbn;lia|lia|
         exact COUNT|apply bytes_at_nil;lia|split;left;reflexivity|reflexivity].
    - replace (n=?0)%N with false by (symmetry;apply N.eqb_neq;exact NZ). cbv beta iota zeta.
      apply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteSA.implMDA_run_bind RNG3 _ (AKM.fillDA n));
         [intros s0;apply AKM.dsl_fill_runA|].
      apply (implMDA_run29 RNG3 _ (fun dd : DS => (Some (fst (AKM.fillDA n d3)),dd)));[intros;reflexivity|].
      cbn [fst snd]. unfold AKM.fillDA. rewrite PA_stageSU.fill_bytes_post. cbn [fst snd].
      set (nn:=Z.of_N n) in *. assert (NR:0<nn<65536) by (unfold nn;lia).
      replace (N.to_nat n) with (Z.to_nat nn) by (unfold nn;lia).
      pose proof RM3 as ((_ & PL) & _ & MF). assert (LP:0<zlength (d_prog d3)) by (rewrite (ArmKitPA.mf_progA _ _ _ MF);exact PL).
      eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.fill_bytes;[exact NR|].
      eapply ExecF.evtF_cut.
      { eapply (DriverAstrFileNativeFillAU.fill F FB RNG3 d3 s3 m4 c3 sv nn);first [assumption|exact COUNT]. }
      intros ms (r & mx & RET & STX & PRX & CNT & BAT & WIN).
      destruct RET as (ra5 & i0 & i1 & i2 & j1 & j2 & j3 & j4 & j5 & j6 & j7 & i3 & i4 & i5 & i6 & F1 & ->).
      unfold arm_regsSAU. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.FileWalkAU.filled. apply ExecF.evtF_done.
      set (bs:=H_fill.fb_list (Z.to_nat nn) (d_rng d3)) in *.
      set (x:=H_fill.fb_last (Z.to_nat nn) (d_rng d3)) in *.
      assert (L:Z.of_nat (List.length bs)=nn) by (unfold bs;rewrite H_stageSU.fb_list_length;lia).
      assert (BY:Forall (fun b=>0<=b<256) bs).
      { pose proof (AKM.fillD_bytes n d3) as T. unfold AKM.fillDA in T. rewrite PA_stageSU.fill_bytes_post in T. cbn [fst] in T.
        unfold bs. replace (Z.to_nat nn) with (N.to_nat n) by (unfold nn;lia). exact T. }
      pose proof RM3 as (ROOM & GZ & MF3).
      eapply (join F FB RNG0 RNG3 d0 (sd_rng d3 x) s3 m0 mx (set_rng c3 x) sv 1%N bs OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.d_sc_file
         ra5 i0 i1 i2 j1 j2 j3 j4 j5 j6 j7 r s7 s8 s9 s10 (wz (V_A F)) i3 i4 i5 i6 F1 fc3);
       [exact CTX|exact STX|exact FK03|exact (conj ROOM (conj GZ (mf_rng29 _ _ _ _ MF3)))|exact FRM3|
        exact (presFA_trans29 AI _ _ _ _ _ PR04 PRX)|lia|exact BY|rewrite L;unfold SysState.FILE_MAX;lia|lia|
        rewrite L;exact CNT|exact BAT|rewrite L;exact WIN|reflexivity].
  Qed.
End FillBranch.
