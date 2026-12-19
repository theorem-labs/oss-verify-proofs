(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrOperationsAU GzipPrintfErrorCallAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_hsiteS AFpZoneSAU LawsGlueA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require SAU_A54_cl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU SAU_A37_wdefs.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA LibRepA ArmLocalKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A37_note.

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

Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require GzSlotUpdatesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU GetGzipAU DriverAstrNoteAU DriverAstrFinishAU RewindCallAU RewindWalkAU GzipLocaleAU EofCallAU DriverAstrSlotAU GzErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A51_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module B := BufferContractAU.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module W := RewindWalkAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Local Ltac ret_to n := replace (ret_pc (wz n)) with (wz n) by (apply bv_eq;vm_compute;reflexivity).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRealStartAU DriverAstrRealHandleAU RealOutFrameAU DriverAstrInputAU SeekOperandModelAU SeekSelectAU SeekTailWalkAU DriverAstrSeekDispatchAU DriverAstrSeekCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA ProgramInputA A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_model SA_A29_proof SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A50_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8 H_u16.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module E:=DriverAstrRealStartAU.E.
Module S:=SeekSelectAU.
Module T:=SeekTailWalkAU.
Lemma seek_format : DriverAstrNoteAU.format_ok T.SA50_NFMT SU_A50_note.ZF_gz_seek50.
Proof. vm_compute;reflexivity. Qed.
Section Seek.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Theorem seek_operation : DriverAstrOperationsAU.operation resv 50%N.
 Proof.
    unfold DriverAstrOperationsAU.operation,arm_stmtSAUx.
    intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
      OK ESP BK FP MI LEN DF DK DI ROOM NB RSV -> -> FC CAP GZR EK.
    pose proof (CAP ltac:(lia)) as FILE.
    eapply (B.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 50%N d));[intros s0;apply GzipModel.capped_step;[lia|exact FILE]|].
    assert (MODEL : ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 50%N = @ArmsGz4951S.op_gz_seek PStateA aptrA (amallocD resv) afreeD psa_so set_so_psa) by reflexivity.
    rewrite MODEL. unfold ArmsGz4951S.op_gz_seek. destruct MI as (c & MC). pose proof ROOM as ((PC & AC & OB) & PL).
    pose proof (FrameAlignment.AU.arm_frame_aligned librep hp F FB R d s m c MC) as F64.
    eapply B.implMDA_bindD37.
    { eapply (DriverAstrRealStartAU.lookup E.SeekGzip F FB R d s m c sv);
       [exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MC|exists lo,mid;exact DF|exact DK|exact DI|exact PC|exact PL|exact FC]. }
    cbv beta. intros h d2 s2 R2 ms2 POST. unfold DriverAstrRealHandleAU.post in POST. cbn [fst snd] in POST. cbv zeta in POST.
    destruct POST as (FK2 & -> & D2 & pv & fc2 & m2 & RT & FC2 & FP2 & MC2 & DF2R & DK2 & PR2 & MF2 & DI2 & PVR & FOUND).
    destruct RT as (r2 & t20 & t21 & t22 & a21 & a22 & a23 & a24 & a25 & a26 & a27 & t23 & t24 & t25 & t26 & FR2 & ->).
    set (c2:=set_pc c (if d_pc d <? d_fe d then d_pc d+1 else d_pc d)) in *.
    set (hw:=DriverAstrRealHandleAU.out_value (wz 0) h) in *.
    pose proof (RealOutFrameAU.pack F FB sv m2 hw DF2R) as DF2.
    pose proof DF2R as (lo2 & j2 & _ & CW2 & _).
    assert (PL2:0<zlength (d_prog d2)) by (rewrite D2;exact PL).
    set (bw:=U_u8.u8_val c2 (to_bytes (d_prog d2))) in *. set (q2:=U_u8.u8_pc c2) in *.
    set (d3:=sd_pc d2 q2) in *. set (c3:=set_pc c2 q2) in *.
    assert (RL2:vm_rel hp (ac_pay F) (ac_cfg F) d2 c2).
    { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC2) as (la & lb & er & _ & REL & _). exact REL. }
    eapply (B.implMDA_run_bind37 R2 _ _ d2 ((Z.to_N bw mod 4)%N,d3)).
    { intros sx. apply (SeekOperandModelAU.byte_model 4 d2 c2 (ac_pay F) (ac_cfg F));[exact RL2|exact (di_wf _ DI2)|discriminate]. }
    cbn [fst snd]. apply B.implMDA_prefix37. unfold arm_regsSAU, DriverAstrRealStartAU.saved11. eapply S.first_byte.
    eapply EF.evtF_cut.
    { eapply (DriverAstrInputAU.read false F FB R2 d2 s m2 c2 sv hw);
       [exact OK|exact ESP|exact BK|exact FP2|exact LEN|exact MC2|exact DF2|exact DK2|exact CW2|exact PL2]. }
    intros ms3 (r3 & k31 & k32 & k33 & k34 & k35 & k36 & k37 & m3 & -> & PC3 & VR3 & MC3 & DF3 & DK3 & CW3 & PR23).
    ret_to S.pc_whence. cbn [DriverAstrInputAU.cursor DriverAstrInputAU.value] in *.
    fold bw q2 d3 c3 in PC3,VR3,MC3 |- *. apply EF.evtF_done.
    assert (DI3:dinv d3) by (apply SA_A28_proof.dinv_sd_pc28A;[exact DI2|pose proof (vw_cur _ (di_wf _ DI2));lia]).
    assert (MF3:mfSA 0 d d3).
    { eapply (ArmKitPA.mf_transA 0 0);[exact MF2|apply SA_A29_proof.mf_sd_pc29;[lia|exact PC3]|lia|lia]. }
    assert (PL3:0<zlength (d_prog d3)) by exact PL2.
    set (bo:=U_u8.u8_val c3 (to_bytes (d_prog d3))) in *. set (q3:=U_u8.u8_pc c3) in *.
    set (d4:=sd_pc d3 q3) in *. set (c4:=set_pc c3 q3) in *.
    assert (RL3:vm_rel hp (ac_pay F) (ac_cfg F) d3 c3).
    { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC3) as (la & lb & er & _ & REL & _). exact REL. }
    eapply (B.implMDA_run_bind37 R2 _ _ d3 ((Z.to_N bo mod 6)%N,d4)).
    { intros sx. apply (SeekOperandModelAU.byte_model 6 d3 c3 (ac_pay F) (ac_cfg F));[exact RL3|exact (di_wf _ DI3)|discriminate]. }
    cbn [fst snd]. apply B.implMDA_prefix37. eapply S.second_byte.
    eapply EF.evtF_cut.
    { eapply (DriverAstrInputAU.read false F FB R2 d3 s m3 c3 sv hw);
       [exact OK|exact ESP|exact BK|exact FP2|exact LEN|exact MC3|exact DF3|exact DK3|exact CW3|exact PL3]. }
    intros ms4 (r4 & k41 & k42 & k43 & k44 & k45 & k46 & k47 & m4 & -> & PC4 & VR4 & MC4 & DF4 & DK4 & CW4 & PR34).
    ret_to S.pc_offset. cbn [DriverAstrInputAU.cursor DriverAstrInputAU.value] in *.
    fold bo q3 d4 c4 in PC4,VR4,MC4 |- *. apply EF.evtF_done.
    assert (DI4:dinv d4) by (apply SA_A28_proof.dinv_sd_pc28A;[exact DI3|pose proof (vw_cur _ (di_wf _ DI3));lia]).
    assert (MF4:mfSA 0 d d4).
    { eapply (ArmKitPA.mf_transA 0 0);[exact MF3|apply SA_A29_proof.mf_sd_pc29;[lia|exact PC4]|lia|lia]. }
    assert (PL4:0<zlength (d_prog d4)) by exact PL3.
    set (mag:=H_u16.u16_val c4 (to_bytes (d_prog d4))) in *. set (q4:=H_u16.u16_pc c4 (to_bytes (d_prog d4))) in *.
    set (d5:=sd_pc d4 q4) in *. set (c5:=set_pc c4 q4) in *.
    assert (RL4:vm_rel hp (ac_pay F) (ac_cfg F) d4 c4).
    { destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC4) as (la & lb & er & _ & REL & _). exact REL. }
    eapply (B.implMDA_run_bind37 R2 _ _ d4 (mag,d5)).
    { intros sx. apply (SeekOperandModelAU.short_model d4 c4 (ac_pay F) (ac_cfg F));[exact RL4|exact (di_wf _ DI4)]. }
    cbn [fst snd]. apply B.implMDA_prefix37. eapply S.read_short.
    eapply EF.evtF_cut.
    { eapply (DriverAstrInputAU.read true F FB R2 d4 s m4 c4 sv hw);
       [exact OK|exact ESP|exact BK|exact FP2|exact LEN|exact MC4|exact DF4|exact DK4|exact CW4|exact PL4]. }
    intros ms5 (r5 & k51 & k52 & k53 & k54 & k55 & k56 & k57 & m5 & -> & PC5 & VR5 & MC5 & DF5 & DK5 & CW5 & PR45).
    ret_to S.pc_magnitude. cbn [DriverAstrInputAU.cursor DriverAstrInputAU.value] in *.
    fold mag q4 d5 c5 in PC5,VR5,MC5 |- *. apply EF.evtF_done.
    assert (DI5:dinv d5) by (apply SA_A28_proof.dinv_sd_pc28A;[exact DI4|pose proof (vw_cur _ (di_wf _ DI4));lia]).
    assert (MF5:mfSA 0 d d5).
    { eapply (ArmKitPA.mf_transA 0 0);[exact MF4|apply SA_A29_proof.mf_sd_pc29;[lia|exact PC5]|lia|lia]. }
    assert (PL5:0<zlength (d_prog d5)) by exact PL4.
    assert (PR05:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m5).
    { eapply B.presFA_trans37;[exact PR2|]. eapply B.presFA_trans37;[exact PR23|]. eapply B.presFA_trans37;[exact PR34|exact PR45]. }
    apply B.implMDA_prefix37.
    destruct h as [[i e]|].
    2:{ cbn in FOUND. subst pv. eapply S.missing. apply EF.evtF_done.
        apply (B.implMDA_run37 R2 _ (fun dx:DS=>(DSL_SKIP,dx)));[intros;reflexivity|].
        apply EF.evtF_done. eapply (DriverAstrFinishAU.post 50%N F FB R R2 d d5 s m m5 sv 0 _ _ DSL_SKIP);
        [exact FK2|exact FC2|unfold DSL_SKIP;lia|exists c5;exact MC5|exact DF5|exact DK5|exact PR05|exact MF5|lia]. }
    destruct FOUND as (IS & NE & HK & HP0 & HV & PVP & PWS).
    destruct (proj1 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAc_iff librep hp AI _ _ _ _ _ _) MC) as (la & lb & er & _ & _ & _ & _ & _ & _ & LR & _).
    destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.GzEntA.gz_entA librep hp DriverAstrRepAU.kinds
      m d _ la lb i e LR DI IS NE HK HP0) as ((g & HG) & HN).
    assert (NI:nthN i (d_h d5) h_empty=e) by (unfold d5,d4,d3;rewrite D2;symmetry;exact NE).
    assert (PWS5:nthN i (pws c5) 0=pv) by exact PWS.
    assert (HP5:h_p (nthN i (d_h d5) h_empty)=Some (ZO_gz g)) by (rewrite NI;exact HG).
    assert (SRC:ShadowGzipHandle.source d5 c5 i e g pv) by (unfold ShadowGzipHandle.source;tauto).
    assert (RB:GzBoundS.gz_runU (d_steps d5 - 1) g).
    { unfold d5,d4,d3;rewrite D2. eapply (proj2 GZR);[exact IS|rewrite <-NE;exact HG]. }
    assert (SB:1<=d_steps d5<=65536).
    { pose proof (di_wf _ DI5) as WF. pose proof (vw_steps _ WF). pose proof (vw_budget _ WF). pose proof (vw_step_max _ WF).
      pose proof (proj1 GZR). pose proof (ArmKitPA.mf_stepsA _ _ _ MF5);lia. }
    rewrite HG;cbv beta iota zeta. rewrite (SA_A50_model.wh50A bw VR3).
    set (wh:=bw mod 4) in *. set (off:=ArmsGz4951S.gz_seek_off (h_n e) wh (Z.to_N bo mod 6)%N mag (GzqS.gztell_m g)) in *.
    assert (WR:0<=wh<4) by (apply Z.mod_pos_bound;lia).
    pose proof (SA_A50_model.off_cases50 (h_n e) wh (Z.to_N bo mod 6)%N mag (GzqS.gztell_m g) VR5) as (OFF & OC). fold off in OFF,OC.
    eapply (S.found _ R2 pv);[lia|].
    eapply (DriverAstrSeekDispatchAU.dispatch F FB R2 d5 s m5 c5 sv i g pv (h_n e) bw bo mag);
      [exact OK|exact ESP|exact BK|exact LEN|exact FP2|exact MC5|exact DF5|exact DK5|exact DI5|lia|exact IS|exact HP5|exact PWS5|exact HN|exact CW5|exact VR3|exact VR4|exact VR5|].
    intros mx u13 u14 MCx DFx DKx PR5x. apply EF.evtF_done.
    eapply B.implMDA_bindD37.
    { eapply (DriverAstrSeekCallAU.call resv F FB R2 d5 s mx c5 sv i e g pv off wh);
       [exact OK|exact ESP|exact BK|exact LEN|exact FP2|exact MCx|exact DFx|exact DKx|exact DI5|exact SRC|exact RSV|vm_compute;reflexivity|exact FC2|exact SB|exact RB|exact OFF|exact WR|exact OC|].
      eapply GzipLocaleAU.pin_after;[|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original m EK)]. eapply B.presFA_trans37;[exact PR05|exact PR5x]. }
    cbv beta. intros [v g3] dx s3 R3 ms3' (mt & FRt & fct & z5 & z6 & z7 & z11 & z12 & z13 & z14 & z15 & z16 & z17 & z28 & z29 & z30 & z31 & -> & FCt & VV & DH & FKt & FPt & MCt & DFt & DKt & PRxt & DIt & DId & MFs & MFt & HGt).
    ret_to T.SA50_RET_SEEK.
      set (dt:=GzSlotUpdatesA.store dx i g3) in *.
      eapply (B.implMDA_run_bind37 R3 _ _ dx (tt,dt)).
      { intros sx. unfold dt,GzSlotUpdatesA.store,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.ZliftSRefileA.gz_refile_h.
        rewrite DH,NI,<-DH. reflexivity. }
      cbn [fst snd].
      pose proof (ArmKitPA.mf_transA 0 0 _ _ _ MF5 MFt ltac:(lia) ltac:(lia)) as MF0t.
      destruct (GzErrorCallAU.handle_cells F FB R3 dt s3 mt c5 i g3 pv BK (proj1 (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MCt)) DIt PVP IS HGt PWS5)
        as (_ & _ & _ & _ & _ & GV & _).
      apply B.implMDA_prefix37.
      assert (SL : LK.slot_okA 96 4 (96/8) 1) by (change (LK.slot_okA 96 4 12 1);unfold LK.slot_okA,SAU_DS_LOC,SAU_DS_FKN;lia).
      destruct (LK.arm_slot_numA FB BK) as (FB0 & FB1 & SH0 & SH1).
      assert (IMG0 : 0<=AddrAUS.img_hi) by (vm_compute;congruence).
      assert (FB8 : FB mod 8=0) by (clear - F64;Z.div_mod_to_equations;lia).
      destruct (DriverAstrSlotAU.open_slot F FB R3 dt s3 c5 sv 96 SL mt FPt MCt DFt DKt) as (sb & wold & E3).
      pose proof (DriverAstrSlotAU.cells F FB R3 dt s3 c5 sv 96 SL _ _ _ E3) as (MIt & CS3 & CE3 & RS3 & RE3).
      eapply (T.sa50_err1 _ R3 (shadow_of FB) sb);[lia|lia|exact MIt|exact CS3|exact RS3|].
      intros mu MU4 WM4 MIu CS4.
      replace (shadow_of FB+13) with (shadow_of FB+12+1) in MU4 by lia.
      destruct (DriverAstrSlotAU.shadow F FB R3 dt s3 c5 sv 96 OK ESP BK F64 LEN SL _ _ _ _ _ E3 MU4 WM4 MIu CS4) as (E4 & PRtu).
      pose proof (DriverAstrSlotAU.cells F FB R3 dt s3 c5 sv 96 SL _ _ _ E4) as (_ & _ & CE4 & _).
      eapply (T.sa50_err2 _ R3 FB wold);[lia|lia|exact FB8|exact MIu|exact CE4|exact RE3|].
      intros mv MU5 WM5 MIv CE5. replace (FB+100) with (FB+96+4) in MU5 by lia.
      destruct (DriverAstrSlotAU.store_preserves_frame F FB R3 dt s3 c5 sv 96 OK ESP BK F64 LEN SL _ _ _ _ _ E4 MU5 WM5 MIv CE5) as (E5 & PRuv).
      destruct (proj1 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) E5) as [old buffer].
      eapply (GzipPrintfErrorCallAU.gzerror_call F FB R3 dt s3 mv c5 sv i g3 pv 96);
        [exact OK|exact ESP|exact BK|exact F64|exact LEN|exact DIt|exact PVP|exact IS|exact HGt|exact PWS5|reflexivity|exact SL|exact old|].
      intros mw v6 j11 j12 j13 j14 j15 j16 ER after PRvw keep.
      pose proof (proj2 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) (conj after (keep buffer))) as E6.
      ret_to T.SA50_RET_ERR.
      pose proof (DriverAstrSlotAU.cells F FB R3 dt s3 c5 sv 96 SL mw (Z_to_bv 8 4) (wz (GzStateS.gz_err g3)) E6) as (MIw & CS6 & CE6 & _).
      eapply (T.sa50_note _ R3 (V_A F) FB (shadow_of FB) (GzStateS.gz_err g3));
        [exact ER|lia|lia|exact FB8|lia|lia|exact MIw|exact CE6|exact CS6|exact RE3|exact RS3|].
      intros my MU7 WM7 MIy CS7. replace (shadow_of FB+13) with (shadow_of FB+12+1) in MU7 by lia.
      destruct (DriverAstrSlotAU.shadow F FB R3 dt s3 c5 sv 96 OK ESP BK F64 LEN SL _ _ _ _ _ E6 MU7 WM7 MIy CS7) as (E7 & PRwy).
      destruct (DriverAstrSlotAU.close_slot F FB R3 dt s3 c5 sv 96 SL _ _ eq_refl E7) as (FP7 & MC7 & DF7 & DK7).
    assert (PR0y:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m my).
    { eapply B.presFA_trans37;[exact PR05|]. eapply B.presFA_trans37;[exact PR5x|]. eapply B.presFA_trans37;[exact PRxt|].
      eapply B.presFA_trans37;[exact PRtu|]. eapply B.presFA_trans37;[exact PRuv|]. eapply B.presFA_trans37;[exact PRvw|exact PRwy]. }
    apply EF.evtF_done. cbv beta. unfold GzqS.gz_errnum. rewrite GV. cbn [fst snd].
    eapply B.implMDA_bindD37.
    { eapply (DriverAstrNoteAU.note F FB R3 dt s3 my c5 sv T.SA50_RET_NOTE T.SA50_NFMT SU_A50_note.ZF_gz_seek50
                (SU_A50_note.seek50_line wh off v (GzStateS.gz_err g3)) (SU_A50_note.seek50_args wh off v (GzStateS.gz_err g3) )).
      1: apply bv_eq;vm_compute;reflexivity.
      1-9: assumption.
      - destruct MF0t;lia.
      - destruct MF0t;unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;lia.
      - exact FCt.
      - exact seek_format.
      - apply SU_A50_note.seek50_args_static. all: try assumption. all: clear -WR;lia.
      - apply SU_A50_note.seek50_renders_args. all: try assumption. all: clear -WR;lia.
      - apply SU_A50_note.seek50_fp_calls_args.
      - apply SU_A50_note.seek50_line_len.
      - apply SU_A50_note.seek50_line_bytes. }
    cbv beta. intros [] dn sn Rn msn POST8. cbn [fst snd] in POST8.
    destruct POST8 as (FKn & av & fcn & mn & cn & RTn & FCn & FPn & MCn & DFn & DKn & PRyn & MFn & DIn).
    destruct RTn as (rn & kn0 & kn1 & kn2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & kn3 & kn4 & kn5 & kn6 & FRn & ->).
    apply (B.implMDA_run37 Rn _ (fun du:DS=>((if v <? 0 then DSL_LIBERR else DSL_OK),du)));[intros;reflexivity|].
    unfold arm_regsSAU. eapply (T.sa50_s9 _ Rn v);[exact VV|]. apply EF.evtF_done.
    eapply (DriverAstrFinishAU.post 50%N F FB R Rn d dn sn m mn sv 1 _ _ (if v <? 0 then DSL_LIBERR else DSL_OK));
        [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact FK2|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact FKt|exact FKn]]|exact FCn|destruct (v <?0);unfold DSL_LIBERR,DSL_OK;lia
        |exists cn;exact MCn|exact DFn|exact DKn|eapply B.presFA_trans37;[exact PR0y|exact PRyn]
        |exact (ArmKitPA.mf_transA 0 1 d dt dn MF0t MFn ltac:(lia) ltac:(lia))|lia].
 Qed.
End Seek.
