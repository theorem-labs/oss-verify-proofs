(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrCloseInputAU DriverAstrCloseReportAU DriverAstrCloseRunAU DriverAstrFinishAU DriverAstrOperationsAU DriverAstrRealHandleAU DriverAstrRealStartAU DriverAstrRepAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Walk RunConst Frame Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require InputByteModel GzipModel CloseModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof SA_A29_proof SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_minvA DriverCloseSiteA DriverDispatchA DriverOperationsA DriverRuntimeKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ClosePathAU RealHandleEntryAU RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzEntA PinnedGzipCloseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A33_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module B := BufferContractAU.
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Local Notation mfSA := ArmKitPA.mfSA.
Local Open Scope Z_scope.
Module W:=ClosePathAU.
Local Notation wz:=(Z_to_bv 64).
Local Notation DS:=(dstate AsanCtrl.aptr zt zobj).
Section Close.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Theorem gz_close (comp:PinnedGzipCloseAU.compress resv) (init:PinnedGzipCloseAU.initialize resv) : DriverAstrOperationsAU.operation resv 58%N.
 Proof.
  unfold DriverAstrOperationsAU.operation, arm_stmtSAUx.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
    OK EQ BK FP (c & MC) LEN DF DK DI ((PC & AC & OB) & PL) NB RSV -> -> FC CAP GZR EK.
  eapply (B.implMDA_ext37 R _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 58%N d));[intros;apply GzipModel.capped_step;[lia|apply CAP;lia]|].
  change (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 58%N) with (@GzCloseArmS.op_gz_close PStateA AsanCtrl.aptr (amallocD resv) afreeD psa_so set_so_psa).
  unfold GzCloseArmS.op_gz_close. eapply B.implMDA_bindD37.
  { eapply (DriverAstrRealStartAU.lookup RealHandleEntryAU.CloseGzip F FB R d s m c sv);
      [exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MC|now exists lo,mid|exact DK|exact DI|lia|exact PL|exact FC]. }
  cbv beta;intros w da sa Ra msa FOUND. cbn [fst snd] in FOUND. unfold DriverAstrRealHandleAU.post in FOUND;cbv zeta in FOUND.
  set (p1:=if d_pc d <? d_fe d then d_pc d+1 else d_pc d) in *. set (d1:=sd_pc d p1) in *. set (c1:=set_pc c p1) in *.
  destruct FOUND as (grow & -> & -> & pv & fc1 & m1 & regs & FC1 & FP1 & MC1 & FR1 & DK1 & PR1 & MF1 & DI1 & PV & HIT).
  destruct regs as (ra1 & u0 & u1 & u2 & h1 & h2 & h3 & h4 & h5 & h6 & h7 & u3 & u4 & u5 & u6 & fx & ->).
  pose proof (RealOutFrameAU.pack _ _ _ _ _ FR1) as DF1.
  pose proof (DriverAstrRealHandleAU.cell F FB Ra d1 s m1 c1 sv _ OK EQ FP1 MC1 FR1) as (CELL & _ & _ & _ & FP112 & _).
  set (b:=U_u8.u8_val c1 (to_bytes (d_prog d1))). set (p2:=U_u8.u8_pc c1).
  set (d2:=sd_pc d1 p2). set (c2:=set_pc c1 p2). set (v:=(Z.to_N b mod 3)%N).
  pose proof MC1 as (la1 & lb1 & er1 & _ & rel1 & wf1 & _).
  eapply (B.implMDA_run_bind37 Ra _ _ d1 (v,d2));[intros sx;exact (InputByteModel.choice_model hp 3 d1 c1 _ _ sx rel1 wf1 ltac:(discriminate))|].
  cbn [fst snd]. apply B.implMDA_prefix37.
  pose proof rel1 as (_ & _ & CP1 & _ & FE1 & _).
  assert (P2:d_pc d1<=p2<=d_fe d1) by (unfold p2;rewrite <-CP1,<-FE1;apply U_u8.u8_pc_mono;pose proof (vw_cur _ wf1);lia).
  eapply (DriverAstrCloseInputAU.read F FB Ra d1 s m1 c1 sv pv (DriverAstrRealHandleAU.out_value (wz 0) w));
    [exact OK|exact EQ|exact BK|exact LEN|exact FP1|exact MC1|exact DF1|exact DK1|exact CELL|exact PL|exact PV|].
  intros m2 x21 ry y0 y1 y2 b0 b1 b2 b3 b4 b5 b6 b7 y3 y4 y5 y6 X21 MC2 DF2 DK2 CELL2 PR2.
  fold b in X21. fold p2 d2 c2 in MC2.
  assert (DI2:dinv d2) by (apply SA_A28_proof.dinv_sd_pc28A;[exact DI1|pose proof (vw_cur _ wf1);lia]).
  assert (MF:mfSA 0 d d2) by (eapply (ArmKitPA.mf_transA 0 0 _ d1);[exact MF1|apply SA_A29_proof.mf_sd_pc29;[lia|exact P2]|lia|lia]).
  assert (PR:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m2) by (eapply B.presFA_trans37;eassumption).
  destruct w as [[i e]|].
  - destruct HIT as (SL & EE & HK & HPN & HPV & POS & PS).
    pose proof MC as (la & lb & er & _ & _ & _ & _ & _ & _ & LR & _).
    destruct (GzEntA.gz_entA lr hp DriverAstrRepAU.kinds m d (pws c) la lb i e LR DI SL EE HK HPN) as ((g & HG) & HN).
    assert (SRC:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A37_proof.src37 d2 c2 i e g pv) by (unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A37_proof.src37;split;[lia|];split;[exact SL|];split;[exact HN|];split;[exact HK|];split;[exact HG|];split;[exact (eq_sym EE)|exact PS]).
    assert (RT:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m2).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep _ _ m m2 EK PR);destruct MC2 as (la2 & lb2 & er2 & X);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in *;tauto. }
    assert (VN:(v<3)%N) by (unfold v;apply N.mod_lt;discriminate).
    assert (CASE:v=0%N \/ v=1%N \/ v=2%N) by lia.
    assert (KN:exists k,CloseModel.number k=v) by (destruct CASE as [E|[E|E]];rewrite E;[exists CloseModel.Generic|exists CloseModel.Reader|exists CloseModel.Writer];reflexivity).
    destruct KN as (k & EV). pose proof (U_u8.u8_val_range c1 (to_bytes (d_prog d1))) as BR. fold b in BR.
    assert (CV:Z.of_N v=b mod 3) by (apply (SU_A33_proof.choice_val33 b 3);lia).
    rewrite (proj2 (Z.eqb_neq pv 0) ltac:(lia)),(X21 ltac:(lia)),<-CV,<-EV. cbv beta iota zeta. rewrite HG.
    unfold arm_regsSAU. eapply W.enter with (k:=k)(tag:=h_n e)(pv:=pv);
       [pose proof OK as (_ & LO & DE & _);pose proof (@ATOP_lo rc);unfold SAU_DS_FRAME,ARM_STACK_A,ATOP_MIN in *;lia
       |pose proof OK as (_ & _ & _ & AB & HI & _);unfold SAU_DS_FRAME in *;lia|exact CELL2|exact FP112|].
    apply ExecF.evtF_done. eapply (B.implMDA_ext37 Ra _ (DriverAstrCloseRunAU.body resv k i e g d2)).
    { intros sx. unfold DriverAstrCloseRunAU.body,DriverAstrCloseReportAU.finish. rewrite CloseModel.closes_model. destruct (CloseModel.closes k (h_n e));reflexivity. }
    eapply (DriverAstrCloseRunAU.execute resv comp init k F FB R Ra d d2 s m m2 c2 sv i e g pv);
     [exact OK|exact EQ|exact BK|exact LEN|exact FP1|exact MC2|exact DF2|exact DK2|exact DI2|exact SRC|exact PL
     |unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;unfold d2,d1;cbn;lia
     |unfold ARM_TICKS_MAX in AC;unfold GzCloseM.GZCLOSE_TICKS_S,d2,d1;cbn;lia|exact RSV|exact RT|exact FC1|exact MF|exact PR|exact grow].
  - subst pv. cbv beta iota zeta. unfold arm_regsSAU. apply W.skipped. apply ExecF.evtF_done.
    apply (B.implMDA_run37 Ra _ (fun dx:DS=>(DSL_SKIP,dx)));[intros;reflexivity|]. apply ExecF.evtF_done.
    eapply (DriverAstrFinishAU.post 58%N F FB R Ra d d2 s m m2 sv 0 _ _ DSL_SKIP);
      [exact grow|exact FC1|unfold DSL_SKIP;lia|exists c2;exact MC2|exact DF2|exact DK2|exact PR|exact MF|lia].
 Qed.
End Close.
