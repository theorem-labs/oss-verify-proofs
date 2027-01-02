(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU DriverAstrOperationsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hget0_siteSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A52_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU DriverAstrNoteAU DriverAstrFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ForgetFrameAU FdCloseWalkAU DriverAstrFdCloseCallAU DriverAstrForgetFdAU ForgetFdModelAU DriverAstrRealStartAU RealHandleEntryAU DriverAstrRealHandleAU RealOutFrameAU BufferNoteAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Pf Require S_A34_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require SysArmsS.
Module B:=BufferContractAU.
Module W:=FdCloseWalkAU.
Module E:=RealHandleEntryAU.
Module EF:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Local Notation NRET := (addr! (AddrAUS.f_dsl_step+0x339c)).
Local Notation FRET := (addr! (AddrAUS.f_dsl_step+0x3380)).
Lemma fd_format:DriverAstrNoteAU.format_ok AddrAUS.d___str__88 S_A34_proof.FMT_closeS.
Proof. vm_compute;reflexivity. Qed.
Lemma frame_handles k (d0 d:DS) hs : mfSA k d0 d -> mfSA k d0 (sd_h d hs).
Proof. destruct d. intros H. destruct H;constructor;assumption. Qed.
Section CloseFD.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Theorem close_fd : DriverAstrOperationsAU.operation resv 34%N.
 Proof.
   unfold DriverAstrOperationsAU.operation. apply arm_stmtSAUx_of. unfold arm_stmtSAU.
   intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
     OK ESP BK FP MI LEN DF DK DI ROOM NB RSV -> -> FC CAP GZR.
   destruct MI as (c & MC). pose proof ROOM as ((PC & AC & OB) & PL).
   eapply (B.implMDA_ext37 RNG _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 34%N d));[intros;apply GzipModel.capped_step;[lia|apply CAP;lia]|].
   change (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 34%N) with (@SysArmsS.op_fd_close PStateA aptrA psa_so set_so_psa).
   unfold SysArmsS.op_fd_close. eapply B.implMDA_bindD37.
   { eapply (DriverAstrRealStartAU.lookup E.CloseFD F FB RNG d s m c sv);[exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MC|exists lo,mid;exact DF|exact DK|exact DI|exact PC|exact PL|exact FC]. }
   cbv beta. intros what d2 s2 R ms2 P. unfold DriverAstrRealHandleAU.post in P;cbn [fst snd] in P;cbv zeta in P.
   destruct P as (FK & -> & D2 & pv & fc2 & m2 & RT & FC2 & FP2 & MC2 & FR2 & DK2 & P02 & MF2 & DI2 & PR & SRC).
   destruct RT as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & regs2 & ->).
   set (c2:=set_pc c (if d_pc d <? d_fe d then d_pc d+1 else d_pc d)) in *.
   destruct (RealOutFrameAU.pack F FB sv m2 _ FR2) as (lo2 & mid2 & DF2).
   destruct what as [[i h]|].
   - destruct SRC as (IS & EQ & HK & _ & _ & POS & PWS).
     destruct MC2 as (LA & LBL & er & MO). pose proof MO as (_ & _ & WF & _ & _ & _ & LR & _).
     assert (MC2:MemInvAc librep hp AI (arm_ctxA F FB) R d2 s m2 c2) by (exists LA,LBL,er;exact MO).
     assert (EQ2:h=nthN i (d_h d2) h_empty) by (rewrite D2;exact EQ).
     destruct (ForgetFdModelAU.identify m2 d2 c2 LA LBL i h pv (proj1 LR) (vw_h_len _ WF) IS EQ2 HK PWS) as (fd & HP & IPV & HV & FDB).
     clear PWS. subst pv. cbn [DriverAstrRealHandleAU.out_value] in FR2. destruct FR2 as (l & j & JC & CF & SV2). rewrite HV in CF.
     assert (FD:-2^31<=fd<2^31) by (unfold SysState.FD_BASE,SysState.NFD in *;lia).
     destruct (SysState.sysm_close (zt_sys (d_t d2)) 0 fd) as [[r en] st] eqn:CL.
     pose proof (S_A34_proof.close_re _ _ _ _ _ CL) as RET.
     assert (ER:-2^31<=en<2^31) by (destruct RET as [[_ ->]|[_ ->]];unfold SysState.EBADF;lia).
     assert (RR:r=0 \/ r= -1) by tauto.
     assert (EN:(if r=?0 then 0 else en)=en) by (destruct RET as [[-> EX]|[-> EX]];subst en;reflexivity).
     set (d3:=sd_t d2 (zt_set_errno (zt_set_sys (d_t d2) st) en)).
     set (d4:=sd_h d3 (forget_fd fd (d_h d3))).
     cbv beta iota zeta. rewrite HP. cbv beta iota zeta. rewrite HV.
     eapply (B.implMDA_ext37 R _ (bindD (znote psa_so set_so_psa (S_A34_proof.close_lineS fd r en))
                      (fun _=>DslPrimD.ret (if r=?0 then DSL_OK else DSL_LIBERR)) d4)).
     { intros s0. unfold tget,tput,modify,pureD,modifyD,bindD,mbind,mret. cbn [ITree.ebind ITree.bind fst snd]. rewrite CL,EN. reflexivity. }
     apply B.implMDA_prefix37. unfold arm_regsSAU.
     eapply (DriverAstrFdCloseCallAU.call F FB R d2 s m2 c2 lo2 mid2 sv fd (fd+1) r en st);
       [exact OK|exact ESP|exact BK|exact FP2|exact MC2|exact LEN|exact DF2|exact DK2|lia|exact FD|exact CF|exact CL|].
     intros m3 x0 x1 x2 v1 v2 v3 v4 v5 v6 v7 x3 x4 x5 x6 MC3 (lo3 & mid3 & DF3) DK3 P23 CF3.
     eapply (W.forget_args R _ (V_A F) (fd+1)).
     eapply (DriverAstrForgetFdAU.call F FB R _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ d3 s m3 c2 lo3 mid3 sv fd);
       [exact OK|exact ESP|exact BK|exact LEN|exact FP2|exact MC3|exact DF3|exact DK3|unfold d3;rewrite D2;exact PL|lia|exact CF3|].
     intros m4 c4 MC4 DIAL DF4 DK4 P34 CF4 z0 z1 z2 y0 y1 y2 y3 y4 y5 y6 y7 z3 z4.
     unfold ForgetFrameAU.scratch. replace (ret_pc (wz FRET)) with (wz FRET) by (apply bv_eq;vm_compute;reflexivity).
     assert (DI3:dinv d3) by (apply GzipModel.dinv_set_target;exact DI2). pose proof (DIAL DI3) as DI4.
     assert (MF4:mfSA 0 d d4) by (apply frame_handles;apply GzipModel.mf_set_target;exact MF2).
     assert (P04:presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m4) by (eapply B.presFA_trans37;[exact P02|eapply B.presFA_trans37;eassumption]).
     pose proof OK as (A32 & LOW & ROOM0 & SP & HI & _ & _ & TOP & _).
     eapply (W.note_args R _ (ac_s1 F) (V_A F) fd r en);[pose proof (@ATOP_lo rc);unfold SAU_DS_FRAME,ARM_STACK_A in *;lia|unfold SAU_DS_FRAME in ESP;lia|exact FD|eapply EF.rng_sub;[exact (proj1 FP2)|unfold SAU_DS_FRAME,ARM_STACK_A in *;lia|unfold SAU_DS_FRAME in ESP;lia]|exact CF4|].
     apply EF.evtF_done. eapply B.implMDA_bindD37.
     { eapply (DriverAstrNoteAU.note F FB R d4 s m4 c4 sv NRET AddrAUS.d___str__88 S_A34_proof.FMT_closeS
           (S_A34_proof.close_lineS fd r en) [PA_i fd;PA_i r;PA_i en]);
         [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|exact FP2|exact MC4|exists lo3,mid3;exact DF4|exact DK4|exact DI4|destruct MF4;lia|
          destruct MF4;unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;lia|exact FC2|exact fd_format| |apply S_A34_proof.line_closeS;lia|reflexivity|apply S_A34_proof.close_lineS_len|apply S_A34_proof.close_lineS_bytes].
       cbn [A_nsiteS.args_staticA]. split;[apply BufferNoteAU.arg_i;lia|]. split;[apply BufferNoteAU.arg_i;lia|]. split;[apply BufferNoteAU.arg_i;lia|exact I]. }
     cbv beta. intros [] d5 s5 R5 ms5 P5. cbn [fst snd] in P5.
     destruct P5 as (FK5 & av & fc5 & m5 & c5 & RT5 & FC5 & FP5 & MC5 & DF5 & DK5 & P45 & MF5 & DI5).
     destruct RT5 as (ra5 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & fr5 & ->).
     apply (B.implMDA_run37 R5 _ (fun dx:DS=>((if r=?0 then DSL_OK else DSL_LIBERR),dx)));[intros;reflexivity|].
     unfold arm_regsSAU. eapply (W.finish R5 _ r);[exact RR|]. apply EF.evtF_done.
     eapply (DriverAstrFinishAU.post 34%N F FB RNG R5 d d5 s5 m m5 sv 1 _ _ (if r=?0 then DSL_OK else DSL_LIBERR));
       [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact FK|exact FK5]|exact FC5|destruct (r=?0);unfold DSL_OK,DSL_LIBERR;lia|
        exists c5;exact MC5|exact DF5|exact DK5|eapply B.presFA_trans37;[exact P04|exact P45]|
        exact (ArmKitPA.mf_transA 0 1 d d4 d5 MF4 MF5 ltac:(lia) ltac:(lia))|lia].
   - cbn in SRC. subst pv.
     apply (B.implMDA_run37 R _ (fun dx:DS=>(DSL_SKIP,dx)));[intros;reflexivity|].
     unfold arm_regsSAU. apply W.skip. apply EF.evtF_done.
     eapply (DriverAstrFinishAU.post 34%N F FB RNG R d d2 s m m2 sv 0 _ _ DSL_SKIP);
       [exact FK|exact FC2|unfold DSL_SKIP;lia|exists c2;exact MC2|exists lo2,mid2;exact DF2|exact DK2|exact P02|exact MF2|lia].
 Qed.
End CloseFD.
