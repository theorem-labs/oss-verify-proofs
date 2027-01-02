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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRepAU DriverAstrCallsAU.
Local Notation librep := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment GzipModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU DriverAstrHandleAU DriverAstrNoteAU DriverAstrFinishAU DriverAstrOffsetCallAU OffsetFieldsAU OffsetWalkAU DriverAstrSlotAU GzErrorCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A53_H.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Top Require OperationBindAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Module B := BufferContractAU.
Module EF := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.
Module W := OffsetWalkAU.
Module LK := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.
Local Ltac ret_to n := replace (ret_pc (wz n)) with (wz n) by (apply bv_eq;vm_compute;reflexivity).
Lemma offset_format : DriverAstrNoteAU.format_ok W.fmt_addr SU_A53_H.ZF_gz_offset53.
Proof. vm_compute;reflexivity. Qed.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU GzipPrintfErrorCallAU.
Section Offset.
 Context {rc:runConstT}.
 Variable resv : list (Z*Z).
 Theorem offset_operation : DriverAstrOperationsAU.operation resv 53%N.
 Proof.
    unfold DriverAstrOperationsAU.operation. apply arm_stmtSAUx_of. unfold arm_stmtSAU.
    intros F FB RNG d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
      OK ESP BK FP MI LEN DF DK DI ROOM NB RSV -> -> FC CAP GZR.
    pose proof (CAP ltac:(lia)) as FILE.
    eapply (B.implMDA_ext37 RNG _ (ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 53%N d));[intros s0;apply GzipModel.capped_step;[lia|exact FILE]|].
    assert (MODEL : ZArmsModelSA.ZSTEPSA resv AddrAUS.d_sc_io 53%N = @ArmsGzqS.op_gz_offset PStateA aptrA (amallocD resv) afreeD psa_so set_so_psa) by reflexivity.
    rewrite MODEL,W.entry_address. unfold ArmsGzqS.op_gz_offset.
    destruct MI as (c & MC). pose proof ROOM as ((PC & AC & OB) & PL).
    pose proof (FrameAlignment.AU.arm_frame_aligned librep hp F FB RNG d s m c MC) as F64.
    apply B.implMDA_prefix37. unfold arm_regsSAU. eapply W.entry;[reflexivity|]. apply EF.evtF_done.
    eapply B.implMDA_bindD37.
    { apply DriverAstrHandleAU.query. eapply (DriverAstrHandleAU.get F FB RNG d s m c sv W.pc_hget);
        [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MC|exists lo,mid;exact DF|exact DK|exact DI|exact PC|exact PL|exact FC]. }
    cbv beta. intros h d2 s2 RNG2 ms2 (w & HRES & POST). cbn [fst snd] in HRES,POST. subst h.
    unfold DriverAstrHandleAU.post in POST. cbn [fst snd] in POST. cbv zeta in POST.
    destruct POST as (FK2 & -> & D2 & pv & fc2 & m2 & RT2 & FC2 & FP2 & MC2 & DF2 & DK2 & PR2 & MF2 & DI2 & PVR & SRC).
    destruct RT2 as (ra2 & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & FR2 & ->).
    set (c2:=set_pc c (if d_pc d <? d_fe d then d_pc d+1 else d_pc d)) in *.
    apply B.implMDA_prefix37. unfold arm_regsSAU. eapply (W.branch _ RNG2 pv FB);[exact PVR| |].
    - intros PZ. destruct w as [[i e]|];[destruct SRC as (g & (PVP & _));exfalso;lia|].
      apply EF.evtF_done. cbv beta iota zeta delta [DriverAstrHandleAU.query_payload].
      apply (B.implMDA_run37 RNG2 _ (fun dx:DS=>(DSL_SKIP,dx)));[intros;reflexivity|].
      apply EF.evtF_done. eapply (DriverAstrFinishAU.post 53%N F FB RNG RNG2 d d2 s m m2 sv 0 _ _ DSL_SKIP);
       [exact FK2|exact FC2|unfold DSL_SKIP;lia|exists c2;exact MC2|exact DF2|exact DK2|exact PR2|exact MF2|lia].
    - intros NZ. destruct w as [[i e]|];[|exfalso;exact (NZ SRC)]. destruct SRC as (g & SRC).
      pose proof SRC as (PVP & IS & HN & HK & HP0 & NTH & PWS).
      assert (HP2 : h_p (nthN i (d_h d2) h_empty)=Some (ZO_gz g)) by (rewrite NTH;exact HP0).
      destruct (proj1 (DriverAstrRepAU.cells _ _ _ _ _ _) MC2) as [old2 _].
      pose proof (OffsetFieldsAU.offset_cells F FB RNG2 d2 s m2 c2 i g pv BK old2 DI2 (proj1 PVP) IS HP2 PWS) as (_ & _ & _ & _ & _ & _ & GV).
      apply EF.evtF_done. cbv beta iota zeta delta [DriverAstrHandleAU.query_payload]. rewrite HP0. cbv beta iota zeta. rewrite GV.
      destruct (SysState.sys_lseek (zt_sys (d_t d2)) (zt_errno (d_t d2)) (GzStateS.gz_fd g) 0 1) as [[r en] st] eqn:LS.
      set (d3:=sd_t d2 (zt_set_errno (zt_set_sys (d_t d2) st) en)). set (v:=GzqS.gzoffset_m g r).
      eapply (B.implMDA_run_bind37 RNG2 _ _ d2 (v,d3));[intros s0;rewrite GzipModel.offset_run,LS;reflexivity|]. cbn [fst snd].
      apply B.implMDA_prefix37.
      eapply (DriverAstrOffsetCallAU.offset_call F FB RNG2 d2 s m2 c2 sv i g pv);
        [exact OK|exact ESP|exact BK|exact LEN|exact FP2|exact MC2|exact DF2|exact DK2|exact DI2|exact (proj1 PVP)|exact IS|exact HP2|exact PWS|].
      rewrite LS. cbv zeta. fold v d3.
      intros m3 z5 z6 z7 z11 z12 z13 z14 z15 z16 z17 z28 z29 z30 z31 VR MC3 DF3 DK3 PR23. ret_to W.pc_offset.
      assert (DI3 : dinv d3) by (apply GzipModel.dinv_set_target;exact DI2).
      assert (MF3 : mfSA 0 d d3) by (apply GzipModel.mf_set_target;exact MF2).
      assert (SL : LK.slot_okA 64 4 (64/8) 1) by (change (LK.slot_okA 64 4 8 1);unfold LK.slot_okA,SAU_DS_LOC,SAU_DS_FKN;lia).
      destruct (LK.arm_slot_numA FB BK) as (FB0 & FB1 & SH0 & SH1).
      assert (IMG0 : 0<=AddrAUS.img_hi) by (vm_compute;congruence).
      assert (FB8 : FB mod 8=0) by (clear - F64;Z.div_mod_to_equations;lia).
      destruct (DriverAstrSlotAU.open_slot F FB RNG2 d3 s c2 sv 64 SL m3 FP2 MC3 DF3 DK3) as (sb & wold & E3).
      pose proof (DriverAstrSlotAU.cells F FB RNG2 d3 s c2 sv 64 SL _ _ _ E3) as (MI3 & CS3 & CE3 & RS3 & RE3).
      eapply (W.open_errno _ RNG2 (shadow_of FB) sb);[lia|lia|exact MI3|exact CS3|exact RS3|].
      intros m4 MU4 WM4 MI4 CS4.
      replace (shadow_of FB+9) with (shadow_of FB+8+1) in MU4 by lia.
      destruct (DriverAstrSlotAU.shadow F FB RNG2 d3 s c2 sv 64 OK ESP BK F64 LEN SL _ _ _ _ _ E3 MU4 WM4 MI4 CS4) as (E4 & PR34).
      pose proof (DriverAstrSlotAU.cells F FB RNG2 d3 s c2 sv 64 SL _ _ _ E4) as (_ & _ & CE4 & _).
      eapply (W.clear_errno _ RNG2 FB wold);[lia|lia|exact FB8|exact MI4|exact CE4|exact RE3|].
      intros m5 MU5 WM5 MI5 CE5. replace (FB+68) with (FB+64+4) in MU5 by lia.
      destruct (DriverAstrSlotAU.store_preserves_frame F FB RNG2 d3 s c2 sv 64 OK ESP BK F64 LEN SL _ _ _ _ _ E4 MU5 WM5 MI5 CE5) as (E5 & PR45).
      destruct (proj1 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) E5) as [old5 buffer5].
      eapply (GzipPrintfErrorCallAU.gzerror_call F FB RNG2 d3 s m5 c2 sv i g pv 64);
        [exact OK|exact ESP|exact BK|exact F64|exact LEN|exact DI3|exact (proj1 PVP)|exact IS|exact HP2|exact PWS|reflexivity|exact SL|exact old5|].
      intros m6 v6 j11 j12 j13 j14 j15 j16 ER old6 PR56 keep56.
      pose proof (proj2 (DriverAstrRepAU.slot _ _ _ _ _ _ _ _ _ _ _ _) (conj old6 (keep56 buffer5))) as E6.
      ret_to W.pc_err.
      pose proof (DriverAstrSlotAU.cells F FB RNG2 d3 s c2 sv 64 SL m6 (Z_to_bv 8 4) (wz (GzStateS.gz_err g)) E6) as (MI6 & CS6 & CE6 & _).
      eapply (W.format_note _ RNG2 (V_A F) FB (shadow_of FB) (GzStateS.gz_err g));
        [reflexivity|exact ER|lia|lia|exact FB8|lia|lia|exact MI6|exact CE6|exact CS6|exact RE3|exact RS3|].
      intros m7 MU7 WM7 MI7 CS7. replace (shadow_of FB+9) with (shadow_of FB+8+1) in MU7 by lia.
      destruct (DriverAstrSlotAU.shadow F FB RNG2 d3 s c2 sv 64 OK ESP BK F64 LEN SL _ _ _ _ _ E6 MU7 WM7 MI7 CS7) as (E7 & PR67).
      destruct (DriverAstrSlotAU.close_slot F FB RNG2 d3 s c2 sv 64 SL _ _ eq_refl E7) as (FP7 & MC7 & DF7 & DK7).
      assert (PR23' : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m2 m3).
      { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact PR23]. intros a H. right;exact H. }
      assert (PR07 : presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m7).
      { eapply B.presFA_trans37;[exact PR2|]. eapply B.presFA_trans37;[exact PR23'|]. eapply B.presFA_trans37;[exact PR34|].
        eapply B.presFA_trans37;[exact PR45|]. eapply B.presFA_trans37;[exact PR56|exact PR67]. }
      apply EF.evtF_done. cbv beta. unfold GzqS.gz_errnum. rewrite GV. cbn [fst snd].
      eapply B.implMDA_bindD37.
      { eapply (DriverAstrNoteAU.note F FB RNG2 d3 s m7 c2 sv W.pc_note W.fmt_addr SU_A53_H.ZF_gz_offset53
                  (SU_A53_H.off53_line v (GzStateS.gz_err g)) (SU_A53_H.off53_args v (GzStateS.gz_err g)));
          [apply bv_eq;vm_compute;reflexivity|exact OK|exact ESP|exact BK|exact LEN|exact FP7|exact MC7|exact DF7|exact DK7|exact DI3
          |destruct MF3;lia|destruct MF3;unfold ARM_OUT_MAX,ARM_NOTES_MAX in OB;lia|exact FC2|exact offset_format
          |apply SU_A53_H.off53_args_static;assumption|apply SU_A53_H.off53_renders_args;assumption|apply SU_A53_H.off53_fp_calls_args
          |apply SU_A53_H.off53_line_len|apply SU_A53_H.off53_line_bytes]. }
      cbv beta. intros [] d8 s8' RNG8 ms8 POST8. cbn [fst snd] in POST8.
      destruct POST8 as (FK8 & a8 & fc8 & m8 & c8 & RT8 & FC8 & FP8 & MC8 & DF8 & DK8 & PR78 & MF8 & DI8).
      destruct RT8 as (ra8 & k0 & k1 & k2 & l1 & l2 & l3 & l4 & l5 & l6 & l7 & k3 & k4 & k5 & k6 & FR8 & ->).
      apply (B.implMDA_run37 RNG8 _ (fun dx:DS=>((if v <? 0 then DSL_LIBERR else DSL_OK),dx)));[intros;reflexivity|].
      unfold arm_regsSAU. eapply (W.finish _ RNG8 v);[exact VR|]. apply EF.evtF_done.
      eapply (DriverAstrFinishAU.post 53%N F FB RNG RNG8 d d8 s8' m m8 sv 1 _ _ (if v <? 0 then DSL_LIBERR else DSL_OK));
        [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;[exact FK2|exact FK8]|exact FC8|destruct (v <?0);unfold DSL_LIBERR,DSL_OK;lia
        |exists c8;exact MC8|exact DF8|exact DK8|eapply B.presFA_trans37;[exact PR07|exact PR78]
        |exact (ArmKitPA.mf_transA 0 1 d d3 d8 MF3 MF8 ltac:(lia) ltac:(lia))|lia].
 Qed.
End Offset.
