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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg LayoutA ShadowA StackA RTlsA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA LocalCursorA LibRepA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfPrefixAU GzipPrintfNoteKeepAU GzipPrintfErrorKeepAU SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A48_note.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzPrintfArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipPrintfBranchesAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU.
Import ListNotations.
Local Open Scope Z_scope.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
Local Notation wz := (Z_to_bv 64).
Local Notation LR := LibRepFullA.librepFullA.
Local Notation HP := LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
Module U := U_u8.
Module B := GzipPrintfPrefixAU.
Module N := GzipPrintfNoteKeepAU.

Module E := GzipPrintfErrorKeepAU.
Module S := SAU_A53_state.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Section Return.
  Context {rc:runConstT}.
  Variables (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (m:mem) (sv:list word).
  Definition post (rv:Z * DS) s' R' ms' :=
    let '(r,d') := rv in OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
    exists (a0 s6 s7 s8 s9 s10 s11:word) fc mx cx lo mid,
      S.ret53 F FB (wz r) SAU_DEPI a0 s6 s7 s8 s9 s10 s11 fc mx ms' /\ frm0 fc /\
      N.state F FB R' d' s' mx cx lo mid sv /\
      presFA AI (arm_ctxA F FB) (winArmSAU F FB) m mx /\ mfSA 1 d d' /\ 0 <= r <= 2 /\ (KeepDefsSAU.astr_okSAU m -> KeepDefsSAU.astr_okSAU mx).

  Theorem finish d0 x s c lo mid slot hn pv r g class width
    (ra t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s9 s10  t3 t4 t5 t6:word) fr fc :
    actx_okA F -> ac_sp F = ac_s1 F + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
    length sv = 13%nat -> N.state F FB R d s m c lo mid sv -> dinv d -> frm0 fc ->
    arm_roomA d0 -> mfSA 17 (sd_pc d0 x) d -> (slot < 16)%N ->
    nthN slot (d_h d) h_empty = {| h_kind := K_GZ; h_p := Some (ZO_gz g); h_n := hn |} ->
    nthN slot (pws c) 0 = pv -> 0 < pv -> 0 <= class < 9 -> 0 <= width <= GzPrintfArmS.ASTR_MAX -> -2^31 <= r < 2^31 ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R
      (bindD (znote psa_so set_so_psa (SU_A48_note.ps48_line class width r (GzStateS.gz_err g)))
        (fun _ => retD (if r <? 1 then 1 else 0)) d) s post
      (MS (arm_regsSAU F FB (wz class) ra (wz (ac_gp F)) (wz RATP_A)
        t0 t1 t2 (wz r) a1 a2 a3 a4 a5 a6 a7 (wz pv) (wz width) (wz (FB+128)) s9 s10 (wz (V_A F)) t3 t4 t5 t6)
        fr (wz GzipPrintfBranchesAU.SA48_RET_PF) fc None m (seg_rom psegsAUS)).
  Proof.
    intros OK SP BK LS ST DI F0 ROOM MF SI HG PW PV LV STR RC.
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply ExecF.evtF_cut.
    { eapply (E.driver_error F FB R d s m c lo mid sv slot hn pv r g); eassumption. }
    intros ms (lo1 & mid1 & u0 & u1 & u2 & v6 & v7 & u3 & u4 & u5 & u6 & fr1 & fc1 & m1 & -> & F1 & ST1 & ER & PR1 & BUF1).
    apply ExecF.evtF_done. unfold bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
    { eapply (N.note F FB R d0 x d s m1 c lo1 mid1 sv class width r (GzStateS.gz_err g)); eassumption. }
    cbv beta. intros [u d2] s2 R2 ms2 (FP2 & ra2 & t02 & t12 & t22 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 &
      t32 & t42 & t52 & t62 & fr2 & fc2 & m2 & c2 & -> & F2 & ST2 & PR2 & MF2 & BUF2).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. eapply B.leave; [exact RC|]. apply ExecF.evtF_done.
    split; [exact FP2|]. exists b0, (wz pv), (wz width), (wz (FB+128)), (wz r), s10, (wz (V_A F)), fc2, m2, c2, lo1, mid1.
    split; [repeat eexists; reflexivity|]. split; [exact F2|]. split; [exact ST2|]. split; [|split; [exact MF2|split; [destruct (r <? 1); lia|auto]]].
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans; [exact PR1|exact PR2].
  Qed.
End Return.
