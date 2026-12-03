(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require KeepDefsSAU SAU_fr_RK.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrFinishAU DriverAstrNoteAU DriverAstrRepAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require ClosePrintAU CloseCountAU CloseTailWalkAU GzipNoteAU GzipFinishAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A58_k0 SU_A35_lib.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.
Module W:=CloseTailWalkAU.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Section Report.
 Context {rc:runConstT}.
 Definition finish (v:N) (r cl:Z) (d:DS) :=
   bindD (znote psa_so set_so_psa (SU_A58_k0.Fmt58U.line58U v r cl (sysm_nfds (zt_sys (DState.d_t d)))))
      (fun _=>retD (if r=?0 then DSL_OK else DSL_LIBERR)) d.
 Lemma report F FB R0 R (d0 d:DS) s m0 m c sv k v r cl
     (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s8 s9 s10 s11 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists ll mid,dframeA F FB ll mid sv m) -> dfkA FB m ->
  dinv d -> d_out_bytes d+239<2^63 -> frm0 fc -> mfSA k d0 d -> 0<=k<=63 ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  (v<3)%N -> -2^31<=r<2^31 -> 0<=cl<=1 -> s11=wz (V_A F) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (finish v r cl d) s
    (fun z sx Rx ms=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx /\ arm_postSAU lr hp AI F FB 58%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) z sx Rx ms)
    (MS (arm_regsSAU F FB (wz (Z.of_N v)) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
         (wz cl) (wz r) s8 s9 s10 s11 t3 t4 t5 t6) FR (wz W.count) fc None m (seg_rom psegsAUS)).
 Proof.
  intros OK EQ BK LEN FP MC DF DK DI OB FC MF KB PR FK V RR CL SAV.
  set (nf:=sysm_nfds (zt_sys (DState.d_t d))). assert (NR:-2^31<=nf<2^31).
  { pose proof (SU_A35_lib.nfds_range35 (zt_sys (DState.d_t d))). unfold nf,NFD in *;lia. }
  pose proof (vw_cur _ (di_wf _ DI)) as PC.
  unfold finish. fold nf. eapply B.implMDA_bindD37.
  { apply B.implMDA_prefix37. unfold arm_regsSAU. eapply W.begin_count.
    eapply ExecF.evtF_cut.
    - eapply (CloseCountAU.stat_nfds_roSA R (proj1 (proj2 (proj2 FP))) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (zt_sys (DState.d_t d))).
      all:destruct MC as (la & lb & er & M);unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_minvA.MemInvAo in M;tauto.
    - intros ms (u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & ->).
      rewrite (ret_pc_even W.after_count) by (vm_compute;repeat split;congruence). fold nf. eapply W.begin_note. apply ExecF.evtF_done.
      subst s11. eapply (DriverAstrNoteAU.note F FB R d s m c sv W.after_note W.fmt SU_A58_k0.Fmt58U.FMT58U
        (SU_A58_k0.Fmt58U.line58U v r cl nf) (ClosePrintAU.args v r cl nf));
        [apply bv_eq;vm_compute;reflexivity|exact OK|exact EQ|exact BK|exact LEN|exact FP|exact MC|exact DF|exact DK|exact DI|lia
        |exact OB|exact FC|exact ClosePrintAU.format|apply ClosePrintAU.arguments;lia|apply SU_A58_k0.Fmt58U.renders58U;lia
        |apply SU_A58_k0.fp_calls58U|apply SU_A58_k0.line58U_len;exact V|apply SU_A58_k0.line58U_bytes;exact V]. }
  cbv beta;intros [] dx sx Rx ms POST. cbn [fst snd] in POST.
  destruct POST as (grow & ax & fx & mx & cx & regs & FX & FPx & MCx & DFx & DKx & PRES & MFx & DIx).
  destruct regs as (rx & u0 & u1 & u2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & ->).
  apply (B.implMDA_run37 Rx _ (fun state:DS=>(if r=?0 then DSL_OK else DSL_LIBERR,state)));[intros;reflexivity|].
  unfold arm_regsSAU. apply W.finish;[exact RR|]. apply ExecF.evtF_done.
  eapply (DriverAstrFinishAU.post 58%N F FB R0 Rx d0 dx sx m0 mx sv (k+1));
    [eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans;eassumption|exact FX|unfold DSL_OK,DSL_LIBERR;destruct (r=?0);lia|now exists cx|exact DFx|exact DKx
    |eapply B.presFA_trans37;eassumption|eapply mf_transA;[exact MF|exact MFx|lia|lia]|lia].
 Qed.
End Report.
