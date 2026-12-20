(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ShadowGzipHandle.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.GzipMismatch Require RejectAsan.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg SASpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A37_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.LibRepFullA.librepFullA.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSA.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CloseReportA CloseCallA CloseContextA CloseForgetSiteA CloseWrongModeA CloseTailWalkA ClosePathA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require DriverRuntimeKitA PinnedGzipCloseA ASpKitTDSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCloseFullSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require GzCloseArmS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require Import CloseModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A58_k0 SU_A35_lib.
Module B:=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A37_proof.
Module W:=ClosePathA.
Local Notation DS := (dstate AsanCtrl.aptr zt zobj).
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require SysCellsP.
Section Run.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Variables (comp:PinnedGzipCloseA.compress resv) (init:PinnedGzipCloseA.initialize resv).
 Local Notation close := (GzCloseArmS.gzc_call (amallocD resv) afreeD).
 Definition body k i (e:handle zobj) g := bindD (close (number k) g) (fun r (dx:DS)=>
   if closes k (h_n e) then CloseReportA.finish (number k) r 1 (hclr i dx) else CloseReportA.finish (number k) r 0 dx).
 Lemma right_model k g : accepts k g -> close (number k) g=GzCloseFullSA.gzclose_zA resv g.
 Proof. destruct k;cbn [number accepts];intro M;unfold GzCloseArmS.gzc_call,GzCloseFullSA.gzclose_zA;
    first [reflexivity|rewrite (CloseModel.selects _ Reader _ M),M;reflexivity|rewrite (CloseModel.selects _ Writer _ M),M;reflexivity]. Qed.
 Lemma execute k F FB R0 R (d0 d:DS) s m0 m c sv i e g pv
    (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 s7 s8 s9 s10 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SA_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk FB (FB+1024) ->
  length sv=13%nat -> fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  dinv d -> ShadowGzipHandle.source d c i e g pv -> 0<zlength(d_prog d) -> d_out_bytes d+239<2^63 -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> DriverRuntimeKitA.kit m -> frm0 fc ->
  mfSA 0 d0 d -> presFA AI (arm_ctxA F FB) (winArmSA F FB) m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A.ImplA.implMDA R (body k i e g d) s
   (fun z sx Rx ms=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk (ac_L F) R0 Rx /\
      arm_postSA lr hp AI F FB 58%N d0 m0 sv (wz (ac_gp F)) (wz RATP_A) z sx Rx ms)
   (MS (arm_regsSA F FB (wz (Z.of_N (number k))) (wz (W.resume k)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv) a1 a2 a3 a4 a5 a6 a7
      (wz pv) s7 (W.save8 k (h_n e) s8) (W.save9 k (h_n e) s9) s10 (wz SHB) t3 t4 t5 t6) FR (wz (W.target k)) fc None m (seg_rom psegsAS)).
 Proof.
  intros OK ESP BK LEN FP MC (lo & mid & DF) DK DI SRC PL OB BUD RSV RT FC MF PR0 FK0.
  destruct (CloseContextA.selected _ _ _ _ _ _ _ _ _ _ MC SRC) as (SEL & MODE).
  pose proof (CloseModel.matching k g (h_n e) MODE) as VALID.
  pose proof SRC as (PVR & IR & TAG & HK & HG & HE & HP).
  assert (TAGS:h_n e=1 \/ h_n e=2) by (unfold DslZlibS.GZ_R,DslZlibS.GZ_W in MODE;tauto).
  assert (RET:ret_pc (wz (W.resume k))=wz (W.resume k)) by (destruct k;apply bv_eq;vm_compute;reflexivity).
  assert (EVEN:bv_unsigned (wz (W.resume k)) mod 2=0) by (destruct k;reflexivity).
  assert (V:(number k<3)%N) by (destruct k;reflexivity||discriminate).
  pose proof (vw_cur _ (di_wf _ DI)) as PC.
  unfold body. destruct (closes k (h_n e)) eqn:C.
  - rewrite (right_model k g VALID). destruct (proj1 (MemInvAc_iff lr hp AI _ _ _ _ _ _) MC) as (la & lb & er & MO).
      assert (ER:er=wz (zt_errno (DState.d_t d))) by (unfold MemInvAo in MO;tauto). subst er. eapply B.implMDA_bindD37.
    { unfold arm_regsSA. eapply (CloseCallA.call resv comp init k F FB R d s m c la lb i e g pv);
       [exact OK|exact ESP|exact BK|exact FP|exact MO|exact DI|exact SRC|exact RSV|exact EVEN|exact FC|exact RT|exact BUD|exact VALID]. }
    cbv beta;intros r dx sx Rx msx (RR & FK & FRAME & y0 & y1 & y2 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y3 & y4 & y5 & y6 & fx & fl & mx & lbl & -> & FRM & PN & P0 & ST & DD).
    rewrite RET. destruct (CloseContextA.restore F FB R Rx d dx s sx m mx c sv lo mid _ lbl i OK ESP BK FP LEN DF DK MC PN FK P0 ST) as (FPx & DFx & DKx & PRx).
    destruct (CloseModel.released_frame d dx i ltac:(lia) FRAME) as (MFx & OBx).
    assert (PLx:0<zlength (d_prog dx)) by (change (0<zlength(d_prog (hclr i dx)));rewrite (mf_progA _ _ _ MFx);exact PL).
    apply B.implMDA_prefix37. eapply W.returned with (tag:=h_n e);[exact TAGS|]. intros bb. rewrite C.
    eapply (CloseForgetSiteA.clear F FB Rx dx sx mx c sv lo mid _ lbl i (h_n e) pv);[exact OK|exact ESP|exact BK|exact LEN|exact FPx|exact PN|exact DFx|exact DKx|exact PLx|lia|exact SEL|exact IR|].
    intros mf cf ry u0 u1 u2 v0 v1 v2 v3 v4 v5 v6 v7 u3 u4 u5 u6 MCf DFf DKf PRf. apply ExecF.evtF_done.
    eapply (CloseReportA.report F FB R0 Rx d0 (hclr i dx) sx m0 mf cf sv GzCloseM.GZCLOSE_TICKS_S (number k) r 1);
      [exact OK|exact ESP|exact BK|exact LEN|exact FPx|exact MCf|now exists lo,mid|exact DKf|now apply ASpKitTDSA.dinv_clear_slotA
      |change (d_out_bytes dx+239<2^63);lia|exact FRM|exact (mf_transA 0 _ _ _ _ MF MFx ltac:(lia) ltac:(unfold GzCloseM.GZCLOSE_TICKS_S;lia))
      |unfold GzCloseM.GZCLOSE_TICKS_S;lia|eapply B.presFA_trans37;[exact PR0|eapply B.presFA_trans37;eassumption]|eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AFpZone.fpk_trans;eassumption
      |exact V|exact RR|lia|reflexivity].
  - assert (NO:close (number k) g=@retD PStateA AsanCtrl.aptr zt zobj Z (-2)).
    { destruct k;[discriminate| |];unfold GzCloseArmS.gzc_call;cbn [number];rewrite VALID;reflexivity. }
    rewrite NO. eapply (B.implMDA_run_bind37 R _ _ d (-2,d));[intros;reflexivity|]. cbn [fst snd].
    apply B.implMDA_prefix37. unfold arm_regsSA.
    set (read:=match k with Reader=>true | _=>false end).
    assert (MODE':gz_mode g=if read then GzStateS.GZ_WRITE else GzStateS.GZ_READ) by (destruct k;[discriminate|exact VALID|exact VALID]).
    assert (TARGET:W.target k=if read then AddrAS.f_gzclose_r else AddrAS.f_gzclose_w) by (destruct k;[discriminate|reflexivity|reflexivity]).
    rewrite TARGET. eapply (CloseWrongModeA.call read (RejectAsan.verified read) F FB R d s m c sv i g pv);
       [exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MC|now exists lo,mid|exact DK|exact DI|lia|exact MODE'|exact IR|now rewrite HE|exact HP|].
    intros b1 b2 b3 mx (FPx & MCx & DFx & DKx) PRx. rewrite RET. eapply W.returned with (tag:=h_n e);[exact TAGS|].
    intro bb. rewrite C. apply ExecF.evtF_done.
    eapply (CloseReportA.report F FB R0 R d0 d s m0 mx c sv 0 (number k) (-2) 0);
       [exact OK|exact ESP|exact BK|exact LEN|exact FP|exact MCx|exact DFx|exact DKx|exact DI|exact OB|exact FC|exact MF|lia
       |eapply B.presFA_trans37;eassumption|exact FK0|exact V|lia|lia|reflexivity].
 Qed.
End Run.
