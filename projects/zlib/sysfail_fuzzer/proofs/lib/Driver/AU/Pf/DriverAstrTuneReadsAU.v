(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrBoundedAU DriverAstrInputAU DriverAstrTuneCallAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A05_proof_2 SA_A05_proof_5.
 
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState DeflateApi2.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS DslZlibDS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk ITree Arr FP RunConst Frame Bytes Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AFake_iface AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA RTlsA ShadowA StackA ShadowWrA LayoutA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmCells VmRepA DslMonad DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require DslZlib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsD ZArmsGen ArmKitPA BlkDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.PrintfL Require Import Printf_model Printf_zfmts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DU.Sp Require U_zlinesD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Pf Require SU_A05_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Seg Require SU_A15_lib.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_nsiteS A_minvA A_hinsPfA ASpPresSAU ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require deflateReset_siteSA deflateTune_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DeflateTuneWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantResultA.
Module W := DeflateTuneWalkAU.
Local Notation tune_tail05 := SA_A05_proof_3.tune_tail05.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BoundedInputAU ArmInputAU DeflateTuneSuffixAU CoreCallsAU TuneCallA RealOutFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AInstanceFSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require H_u16 U_u8.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
#[local] Abbreviation aptrA := AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA zt zobj).
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation MDA := (DslMonad.MD PStateA aptrA zt zobj).
Local Notation wz z := (Z_to_bv 64 z).


#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
Definition tail w (g l n b:N) := tune_tail05 w (Z.of_N g) (Z.of_N l) (Z.of_N n) (1+Z.of_N b).
Section Read.
Context {rc:runConstT}.
Lemma advance d0 k w pv (d:DS) c p :
  d_pc d<=p<=d_fe d -> vm_wf (sd_pc d p) ->
  ArmKitPA.mfSA k d0 d -> dinv d -> DriverAstrWantResultAU.handle w pv d c ->
  ArmKitPA.mfSA k d0 (sd_pc d p) /\ dinv (sd_pc d p) /\ DriverAstrWantResultAU.handle w pv (sd_pc d p) (set_pc c p).
Proof.
  intros PC WF MF DI H. split.
  - destruct MF;constructor;dvcbnA;first [assumption|lia].
  - split;[destruct DI;constructor;first [exact WF|assumption]|]. destruct w as [[[[slot hn] z] ds]|];exact H.
Qed.
Lemma read F FB (R0 R:ExecF.footprint) d0 d s m0 m c sv w pv fc
  (a1 a2 a3 a4 a5 a6 a7 t0 t1 t2 s6 s7 s8 s9 t3 t4 t5 t6:word) (FR:bvmap 5 word) :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc LR HP AI (arm_ctxA F FB) R d s m c ->
  (exists lo mid,dframeA F FB lo mid sv m) -> dfkA FB m ->
  arm_roomA d0 -> ArmKitPA.mfSA 21 d0 d -> dinv d -> DriverAstrWantResultAU.handle w pv d c -> frm0 fc ->
  presFA AI (arm_ctxA F FB) (winArmSAU F FB) m0 m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (SA_A05_proof_5.reads05 (tail w) d) s
    (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R' /\ arm_postSAU LR HP AI F FB 5%N d0 m0 sv
        (wz (ac_gp F)) (wz RATP_A) r s' R' ms')
    (MS (arm_regsSAU F FB (wz 2) (wz W.p_wd) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz pv)
        a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6)
      FR (wz W.p_wd) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx top bk len fp mc df fk room mf di hand f0 pres grown.
  pose proof (proj2 room) as prog0. pose proof (ArmKitPA.mf_progA _ _ _ mf) as pg. assert (LP:0<zlength (d_prog d)) by (rewrite pg;exact prog0).
  destruct (RealOutFrameAU.open_frame F FB sv m df) as (hw & lo & j & _ & cell & _).
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA; eapply ITreeAU2.implF_evtF;[|intros ms H;exact H]. unfold arm_regsSAU.
  Local Ltac reader F FB R sv hw d0 w pv ctx top bk fp len LP mc df fk cell mf di handle pres cut cont cap model native eq bound mc2 df2 fk2 cell2 mf2 di2 h2 pr2 :=
    lazymatch type of mc with MemInvAc _ _ _ _ _ ?d1 ?s ?mm ?c1 =>
      let rel := fresh in let wf := fresh in pose proof mc as (? & ? & ? & _ & rel & wf & _);
      let mo := fresh in pose proof (model HP _ _ d1 c1 rel wf) as mo;
      lazymatch cap with false => destruct mo as (eq & _);pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.U_u8.u8_val_range c1 (to_bytes (d_prog d1))) as bound | _ => destruct mo as (eq & _ & bound) end;
      clear rel wf;
      eapply cut; eapply ExecF.evtF_cut;
      [ eapply (native cap F FB R d1 s mm c1 sv hw); first [exact ctx|exact top|exact bk|exact fp|exact len|exact mc|exact df|exact fk|exact cell|exact LP|lia]
      | let mm2:=fresh "mem" in let step:=fresh in let keep:=fresh in
        intros ? (? & ? & ? & ? & ? & ? & ? & ? & mm2 & -> & step & _ & mc2 & df2 & fk2 & cell2 & keep);
        cbn [ArmInputAU.value ArmInputAU.cursor ArmInputAU.entry] in step,mc2 |- *;
        rewrite (MState.ret_pc_even cont) by (vm_compute;intuition congruence);
        let wf2 := fresh in pose proof mc2 as (? & ? & ? & _ & _ & wf2 & _);
        destruct (advance d0 21 w pv d1 c1 _ step wf2 mf di handle) as (mf2 & di2 & h2);
        pose proof (ASpPresSAU.presFA_trans AI _ _ _ _ _ pres keep) as pr2 ]
    end.
  reader F FB R sv hw d0 w pv ctx top bk fp len LP mc df fk cell mf di hand pres W.first W.p_good 258 SA_A05_proof_2.cursor16_model05 DriverAstrBoundedAU.read model_read1 bound_read1 invariant_read1 driver_read1 fake_read1 cell_read1 frame_read1 valid_read1 handle_read1 preserved_read1.
  reader F FB R sv hw d0 w pv ctx top bk fp len LP invariant_read1 driver_read1 fake_read1 cell_read1 frame_read1 valid_read1 handle_read1 preserved_read1 W.second W.p_lazy 258 SA_A05_proof_2.cursor16_model05 DriverAstrBoundedAU.read model_read2 bound_read2 invariant_read2 driver_read2 fake_read2 cell_read2 frame_read2 valid_read2 handle_read2 preserved_read2.
  reader F FB R sv hw d0 w pv ctx top bk fp len LP invariant_read2 driver_read2 fake_read2 cell_read2 frame_read2 valid_read2 handle_read2 preserved_read2 W.third W.p_nice 258 SA_A05_proof_2.cursor16_model05 DriverAstrBoundedAU.read model_read3 bound_read3 invariant_read3 driver_read3 fake_read3 cell_read3 frame_read3 valid_read3 handle_read3 preserved_read3.
  reader F FB R sv hw d0 w pv ctx top bk fp len LP invariant_read3 driver_read3 fake_read3 cell_read3 frame_read3 valid_read3 handle_read3 preserved_read3 W.choice W.p_byte false SA_A05_proof_2.cursor8_model05 DriverAstrInputAU.read model_read4 bound_read4 invariant_read4 driver_read4 fake_read4 cell_read4 frame_read4 valid_read4 handle_read4 preserved_read4.
  apply ExecF.evtF_done. unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA. rewrite (SA_A05_proof_5.eval_reads05 (tail w) _ _ _ _ _ _ _ _ _ _ model_read1 model_read2 model_read3 model_read4).
  unfold tail. rewrite !N2Z.inj_mod, !Z2N.id by lia.
  eapply (DeflateTuneSuffixAU.sa5_suffix05 LR HP AI DriverAstrTuneCallAU.tune_call DriverAstrCallsAU.note);
    first [exact ctx|exact top|exact bk|exact fp|exact invariant_read4|exact driver_read4|exact fake_read4|exact room|exact frame_read4|exact valid_read4|exact handle_read4|exact f0|
           exact bound_read1|exact bound_read2|exact bound_read3|exact bound_read4|exact preserved_read4|exact grown].
Qed.
End Read.
