(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOperationsAU DriverAstrTuneReadsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrWantDefRunAU.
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

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrTuneReadsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantDefRunA DriverRuntimeKitA DriverOperationsA DriverCloseSiteA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
#[local] Abbreviation run := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA.
Lemma prefix {rc:runConstT} {A} R (c:Monad.M PStateA A) s Q ms :
  ExecF.evtF psegsAUS R (fun ms' => run R c s Q ms') ms -> run R c s Q ms.
Proof. intro p. unfold run in *. eapply ITreeAU2.implF_evtF;[exact p|intros ms' h;exact h]. Qed.
Lemma bind_model {rc:runConstT} {A B} R (ma:MDA A) (k:A->MDA B) d s (P:A*DS->PStateA->ExecF.footprint->machine_state->Prop) Q ms :
  run R (ma d) s P ms ->
  (forall a d' s' R' ms', P (a,d') s' R' ms' -> run R' (k a d') s' Q ms') ->
  run R (bindD ma k d) s Q ms.
Proof. intros left right. unfold bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind;[exact left|].
  intros [a d'] s' R' ms' h. exact (right a d' s' R' ms' h). Qed.
Theorem operation_5 {rc:runConstT} resv (native : DriverCloseSiteA.close_spec resv) : DriverAstrOperationsAU.operation resv 5%N.
Proof.
  intros F FB R d s lo mid sv ra gp tp t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 s6 s7 s8 s9 t3 t4 t5 t6 FR fc m
    ctx top bk fp (c & inv) len df fk di room bits reserve -> -> f0 _ gz kit.
  pose proof room as ((pc & ticks & space) & prog). unfold ARM_TICKS_MAX in ticks. unfold ARM_OUT_MAX,ARM_NOTES_MAX in space.
  lazymatch goal with |- _ _ ?stage _ _ _ => change stage with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_tune (amallocD resv) afreeD psa_so set_so_psa d) end.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec.ZArmsGen.op_def_tune. rewrite W.entry_address. apply prefix.
  unfold arm_regsSAU. eapply W.entry. apply ExecF.evtF_done.
  lazymatch goal with |- _ ?r (bindD ?ma ?k ?d) ?s ?q ?ms => eapply (bind_model r ma k d s _ q ms) end.
  - eapply (DriverAstrWantDefRunAU.call F FB R d s m c (wz W.p_wd) t0 t1 t2 (wz (ac_sp F)) (wz (ac_s1 F))
      (wz FB) (wz (shadow_of FB)) (wz FB) (wz 2) s6 s7 s8 s9 (wz SHB) (wz (V_A F)) t3 t4 t5 t6
      FR fc lo mid sv resv native a2 a3 a4 a5 a6 a7);
      first [exact ctx|exact top|exact bk|exact len|exact fp|exact reserve|exact inv|exact df|exact fk|exact kit|exact di|exact prog|exact f0|lia].
  - intros w d' s' R' ms' (grown & pv & c' & m' & fc' & (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & fr' & ->) &
        f0' & fp' & inv' & df' & fk' & pres & di' & mf & hit).
    unfold DriverAstrWantResultAU.returned. rewrite (MState.ret_pc_even W.p_wd) by (vm_compute;intuition congruence).
    lazymatch goal with |- _ _ ?stage _ _ _ =>
      assert (route:stage=SA_A05_proof_5.reads05 (DriverAstrTuneReadsAU.tail w) d') by (unfold SA_A05_proof_5.reads05,DriverAstrTuneReadsAU.tail,SA_A05_proof_3.tune_tail05;reflexivity) end.
    rewrite route. clear route.
    exact (DriverAstrTuneReadsAU.read F FB R R' d d' s' m m' c' sv w pv fc'
      y11 y12 y13 y14 y15 y16 y17 y5 y6 y7 s6 s7 s8 s9 y28 y29 y30 y31 fr' ctx top bk len fp' inv'
      (ex_intro _ lo (ex_intro _ mid df')) fk' room mf di' hit f0' pres grown).
Qed.
