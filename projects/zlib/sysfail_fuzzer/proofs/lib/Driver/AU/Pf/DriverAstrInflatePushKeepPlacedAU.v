(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushKeepInsertionAU DriverAstrInflatePushKeepOutcomeAU DriverAstrInflatePushKeepSupportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedOutcomeAU DriverAstrRetainedPlacedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells AddrEval.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmCells VmRepA DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS SysState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA ArmKitPA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_hsiteS RuntimeInsertionA DriverRuntimeKitA DriverCloseSiteA
 DriverCloseDepthA SpillFrameAU ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferPendingAU BufferFileAU BufferOutcomeAU BufferKeepAfterAU BufferKeepWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferPlacedAU InflatePushKeepOutcomeA InflatePushKeepTrackerA InflatePushKeepInsertionA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section Place.
 Context {rc:runConstT}. Variable old_stream:Z.
 Variables (file:bool) (src:Z) (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (s:PStateA) (d0 d:dstate AsanCtrl.aptr zt zobj) (m0 m:mem) (c:vmc).
 Variables (kind q:Z) (bs:list Z) (o:zobj) (LA LBL:list (AsanCtrl.aptr*Z*Z)) (er:word) (lo mid:list BvBase.byte) (sv:list word).
 Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (FR:bvmap 5 word) (fc:bv 32).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).
 #[local] Abbreviation n := (zlength bs).
 #[local] Abbreviation frame := (DriverAstrRetainedOutcomeAU.frame FB lo mid sv).
 #[local] Abbreviation Q := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.post F FB d0 m0 lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 old_stream).
 #[local] Abbreviation killD := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
 #[local] Abbreviation tree := (DriverAstrRetainedPlacedAU.tree resv d kind bs o).
 Theorem run (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) :
  q<>old_stream -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepSupportAU.pending old_stream bs q) hp AI G R d s m c LA LBL er -> dinv d -> mfSA 0 d0 d -> 0<zlength (d_prog d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.save file m sp ra s0 s1 s2 s3 s4 -> dframeA F FB lo mid sv m ->
  presFA AI G (winVA G) m0 m -> 0<q<2^64 -> 0<=n<2^64 ->
  ((kind=DslZlib.K_RAW /\ o=ZO_raw bs) \/ (kind=DslZlib.K_ZBUF /\ o=ZO_zbuf bs)) -> Forall (fun b=>0<=b<256) bs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R tree s (fun r s' R' ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ Q r s' R' ms')
  (MS (mkR (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.copied file)) (wz (sp + -48)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz n) (wz kind) a0 a1 a2 a3 a4 a5 a6 a7
    (wz (V_A F)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.dst3 file src q) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.dst4 file q s4) s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
    FR (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.copied file)) fc None m (seg_rom psegsAUS)).
 Proof.
  intros different ctx top fake len fp inv di mf prog save df kept ptr bytes kinds values kit reserved ticks even f0.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ kit) as [[_ [_ locale]] _].
  pose proof ctx as (_ & low & depth & height & ceiling & _ & _ & limit & _). pose proof (@ATOP_lo rc).
  pose proof fp as (rstack & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  pose proof inv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & mi & stack & _).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepAfterAU.put with (lo:=ac_lo F) (ra:=ra) (s0:=s0) (s1:=s1) (s2:=s2) (s3:=s3);
    first [exact save|exact mi|lia|solve [eapply ExecF.rng_sub';[exact rstack|lia]]|idtac].
  - apply (proj1 (stk_split psegsAUS m (ac_lo F) (sp + -48) (ac_sp F) stack ltac:(lia))).
  - intros _. apply ExecF.evtF_done.
    unfold DriverAstrRetainedPlacedAU.tree,DslMonad.bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepInsertionAU.call old_stream resv F FB R s d m c LA LBL er frame kind q bs o ra t0 t1 t2 s0 s1 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 FR fc native);
        first [exact different|exact ctx|exact top|exact fake|exact fp|exact inv|exact di|exact prog|exact df|exact ptr|exact bytes|exact kinds|exact values|exact locale|exact kit|exact reserved|exact ticks|exact even|exact f0|idtac].
      rewrite DriverAstrRetainedOutcomeAU.frame_size by exact len. lia.
    + intros [slot after] s' R' ms' (grow & post). apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret,ExecF.evtF_done. split;[exact grow|].
      exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.complete F FB d0 m0 lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 old_stream d m LA kind bs o q slot after s' R' ms' ctx fake di mf kept post).
 Qed.
End Place.
