(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushKeepAllocatedAU DriverAstrInflatePushKeepOutcomeAU DriverAstrInflatePushKeepPlacedAU DriverAstrInflatePushKeepSupportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedCallerFrameAU DriverAstrRetainedCopyCallAU DriverAstrRetainedCopyStateAU DriverAstrRetainedPlacedAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferPendingAU BufferCopyViewAU BufferCopyStateAU BufferCopyCallAU BufferCallerFrameAU BufferSourceAU BufferPlacedAU BufferOutcomeAU BufferKeepAfterAU BufferKeepWalkAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require InflatePushKeepAllocatedA InflatePushKeepPlacedA InflatePushKeepOutcomeA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section Granted.
 Context {rc:runConstT}. Variable old_stream:Z.
 Variables (source:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.origin) (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (s:PStateA) (before:dstate AsanCtrl.aptr zt zobj) (m0 m:mem) (c:vmc).
 Variables (kind:Z) (bs:list Z) (o:zobj) (p:AsanCtrl.aptr) (A:Z) (LA LBL:list (AsanCtrl.aptr*Z*Z)) (er:word) (tab:Z->option Z) (lo mid:list BvBase.byte) (sv:list word).
 Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (FR:bvmap 5 word) (fc:bv 32).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).
 #[local] Abbreviation n := (zlength bs).
 #[local] Abbreviation q := (A+16).
 #[local] Abbreviation src := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.argument source).
 #[local] Abbreviation file := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.file source).
 #[local] Abbreviation fixed := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed tab).
 #[local] Abbreviation head := ((p,A,16+n)::LA).
 #[local] Abbreviation d := (FilingModel.grant before p (16+n)).
 #[local] Abbreviation Q := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.post F FB before m0 lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 old_stream).
 Theorem run (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (junk:list BvBase.byte) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.active old_stream before (pws c) -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAo fixed hp AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL -> dinv d -> 0<zlength (d_prog d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.save file m sp ra s0 s1 s2 s3 s4 -> dframeA F FB lo mid sv m ->
  presFA AI G (winVA G) m0 m -> 0<n<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.capacity source -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.member source LA ->
  bytes_at psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.address source) (to_bytes bs) -> rw_cells psegsAUS m q [CB (length bs) junk] ->
  ((kind=DslZlib.K_RAW /\ o=ZO_raw bs) \/ (kind=DslZlib.K_ZBUF /\ o=ZO_zbuf bs)) -> Forall (fun b=>0<=b<256) bs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (DriverAstrRetainedPlacedAU.tree resv d kind bs o) s (fun r s' R' ms'=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ Q r s' R' ms')
  (MS (mkR (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.allocated file)) (wz (sp + -48)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz n) (wz kind) (wz q) a1 a2 a3 a4 a5 a6 a7
      (wz (V_A F)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.saved3 file src s3) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
     FR (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.allocated file)) fc None m (seg_rom psegsAUS)).
 Proof.
  intros selected ctx top fake len fp inv old di prog save df kept bound old_member data fresh kinds values kit reserved ticks even f0.
  pose proof ctx as (_ & low & depth & height & ceiling & _). pose proof (@ATOP_lo rc) as floor. pose proof (@ATOP_hi rc) as high.
  unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top. pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof inv as (_ & _ & _ & _ & _ & heap & _). pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.StreamAreaA.payload_geometry G R s m p A LA LBL n ltac:(lia) heap) as (_ & ptr & _ & _ & img & below & _).
  apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_zallocA.implMDA_prefix. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepAfterAU.copy file);[exact ptr|].
  replace (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepAfterAU.source file src) with (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.address source) by (destruct source as [[]|k a];reflexivity).
  eapply ExecF.evtF_cut.
  { eapply (DriverAstrRetainedCopyCallAU.call source G R d s m c tab p A (sp + -48) LA LBL er bs junk);
      first [exact site|exact fp|exact inv|exact data|exact fresh|exact bound|exact old_member|change (ac_lo F+4096 <= sp+ -48 <= ac_sp F-32);lia|change (ac_sp F-131072+4096<=sp+ -48);lia]. }
  intros ms (y5 & y6 & y7 & y11 & y12 & y13 & y14 & y15 & y16 & y17 & y28 & y29 & y30 & y31 & mx & -> & mu & mono & mi & copied & shadow & stack).
  assert (copied_bytes:bytes_at psegsAUS mx q (to_bytes bs)).
  { pose proof (proj2 (proj1 copied)) as B. cbn [cells_bytes cbytes] in B. now rewrite app_nil_r in B. }
  destruct (DriverAstrRetainedCopyStateAU.keep G R s d before m mx c p A n (sp + -48) LA LBL er tab ltac:(lia) site
     ltac:(change (ac_lo F+4096<=sp+ -48);lia) ltac:(change (sp+ -48<=ac_sp F);lia) inv old eq_refl eq_refl eq_refl eq_refl mu mono mi)
     as (old' & opened & pres).
  destruct (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepAllocatedAU.before_insertion old_stream G R before d s mx c p A bs LA LBL er tab selected ltac:(lia) opened old' eq_refl eq_refl copied_bytes) as [different pending].
  pose proof (presFA_weakenSA AI G (fun _=>False) (winVA G) m mx ltac:(tauto) pres) as narrow.
  destruct (DriverAstrRetainedCallerFrameAU.from_above F FB R d s m mx c head LBL er file ra s0 s1 s2 s3 s4 lo mid sv fixed ctx top fake len inv)
    as (save' & df' & pr).
  - intros B cs rw bottom cap. eapply rw_cells_transport;[exact rw|exact mu|exact mono|]. change (disjoint_from [(q,q+n);((sp + -48)-4096,sp + -48)] B (Z.of_nat (cells_size cs))). cbn [disjoint_from]. repeat split;lia.
  - exact narrow.
  - exact save.
  - exact df.
   - assert (kit':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx) by (pose proof opened as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & globals & _);exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep G _ m mx kit pres globals)).
    assert (kept':presFA AI G (winVA G) m0 mx) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact kept|exact pr]).
    pose proof (FilingModel.granted before p (16+n) ltac:(pose proof (vw_cur _ (di_wf _ di)) as CUR;exact (proj1 (proj2 CUR)))) as mf.
    assert (nmax:0<=n<2^64) by (pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.capacity_bounds source);lia).
    replace (ret_pc (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.copied file))) with (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.copied file)) by (destruct file;apply bv_eq;vm_compute;reflexivity).
    apply ExecF.evtF_done. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepPlacedAU.run old_stream file src resv F FB R s before d m0 mx c kind q bs o head LBL er lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc native);
       first [exact different|exact ctx|exact top|exact fake|exact len|exact fp|exact pending|exact di|exact mf|exact prog|exact save'|exact df'|exact kept'|exact ptr|exact nmax|exact kinds|exact values|exact kit'|exact reserved|exact ticks|exact even|exact f0].
 Qed.
End Granted.
