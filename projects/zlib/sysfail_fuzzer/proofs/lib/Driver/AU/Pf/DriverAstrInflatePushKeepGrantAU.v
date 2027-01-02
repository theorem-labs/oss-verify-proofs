(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInflatePushKeepGrantedAU DriverAstrInflatePushKeepOutcomeAU DriverAstrInflatePushKeepSupportAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRetainedCallerFrameAU DriverAstrRetainedGrantAU DriverAstrRetainedPlacedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrNewStreamStateAU DriverAstrRepAU DriverAstrStreamLawsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA DriverDispatchA NewStreamStateA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferGrantAU BufferGrantedAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require BufferGrantControlAU InflatePushKeepTrackerA InflatePushKeepOutcomeA InflatePushKeepGrantedA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section Allocate.
 Context {rc:runConstT}. Variable old_stream:Z.
 Variables (source:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.origin) (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (s:PStateA) (d:dstate AsanCtrl.aptr zt zobj) (m0 m:mem) (c:vmc).
 Variables (kind:Z) (bs:list Z) (o:zobj) (lo mid:list BvBase.byte) (sv:list word).
 Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11:word) (FR:bvmap 5 word) (fc:bv 32).
 #[local] Abbreviation G := (arm_ctxA F FB).
 #[local] Abbreviation sp := (ac_s1 F).
 #[local] Abbreviation n := (zlength bs).
 #[local] Abbreviation src := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.argument source).
 #[local] Abbreviation file := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.file source).
 #[local] Abbreviation ret := (wz (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.allocated file)).
 #[local] Abbreviation Q := (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.post F FB d m0 lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 old_stream).
 Definition after (r:bool*dstate AsanCtrl.aptr zt zobj) s' R' ms' :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R' (if fst r then DriverAstrRetainedPlacedAU.tree resv (snd r) kind bs o else DslMonad.retD tt (snd r)) s'
   (fun r2 s2 R2 ms2=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R2 /\ Q r2 s2 R2 ms2) ms'.
 Theorem run (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) (t0 t1 t2 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6:word) :
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.active old_stream d (pws c) -> actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  MemInvAc lr hp AI G R d s m c -> dinv d -> 0<zlength (d_prog d) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.save file m sp ra s0 s1 s2 s3 s4 -> dframeA F FB lo mid sv m ->
  presFA AI G (winVA G) m0 m -> 0<n<=OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.capacity source -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.located source m ->
  bytes_at psegsAUS m (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.address source) (to_bytes bs) -> ((kind=DslZlib.K_RAW /\ o=ZO_raw bs) \/ (kind=DslZlib.K_ZBUF /\ o=ZO_zbuf bs)) -> Forall (fun b=>0<=b<256) bs ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> bv_unsigned ra mod 2=0 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N n) d) s after
   (MS (mkR ret (wz (sp + -48)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz n) (wz kind) (wz (V_A F)) (wz n) a2 a3 a4 a5 a6 a7
      (wz (V_A F)) (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepWalkAU.saved3 file src s3) s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_zalloc) fc None m (seg_rom psegsAUS)).
 Proof.
  intros selected ctx top fake len fp closed di prog save df kept bound loc data kinds values kit reserved ticks even f0.
  assert (size:0<n<=65536) by (pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.capacity_bounds source);lia).
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) closed) as (LA & LBL & er & inv).
  pose proof inv as (_ & _ & _ & _ & scratch0 & heap0 & _).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.find G R s m LA LBL source d loc scratch0 heap0) as owned.
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { eapply (DriverAstrRetainedGrantAU.call resv F FB R d s m c n 48 LA LBL er);first [exact selected|exact ctx|exact top|exact fake|exact fp|exact inv|exact reserved|lia|reflexivity]. }
  intros [ok dx] sx Rx ms (grow & y5 & y6 & y7 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & mx & -> & common & hull & step).
  assert (rnext:fpA F Rx) by (change (fpA G Rx);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le (ac_L F) R Rx grow)|exact fp]).
  destruct (DriverAstrRetainedCallerFrameAU.keep F FB R d s sx m mx c LA LBL er file ra s0 s1 s2 s3 s4 lo mid sv ctx top fake len inv common save df) as (save' & df' & pres).
  assert (kept':presFA AI G (winVA G) m0 mx) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ASpPresSAU.presFA_trans;[exact kept|exact pres]).
  assert (kit':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit mx) by (pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & globals & _);exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep G _ m mx kit pres globals)).
  assert (RPC:ret_pc ret=ret) by (destruct file;apply bv_eq;vm_compute;reflexivity). rewrite RPC.
  unfold after;cbn [fst snd]. destruct ok.
  - destruct step as (p & A & -> & -> & blk & live & vat & rel & wf & chain & scratch & heap & [(tab & original) buffer] & fresh & _). pose proof (conj original buffer) as old.
    set (cg:=set_arena c A (mv_live c+ (16+n))).
    assert (opened:MemInvAo (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrStreamLawsAU.fixed tab) hp AI G Rx (FilingModel.grant d p (16+n)) sx mx cg ((p,A,16+n)::LA) LBL er).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.close G d s sx R Rx m mx c LA LBL er (sp + -48) site inv grow hull common);
        first [exact vat|exact rel|exact wf|exact chain|exact scratch|exact heap|solve [intro H;exact H]|reflexivity|idtac].
      eapply (DriverAstrStreamLawsAU.fixed_arena tab);[reflexivity|reflexivity|reflexivity|reflexivity|exact old]. }
    assert (okay:dinv (FilingModel.grant d p (16+n))) by (eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zgrantA_dinv;[exact di|lia|exact live]).
    pose proof common as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & zpres).
    assert (input:bytes_at psegsAUS mx (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.address source) (to_bytes bs)).
    { eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferSourceAU.retained G R s m LA LBL source (sp + -48) mx);[exact site|exact heap0|exact owned|exact zpres|unfold to_bytes;rewrite length_map;exact (proj2 bound)|exact data]. }
    replace (Z.to_nat n) with (length bs) in fresh by (unfold zlength;lia).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepGrantedAU.run old_stream source resv F FB Rx sx d m0 mx cg kind bs o p A LA LBL er tab lo mid sv ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc native);
        first [exact selected|exact ctx|exact top|exact fake|exact len|exact rnext|exact opened|exact old|exact okay|exact prog|exact save'|exact df'|exact kept'|exact bound|exact owned|exact input|exact fresh|exact kinds|exact values|exact kit'|exact reserved|exact ticks|exact even|exact f0].
    + intros r sy Ry ms' (g & post). split;[eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_le_l;[exact grow|exact g]|exact post].
  - destruct step as (-> & -> & vat & chain & scratch & heap & old).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrNewStreamStateAU.refused G d s sx R Rx m mx c LA LBL er (sp + -48) site inv grow hull common vat chain scratch heap old) as again.
    pose proof common as (mi & stack & _). pose proof ctx as (_ & low & depth & high & ceiling & _ & _ & limit & _). pose proof (@ATOP_lo rc).
    unfold SAU_DS_FRAME in top. unfold ARM_STACK_A in depth. pose proof rnext as (rstack & _).
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferKeepAfterAU.refused with (lo:=ac_lo F);
      first [exact save'|exact mi|lia|solve [eapply ExecF.rng_sub';[exact rstack|lia]]|idtac].
    + apply (proj1 (stk_split psegsAUS mx (ac_lo F) (sp + -48) (ac_sp F) stack ltac:(lia))).
    + intros _. split;[exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le (ac_L F) R Rx grow)|].
      assert (tracked:MemInvAc (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepSupportAU.filed old_stream) hp AI G Rx d sx mx c).
      { apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrInflatePushKeepOutcomeAU.lift;[exact selected|apply MemInvAc_iff;now exists LA,LBL,er]. }
      split;[|now exists c].
      exists ra,y5,y6,y7,(wz 0),b1,b2,b3,b4,b5,b6,b7,y28,y29,y30,y31,FR,fc,mx,c.
      split;[reflexivity|];split;[exact f0|];split;[apply MemInvAc_iff;now exists LA,LBL,er|].
      split;[exact df'|];split;[exact kept'|];split;[apply mf_reflA;[unfold GzCloseM.GZCLOSE_TICKS_S;lia|exact (proj1 (proj2 (vw_cur _ (di_wf _ di))))]|exact di].
 Qed.
End Allocate.
