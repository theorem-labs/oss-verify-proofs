(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrOpenFilingAU DriverAstrOpenFrameAU DriverAstrOpenReleaseAU DriverAstrRepAU.
 
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval Arr Cells Mem Walk FP RunConst Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslMonad DslPrimD VmCells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibDS GzStateS GzCloseM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsModelSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require DriverRuntimeKitA DriverCloseSiteA LibRepA ArmLocalKitSA ArmFrameKitSA ASpPresSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzipInitHeadAU GzipOpenFilingAU GzipOpenInsertAU GzipOpenReportWalkAU GzipOpenReleaseAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation DS := (DState.dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation wz := (Z_to_bv 64).
Definition note_ret (fd:bool) := AddrAUS.f_dsl_step+(if fd then 0x31d4 else 0x0798).
Definition hput_ret (fd:bool) := AddrAUS.f_dsl_step+(if fd then 0x31f4 else 0x07bc).
Definition rw_off (fd:bool) : Z := if fd then 112 else 112.
Section Tail.
Context {rc:runConstT} (resv:list (Z*Z)).
#[local] Abbreviation AI := (@AInstanceFSAU.AI_SA rc).
#[local] Abbreviation kill := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
Definition action (r:option GzStateS.gzst) (rw:Z) (d:DS) := match r with
 | None => @retD _ _ _ _ _ DslState.DSL_LIBERR d
 | Some g=>bindD (dsl_hput DslZlib.Lz kill K_GZ (Some (ZO_gz g)) (if rw=?0 then GZ_R else rw)) (fun _=>retD DslState.DSL_OK) d end.
Context (fd:bool) (F:actxA) (fb:Z) (R0 R:footprint) (d0 d:DS) (m0 m:mem) (s:PStateA) (c:vmc) (sv:list word) (cl:list cell) (ticks:Z).
#[local] Abbreviation op := (if fd then 36%N else 35%N).
#[local] Abbreviation j := (GzipOpenReleaseAU.index fd).
#[local] Abbreviation final := (fun r sx Rx ms=>OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 Rx /\ arm_postSAU DriverAstrRepAU.rep HP AI F fb op d0 m0 sv (wz (ac_gp F)) (wz RATP_A) r sx Rx ms).
Context (ok:actx_okA F) (stack:ac_sp F=ac_s1 F+SAU_DS_FRAME) (fake:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024)) (align:fb mod 64=0)
  (saves:length sv=13%nat) (size:cells_size cl=16%nat) (grown:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R0 R)
  (before:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 m) (model:mfSA ticks d0 d).
Context (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 src s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) (fr:bvmap 5 word) (fc:bv 32).
Definition at_note p := MS (arm_regsSAU F fb (if fd then src else wz p) ra (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7
  s6 (if fd then wz p else s7) s8 s9 s10 s11 t3 t4 t5 t6) fr (wz (note_ret fd)) fc None m (seg_rom psegsAUS).
Lemma null rw : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA DriverAstrRepAU.rep HP AI F fb R d s m c sv (8*j) j cl (GzipOpenReleaseAU.pair 0) -> 0<=ticks<=64 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (action None rw d) s final (at_note 0).
Proof.
  intros slot bound frm. apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. unfold at_note,note_ret,arm_regsSAU.
  destruct fd;[eapply GzipOpenReportWalkAU.descriptor_null|eapply GzipOpenReportWalkAU.pathname_null].
  all: first [eapply (DriverAstrOpenReleaseAU.exit_arm true)|eapply (DriverAstrOpenReleaseAU.exit_arm false)];first [eassumption|reflexivity|unfold DslState.DSL_LIBERR;lia].
Qed.
Lemma grant (native:DriverCloseSiteA.close_spec resv) g rw n p nb :
  n=(if rw=?0 then GZ_R else rw) -> 0<=rw<=2 -> 0<p<2^64 -> gzopen_siteOSU_proof.opened_shapeG g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA (DriverAstrOpenFrameAU.pending g n p nb) HP AI F fb R d s m c sv (8*j) j cl (GzipOpenReleaseAU.pair 0) ->
  rw_cells psegsAUS m (ac_s1 F+rw_off fd) [C4 (wz rw)] -> rng R (ac_s1 F+rw_off fd) 4 ->
  dinv d -> 0<zlength (d_prog d) -> DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> 0<=ticks<=49 -> frm0 fc ->
  s11=wz (V_A F) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (action (Some g) rw d) s final (at_note p).
Proof.
  intros same rw_ok pos shape slot word range di prog kit reserved cap bound frm vm_reg.
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slot_cellsA (DriverAstrOpenFrameAU.pending g n p nb) HP AI _ _ _ _ _ _ _ _ _ _ _ _ slot) as (fp & _ & mi & _).
  pose proof fp as (_ & _ & image & _). pose proof ok as (al & floor & room & high & top & _). pose proof (@ATOP_lo rc).
  assert (ret:bv_unsigned (wz (hput_ret fd)) mod 2=0) by (destruct fd;vm_compute;reflexivity).
  assert (lands:ret_pc (wz (hput_ret fd))=wz (hput_ret fd)) by (destruct fd;apply bv_eq;vm_compute;reflexivity).
  assert (number:n=rw+Z.b2z (rw=?0)) by (rewrite same;unfold GZ_R;destruct (rw=?0) eqn:e;[apply Z.eqb_eq in e|];cbn;lia).
  assert (nr:0<=n<2^64) by (rewrite number;destruct (rw=?0);cbn;lia).
  assert (low:0<=ac_s1 F) by (unfold ARM_STACK_A,SAU_DS_FRAME,ATOP_MIN in *;lia).
  assert (upper:ac_s1 F+116<2^64) by (unfold SAU_DS_FRAME in stack;lia).
  apply GzipInitHeadAU.gziA_implMDA_prefix.
  assert (start:forall Q,evtF psegsAUS R Q (MS (arm_regsSAU F fb (if fd then src else wz p) (wz (hput_ret fd))
    (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz K_GZ) (wz p) (wz n) a4 a5 a6 a7
    s6 (if fd then wz p else s7) s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS)) ->
    evtF psegsAUS R Q (at_note p)).
  { intros Q next. unfold at_note,note_ret,arm_regsSAU. unfold hput_ret,arm_regsSAU in next. rewrite vm_reg in next |- *.
    destruct fd;[eapply GzipOpenReportWalkAU.descriptor_insert|eapply GzipOpenReportWalkAU.pathname_insert];
      first [exact image|exact pos|exact rw_ok|exact low|exact upper|exact mi|exact word|exact range|now rewrite <-number]. }
  apply start,evtF_done. unfold action,bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - rewrite <-same. eapply (DriverAstrOpenFilingAU.call resv native F fb R d s m c sv j cl g n p nb);first [eassumption|destruct fd;[now right|now left]].
  - intros [which dx] sx Rx ms (mx & cx & ra' & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 &
      fr' & fc' & -> & frm' & grow' & slotx & keep & frame & di').
    apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret. fold (hput_ret fd). rewrite lands. unfold hput_ret,arm_regsSAU.
    assert (full:presFA AI (arm_ctxA F fb) (winArmSAU F fb) m0 mx).
    { eapply ASpPresSAU.presFA_trans;[exact before|]. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmFrameKitSA.presFA_weakenSA;[|exact keep];intros x window;now right. }
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_trans _ _ _ _ grown grow') as ranges.
    pose proof (mf_transA ticks 15 d0 d dx model frame ltac:(lia) ltac:(lia)) as budget.
    destruct fd;[eapply GzipOpenReportWalkAU.descriptor_inserted|eapply GzipOpenReportWalkAU.pathname_inserted].
    all: first [eapply (DriverAstrOpenReleaseAU.exit_arm true F fb Rx R0 d0 m0 dx sx mx cx sv cl (ticks+15))|eapply (DriverAstrOpenReleaseAU.exit_arm false F fb Rx R0 d0 m0 dx sx mx cx sv cl (ticks+15))];first [eassumption|unfold DslState.DSL_OK;lia].
Qed.
End Tail.
