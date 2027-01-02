(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrFdHandleAU DriverAstrFdInsertAU DriverAstrFdSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrRuntimeHandleAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame RTlsA LayoutA ShadowA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA kill_stmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A_hsiteS RuntimeInsertionA DriverRuntimeKitA DriverCloseSiteA
 DriverCloseDepthA SpillFrameAU AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RuntimeHandleA FdHandleAU FdSlotAU FdInsertAU BufferContractAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AInstanceFSAU.AI_SA.
Section File.
 Context {rc:runConstT}.
 Variable resv:list (Z*Z).
 Local Notation kill := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr (ZArmsModelSA.ZKDA resv) (ZArmsModelSA.ZKIA resv) (ZArmsModelSA.ZKGA resv)).
 Lemma call (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv) F FB R d s m c sv fd ret
   (rcw t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) FR fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAc lr hp AI (arm_ctxA F FB) R d s m c -> (exists l md,dframeA F FB l md sv m) -> dfkA FB m ->
  dinv d -> 0<zlength (d_prog d) -> FD_BASE<=fd<FD_BASE+NFD -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv ->
  d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> 0<=ret<2^64 -> ret mod 2=0 -> ret_pc (wz ret)=wz ret -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (dsl_hput DslZlib.Lz kill K_FD (Some (ZO_fd fd)) fd d) s
    (fun r s' R' ms' => OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\
       exists a0 fc' m' c', OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.ret37 F FB rcw ret a0 s6 s7 s8 s9 s10 s11 fc' m' ms' /\ frm0 fc' /\
        MemInvAc lr hp AI (arm_ctxA F FB) R' (snd r) s' m' c' /\ (exists l md,dframeA F FB l md sv m') /\ dfkA FB m' /\
        presFA AI (arm_ctxA F FB) (winArmSAU F FB) m m' /\ mfSA 15 d (snd r) /\ dinv (snd r))
    (MS (arm_regsSAU F FB rcw (wz ret) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz K_FD) (wz (fd+1)) (wz fd) a4 a5 a6 a7
      s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS)).
 Proof.
  intros OK EQ BK LEN FP MC (lo & mid & DF) DK DI PL FRANGE RT RSV AT RET EVT RPC FC.
  pose proof (DriverAstrFdSlotAU.at_site AI fd _ _ _ _ _ _ FRANGE DI MC) as P.
  destruct (proj1 (MemInvAc_iff _ _ _ _ _ _ _ _ _) P) as (la & lb & er & entry).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ RT) as [[_ [_ locale]] _].
  pose proof (proj1 (arm_site_ofSA F FB OK BK)) as site. pose proof OK as (ALIGN & _).
  set (frame:=CB 96 lo::C8(wz FB)::CB 16 mid::map C8 sv).
  assert (size:ac_s1 F+Z.of_nat (cells_size frame)=ac_sp F).
  { change (ac_s1 F+Z.of_nat (120+cells_size (map C8 sv))=ac_sp F). rewrite Nat2Z.inj_add,SA_A28_proof.cells_size_map_C8_28A,LEN. unfold SAU_DS_FRAME in EQ;lia. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  { unfold arm_regsSAU. eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.DriverAstrRuntimeHandleAU.insert_handle resv OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth (DriverAstrFdHandleAU.pending fd) (arm_ctxA F FB) R d s m c la lb er K_FD (ZO_fd fd) (fd+1) fd (ac_s1 F) frame);
     first [exact (DriverAstrFdInsertAU.placement resv native fd FRANGE)|exact site|exact FP|exact entry|exact DI|exact PL|exact DF|exact size|exact locale|exact RT|exact RSV|exact AT|exact FC|reflexivity|idtac].
   - change (ac_s1 F<=ac_sp F-32). unfold SAU_DS_FRAME in EQ;lia.
   - unfold SAU_DS_FRAME in EQ. Z.div_mod_to_equations;lia.
   - change (ac_sp F-131072+49152+64<=ac_s1 F). unfold SAU_DS_FRAME in EQ;lia.
   - discriminate.
   - unfold FD_BASE,NFD in FRANGE;lia.
   - intros bytes [E|E];discriminate.
   - rewrite unsigned_lit by exact RET. exact EVT. }
  intros [slot after] s' R' ms' (grown & ra & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr & fc' & m' & dk & c' &
    -> & f0 & closed & cells & pres & chosen & killed & dk_ok & filed & di & writable & small & target).
  cbn [snd]. split;[exact grown|]. exists b0,fc',m',c'. split.
  { unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf.BufferContractAU.ret37. exists ra,u0,u1,u2,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr. rewrite RPC. reflexivity. }
  split;[exact f0|]. split;[exact closed|]. split;[exists lo,mid;exact cells|]. split.
  - eapply (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.SpillFrameAU.dfkA_presSA AI F FB);[eapply (proj2 (arm_fb_apartSA _ _ _ F FB R d s m c la lb er OK entry))| |exact DK|exact pres].
    exact (proj1 (proj2 (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ BK))).
  - split;[eapply presFA_weakenSA;[|exact pres];intros a H;right;exact H|].
    split;[|exact di]. rewrite filed. apply FilingModel.filed;[pose proof (vw_cur _ (di_wf _ DI));lia|].
    replace (FilingModel.cursor d) with (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d))
      by (unfold FilingModel.cursor,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA;destruct (d_fe d<=?d_pc d);reflexivity).
    exact killed.
 Qed.
End File.
