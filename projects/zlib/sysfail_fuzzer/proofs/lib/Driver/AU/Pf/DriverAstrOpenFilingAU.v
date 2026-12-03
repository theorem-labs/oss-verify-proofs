(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCloseSiteAU DriverAstrKillAU DriverAstrOpenEvictAU DriverAstrOpenFrameAU DriverAstrRepAU DriverAstrRuntimeHandleAU GzipOpenFilingAU.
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
 DriverCloseDepthA DriverKillA ArmLocalKitSA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require RuntimeHandleA GzipOpenInsertAU GzipOpenEvictAU GzipOpenScopeAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A28_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sites Require gzopen_siteOSU_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Local Notation lr := DriverAstrRepAU.rep.
Local Notation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
Local Notation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation zeroes := [Z_to_bv 8 0;Z_to_bv 8 0].
Section Filing.
Context {rc:runConstT} (resv:list (Z*Z)) (native:OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseSiteA.close_spec resv).
#[local] Abbreviation D := (ZArmsModelSA.ZKDA resv).
#[local] Abbreviation InF := (ZArmsModelSA.ZKIA resv).
#[local] Abbreviation G := (ZArmsModelSA.ZKGA resv).
#[local] Abbreviation kill := (@DslZlibDS.z_killS PStateA AsanCtrl.aptr D InF G).
#[local] Abbreviation depth := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverCloseDepthA.depth.
Lemma laws g n p nb : 0<p<2^64 ->
  RuntimeInsertionA.pend_lawsA OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit D InF G lr hp AI depth resv (DriverAstrOpenFrameAU.pending g n p nb) K_GZ (ZO_gz g) p n.
Proof.
  intros positive. apply DriverAstrOpenFrameAU.laws; [exact (GzipOpenFilingAU.laws resv native g n p nb positive)|].
  apply (DriverAstrOpenEvictAU.kill AI OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit depth resv).
  intros HA F d i victim. unfold RuntimeInsertionA.kill_at.
  destruct (h_p (nthN i (d_h d) h_empty)) as [[b|b|z ds|z iz|gz|f]|] eqn:slot;try exact I.
  - exact (DriverAstrKillAU.deflate_fixed resv HA F d i z ds victim slot).
  - exact (DriverAstrKillAU.inflate_fixed resv HA F d i z iz victim slot).
  - now apply (DriverAstrCloseSiteAU.fixed resv native HA F d i gz victim).
Qed.
Lemma call F fb R d s m c sv j cl g n p nb ret (rcw t0 t1 t2 a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6:word) fr fc :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk fb (fb+1024) -> length sv=13%nat -> (j=96 \/ j=100) -> cells_size cl=16%nat ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA (DriverAstrOpenFrameAU.pending g n p nb) hp AI F fb R d s m c sv (8*j) j cl zeroes ->
  dinv d -> 0<zlength (d_prog d) -> 0<p<2^64 -> 0<=n<2^64 -> gzopen_siteOSU_proof.opened_shapeG g ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> d_alloc_n d+GzCloseM.GZCLOSE_TICKS_S<2^31 -> bv_unsigned ret mod 2=0 -> frm0 fc ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (dsl_hput DslZlib.Lz kill K_GZ (Some (ZO_gz g)) n d) s
    (fun r sx Rx ms=>exists mx cx ra u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 u3 u4 u5 u6 fr' fc',
      ms=MS (arm_regsSAU F fb rcw ra (wz (ac_gp F)) (wz RATP_A) u0 u1 u2 b0 b1 b2 b3 b4 b5 b6 b7 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6)
         fr' (ret_pc ret) fc' None mx (seg_rom psegsAUS) /\ frm0 fc' /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R Rx /\
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.ArmLocalKitSA.arm_slotA lr hp AI F fb Rx (snd r) sx mx cx sv (8*j) j cl zeroes /\ presFA AI (arm_ctxA F fb) (winVA (arm_ctxA F fb)) m mx /\
      mfSA 15 d (snd r) /\ dinv (snd r))
    (MS (arm_regsSAU F fb rcw ret (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz (V_A F)) (wz K_GZ) (wz p) (wz n)
      a4 a5 a6 a7 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) fr (wz AddrAUS.f_dsl_hput) fc None m (seg_rom psegsAUS)).
Proof.
  intros ok stack fake saves index size slot di prog pointer count shape runtime reserved cap even frm.
  pose proof slot as (fp & mc & (lo & mid & df) & _). pose proof mc as (la & lbl & err & inv).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.original _ runtime) as [[_ [_ locale]] _]. pose proof (proj1 (arm_site_ofSA F fb ok fake)) as site.
  pose proof ok as (align & _).
  set (frame:=CB 96 lo :: C8 (wz fb) :: CB 16 mid :: map C8 sv).
  assert (sz:ac_s1 F+Z.of_nat (cells_size frame)=ac_sp F).
  { change (ac_s1 F+Z.of_nat (120+cells_size (map C8 sv))=ac_sp F). rewrite Nat2Z.inj_add,SA_A28_proof.cells_size_map_C8_28A,saves. unfold SAU_DS_FRAME in stack;lia. }
  eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
  - unfold arm_regsSAU. eapply (DriverAstrRuntimeHandleAU.insert_handle resv depth (DriverAstrOpenFrameAU.pending g n p nb) (arm_ctxA F fb) R d s m c la lbl err K_GZ (ZO_gz g) p n (ac_s1 F) frame).
    all: first [exact (laws g n p nb pointer)|exact site|exact fp|exact inv|exact di|exact prog|exact df|exact sz|exact count|
      exact locale|exact runtime|exact reserved|exact cap|exact even|exact frm|reflexivity|idtac].
    + change (ac_s1 F<=ac_sp F-32);unfold SAU_DS_FRAME in stack;lia.
    + unfold SAU_DS_FRAME in stack;Z.div_mod_to_equations;lia.
    + change (ac_sp F-131072+49152+64<=ac_s1 F);unfold SAU_DS_FRAME in stack;lia.
    + intros g' eq;injection eq as <-. destruct (gzopen_siteOSU_proof.opened_freshG g shape) as (low & sum & _).
      unfold GzBoundS.gz_runU;split;[exact low|]. rewrite sum. pose proof (vw_steps _ (di_wf _ di)). unfold GzBoundS.GZ_STEP;lia.
    + intros bs [e|e];discriminate.
  - intros [which dx] sx Rx ms (grow & ra & u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & fr' & fc' &
      mx & dk & cx & -> & f0 & invx & cells & pres & chosen & killed & di_k & filed & di_x & _).
    pose proof (AFpZoneSAU.fpA_fpk_minvc AI (DriverAstrOpenFrameAU.pending g n p nb) hp (arm_ctxA F fb) R Rx R d s m c site mc grow fp) as fp'.
    assert (dfx:exists lo' mid',dframeA F fb lo' mid' sv mx) by (exists lo,mid;exact cells).
    pose proof (GzipOpenScopeAU.keep_frame (DriverAstrOpenFrameAU.pending g n p nb) lr F fb R Rx d dx s sx m mx c cx sv j cl ok stack fake saves index size slot fp' invx pres dfx) as slotx.
    exists mx,cx,ra,u0,u1,u2,b0,b1,b2,b3,b4,b5,b6,b7,u3,u4,u5,u6,fr',fc'. cbn [snd].
    split;[reflexivity|]. split;[exact f0|]. split;[exact grow|]. split;[exact slotx|]. split;[exact pres|]. split;[|exact di_x].
    rewrite filed. apply FilingModel.filed;[pose proof (vw_cur _ (di_wf _ di));lia|].
    replace (FilingModel.cursor d) with (snd (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA d))
      by (unfold FilingModel.cursor,OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_hsiteS.u8DA;destruct (d_fe d<=?d_pc d);reflexivity).
    exact killed.
Qed.
End Filing.
