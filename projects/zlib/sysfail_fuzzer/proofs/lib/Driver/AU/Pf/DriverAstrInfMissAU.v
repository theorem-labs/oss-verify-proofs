(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfGrantAU DriverAstrInfNewRunAU DriverAstrInfResultAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU DriverAstrWantSlotAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require WantSlotA.
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk Arr Frame RunConst Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState VmRepA VmCells DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState DslBytes.
Import -(notations) DslState DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA SAUSpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplA ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_sitesA A_zallocA ShadowKitA A_wantinfWA AFpZoneSAU A_zsiteSAU
  InfNewFrameA NewStreamStateA InfNewEntryA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DslMonad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sites Require hgetN_siteSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation LR := DriverAstrRepAU.rep.
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
#[local] Abbreviation wz z := (Z_to_bv 64 z).

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfModelA InfNewRunA InfResultA InfGrantA DriverCloseSiteA DriverRuntimeKitA DriverDispatchA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Streams Require FilingModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Section New.
Context {rc:runConstT}.
Variable out:bool.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :word) (FR:bvmap 5 word) (fc:bv 32) (hn:Z).
Variables (lo mid:list BvBase.byte) (sv:list word) (nw:word).
#[local] Abbreviation arg := (DriverAstrWantSlotAU.address F out).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation ret := (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.A_WI_RET_NEW).
#[local] Abbreviation save m_ := (A_wantinfWA.wi_frameA ra s0 s1 s2 s3 s4 s5 sp m_ nw).
#[local] Abbreviation head p A LA := ((p,A,128)::LA).
#[local] Abbreviation dg p := (A_zsiteSAU.zgrantA d p 128).
#[local] Abbreviation cg A := (VmCells.set_arena c A (mv_live c+128)).
#[local] Abbreviation raw q m_ := (rw_cells psegsAUS m_ q [CB 112 (repeat (Z_to_bv 8 0) 112)]).
Local Opaque bindD retD DslPrimD.dsl_zalloc InfModelA.choices.
#[local] Abbreviation finished := (DriverAstrInfResultAU.post_at F FB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid sv out 21 R d m).
Theorem run (native:DriverCloseSiteA.close_spec resv) t0 t1 t2 (y11:word) y12 y13 y14 y15 y16 y17 t3 t4 t5 t6 :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  save m -> dframeA F FB lo mid sv m -> dfkA FB m -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m -> frm0 fc ->
  0<zlength (d_prog d) -> d_alloc_n d+20<2^31 -> d_out_bytes d+239*6<2^63 ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R (InfModelA.miss resv d) s finished
    (MS (mkR ret (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz arg) s1 (wz V) y11 y12 y13 y14 y15 y16 y17
     (wz V) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_new_stream) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx top fake len fp reserve closed di saved frame fk kit f0 prog ticks space.
  pose proof (vw_cur _ (di_wf _ di)) as bounds.
  change (InfModelA.miss resv d) with (DriverAstrInfNewRunAU.model resv d (InfModelA.choices resv)).
  pose proof (DriverAstrInfNewRunAU.run resv F FB R d s m c ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc arg lo mid sv nw
    (InfModelA.choices resv) finished t0 t1 t2 y11 y12 y13 y14 y15 y16 y17 t3 t4 t5 t6 ctx top fake len fp reserve closed di saved frame fk (DriverAstrWantSlotAU.range F out ctx top)) as allocate.
  apply allocate.
  - intros s' R' m' y5 y6 y7 b1 b2 b3 b4 b5 b6 b7 y28 y29 y30 y31 (grown & fp' & save' & frame' & fk' & pres) after.
    unfold DriverAstrInfResultAU.post_at;split;[exact grown|]. exists 0,c,m',fc. split;[do 15 eexists;reflexivity|].
    cbn [fst snd DriverAstrInfResultAU.handle DriverAstrInfResultAU.number]. assert (df:DriverAstrWantSlotAU.frame F FB lo mid sv out None m') by (destruct out;exact frame'). repeat first [assumption|reflexivity|split;[assumption|]|split;[apply mf_reflA;lia|]].
  - intros s' R' m' p A LA LBL er HA y5 y6 y7 b1 b2 b3 b4 b5 b6 b7 y28 y29 y30 y31
     (grown & fp' & save' & frame' & fk' & pres) good raw' origin inv.
    assert (kit':OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverRuntimeKitA.kit m').
    { eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.DriverDispatchA.exit_kit_keep;[exact kit|exact pres|]. clear - inv.
      destruct inv as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & global & _);exact global. }
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_mono.
    + eapply (DriverAstrInfGrantAU.run out resv F FB R' (dg p) s' m' (cg A) p A LA LBL er HA);
        first [exact native|exact ctx|exact top|exact fake|exact len|exact fp'|exact reserve|exact inv|exact origin|exact kit'|exact save'|exact frame'|exact fk'|
               exact good|exact prog|exact ticks|exact space|exact f0|exact raw'|reflexivity].
    + intros r state2 R2 ms2 final. eapply (DriverAstrInfResultAU.extend_at F FB ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 lo mid sv out 0 21 21);
        first [exact grown|exact pres|exact final|solve [apply FilingModel.granted;lia]|lia].
Qed.
End New.
