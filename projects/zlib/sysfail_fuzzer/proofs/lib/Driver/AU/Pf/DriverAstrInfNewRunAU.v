(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfNewEntryAU DriverAstrInfNewFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrNewStreamStateAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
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

Section New.
Context {rc:runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:ExecF.footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (ra s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 :word) (FR:bvmap 5 word) (fc:bv 32) (hn:Z).
Variables (lo mid:list BvBase.byte) (sv:list word) (nw:word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation ret := (wz A_wantinfWA.A_WI_RET_NEW).
#[local] Abbreviation save m_ := (A_wantinfWA.wi_frameA ra s0 s1 s2 s3 s4 s5 sp m_ nw).
#[local] Abbreviation head p A LA := ((p,A,128)::LA).
#[local] Abbreviation dg p := (A_zsiteSAU.zgrantA d p 128).
#[local] Abbreviation cg A := (VmCells.set_arena c A (mv_live c+128)).
#[local] Abbreviation raw q m_ := (rw_cells psegsAUS m_ q A_i2wStmt.fresh_zstreamA).
Definition returned m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 :=
  MS (mkR ra (wz sp) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 s0 s1 (wz 0) y11 y12 y13 y14 y15 y16 y17
    s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) FR (ret_pc ra) fc None m' (seg_rom psegsAUS).
Definition granted m' q y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 :=
  MS (mkR ret (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) y5 y6 y7 (wz hn) s1 (wz q) y11 y12 y13 y14 y15 y16 y17
    (wz V) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 y28 y29 y30 y31) FR (ret_pc ret) fc None m' (seg_rom psegsAUS).
Definition saved R' m' := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ save m' /\
  dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m'.
Variables (make_stream : DS -> M PStateA (option ZArmsGen.infh * DS))
  (Q : option ZArmsGen.infh * DS -> PStateA -> ExecF.footprint -> machine_state -> Prop).
Definition model := bindD (dsl_zalloc (amallocD resv) DslZlib.Lz (Z.to_N 112))
  (fun ok => if negb ok then retD None else make_stream) d.
Theorem run t0 t1 t2 (y11:word) y12 y13 y14 y15 y16 y17 t3 t4 t5 t6 :
  actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat -> fpA F R ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AMalloc_iface.aresv_ok (ac_L F) resv -> MemInvAc LR HP AI G R d s m c -> dinv d ->
  save m -> dframeA F FB lo mid sv m -> dfkA FB m -> zu64 hn ->
  (forall s' R' m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
    saved R' m' -> MemInvAc LR HP AI G R' d s' m' c ->
    Q (None,d) s' R' (returned m' y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)) ->
  (forall s' R' m' p A LA LBL er HA y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31,
    saved R' m' -> dinv (dg p) -> raw (A+16) m' -> DriverAstrStreamLawsAU.fixed HA m' d (pws c) LA LBL ->
    MemInvAo (DriverAstrStreamLawsAU.fixed HA) HP AI G R' (dg p) s' m' (cg A) (head p A LA) LBL er ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R' (make_stream (dg p)) s' Q (granted m' (A+16) y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31)) ->
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplA.implMDA R model s Q
    (MS (mkR ret (wz (sp + -64)) (wz (ac_gp F)) (wz RATP_A) t0 t1 t2 (wz hn) s1 (wz V) y11 y12 y13 y14 y15 y16 y17
     (wz V) s3 s4 (wz SHB) s6 s7 s8 s9 s10 s11 t3 t4 t5 t6) FR (wz AddrAUS.f_new_stream) fc None m (seg_rom psegsAUS)).
Proof.
  intros ctx top fake len fp reserve closed di save0 frame fk hn_ok null make.
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof closed as (LA & LBL & er & inv).
  unfold model,bindD. eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_bind.
  - eapply (DriverAstrInfNewEntryAU.call resv F FB R d s m c LA LBL er);first [exact ctx|exact top|exact fake|exact fp|exact inv|exact reserve].
  - intros [ok next] s' R' ms' (le & y5 & y6 & y7 & a0 & a1 & a2 & a3 & a4 & a5 & a6 & a7 & y28 & y29 & y30 & y31 & m' & -> & common & hull & branch).
    pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk_of_le (ac_L F) _ _ le) as grown.
    assert (fp':fpA F R') by (change (fpA G R');eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact grown|exact fp]).
    destruct (DriverAstrInfNewFrameAU.keep F FB R d s s' m m' c LA LBL er ra s0 s1 s2 s3 s4 s5 nw lo mid sv ctx top fake len inv common save0 frame fk)
      as (save' & frame' & fk' & pres).
    assert (keep:saved R' m') by (unfold saved;repeat first [assumption|split;[assumption|]]).
    cbn [fst snd]. destruct ok.
    + destruct branch as (p & A & -> & -> & block & live & vat & rel & wf & chain & scratch & heap & lib & fresh & _).
      destruct (DriverAstrNewStreamStateAU.granted G d s s' R R' m m' c LA LBL er (sp + -64) site inv le hull common p A vat rel wf chain scratch heap lib) as (HA & origin & opened).
      apply (make s' R' m' p A LA LBL er HA);first [exact keep|exact fresh|exact origin|exact opened|apply A_sitesA.zgrantA_dinv;[exact di|lia|exact live]].
    + destruct branch as (-> & -> & vat & chain & scratch & heap & lib).
      pose proof (DriverAstrNewStreamStateAU.refused G d s s' R R' m m' c LA LBL er (sp + -64) site inv le hull common vat chain scratch heap lib) as reopened.
      assert (again:MemInvAc LR HP AI G R' d s' m' c) by (apply MemInvAc_iff;now exists LA,LBL,er).
      pose proof common as (mi & stack & _). pose proof ctx as (_ & floor & depth & height & ceil & _ & _ & limit & _ & _ & _ & _ & _ & _ & vmem & vimg & _). pose proof fp' as (stk_range & _).
      pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
      apply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.ImplAKit.implMDA_ret.
      replace (ret_pc ret) with ret by (apply bv_eq;vm_compute;reflexivity).
      eapply (A_wantinfWA.wi_nullA R' ra (wz (ac_gp F)) (wz RATP_A) s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 FR fc sp V hn (ac_lo F));first [exact save'|exact mi|solve [lia]|exact hn_ok|solve [unfold zu64;lia]|solve [eapply ExecF.rng_sub';[exact stk_range|lia]]|idtac].
      * apply (proj1 (stk_split psegsAUS m' (ac_lo F) (sp + -64) (ac_sp F) stack ltac:(lia))).
      * intros _. apply null;assumption.
Qed.
End New.
