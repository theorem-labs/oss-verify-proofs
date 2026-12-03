(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrInfChoiceStateAU DriverAstrInfInitOutcomeAU DriverAstrInfNoteAU DriverAstrInfReadRunAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamChoiceStateAU DriverAstrStreamOriginAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfLeafA StreamChoiceStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState.
Import -(notations) DslBytes DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface InflateState Inflate.
Import -(notations) ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS.
Import -(notations) DslZlibS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr RunConst Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ITreeAU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AMalloc_iface AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import StackA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import RTlsA. From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require Import ImplA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import VmRepA ZHooksD ArmSpecA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmSpecSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require LibRepFullA SAUSpFrame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_d2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require ProgramInputA InfChoiceStateA InfInitRunA A_wantinfWA A_sitesA A_zallocA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require ImplAKit.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import SAUSpFrame ArmStmtSAU.
Import ListNotations.
Open Scope Z_scope.

Local Notation aptrA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification.AsanCtrl.aptr.
#[local] Abbreviation DS := (dstate aptrA DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation ablock := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablock.
#[local] Abbreviation alayout := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.alayout.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
Local Notation wz z := (Z_to_bv 64 z).

#[local] Abbreviation AI := AInstanceFSAU.AI_SA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require InfReadRunA InfNoteA InfInitOutcomeA PendingStreamA
  InfCallerFramesA ASpPresSAU StreamOriginA AFpZoneSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import ArmKitPA.
Section Read.
Context {rc : runConstT}.
Variables (resv:list (Z*Z)) (F:actxA) (FB:Z) (R:footprint) (d:DS) (s:PStateA) (m:mem) (c:vmc).
Variables (p:aptrA) (A:Z) (LA LBL:list ablk3) (er:word) (HA:Z->option Z).
Variables (ra t0 t1 t2 s1 s3 s4 s6 s7 s8 s9 s10 s11 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (FR:bvmap 5 word) (fc:bv 32) (hn:Z).
Variables (lo mid:list BvBase.byte) (sv:list word).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation q := (A+16).
#[local] Abbreviation V := (V_A F).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation fixed := (DriverAstrStreamLawsAU.fixed HA).
#[local] Abbreviation hp := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation data := (to_bytes (d_prog d)).
#[local] Abbreviation wb := (A_wantinfWA.wiA_wb c data).
#[local] Abbreviation c5 := (A_wantinfWA.wiA_v2 c).
#[local] Abbreviation d5 := (sd_pc d (mv_pc c5)).
Variables (before:DS) (x1 x8 x9 x18 x19 x20 x21 nw:word).
#[local] Abbreviation save m_ := (A_wantinfWA.wi_frameA x1 x8 x9 x18 x19 x20 x21 sp m_ nw).
Definition state os zr d' s' R' (m':mem) :=
  OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.AFpZone.fpk (ac_L F) R R' /\ fpA F R' /\ ArmSpecSA.dinv d' /\ mfSA 1 d d' /\
  save m' /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m' /\
  -2^31<=zr_rc zr<2^31 /\ (match os with
  | None => zr_rc zr<>Z_OK /\ MemInvAo fixed hp AI G R' d' s' m' c5 head LBL er
  | Some ds => zr_rc zr=Z_OK /\ exists nb NL, MemInvAo (DriverAstrStreamLawsAU.pending (ZO_inf (zr_strm zr) ds) q (wb+64) nb)
                                        hp AI G R' d' s' m' c5 head (NL++LBL) er
  end).
Definition returned r s' R' ms' := let '((os,zr),d') := r in
  exists (y5 y6 y7 a1 a2 a3 a4 a5 a6 a7 y28 y29 y30 y31:word) fr fc' m',
  ms' = DriverAstrInfNoteAU.entry F m' hn q wb (zr_rc zr)
             (wz OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_wantinfWA.A_WI_RET_I2) y5 y6 y7 a1 a2 a3 a4 a5 a6 a7 s4 s6 s7 s8 s9 s10 s11 y28 y29 y30 y31 fr fc' /\
  frm0 fc' /\ state os zr d' s' R' m'.
Theorem collect m5 r s' R' ms' : actx_okA F -> ac_sp F=sp+SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv=13%nat ->
  fpA F R -> MemInvAo fixed hp AI G R d s m c head LBL er -> fixed m before (pws c) LA LBL ->
  d_arena d=(p,128)::d_arena before -> d_h d=d_h before -> d_t d=d_t before -> d_blocks d=d_blocks before ->
  save m -> d_alloc_n d+1<2^31 ->
  DriverAstrInfReadRunAU.ready F FB R d s m c p A LA LBL er HA lo mid sv m5 ->
  DriverAstrInfReadRunAU.native_post F FB R d s c p A LA LBL HA s4 s6 s7 s8 s9 s10 s11 hn m5 r s' R' ms' ->
  (forall st zr d', r=((Some st,zr),d') -> InflateCarReq.CARq st /\ InflateCarReq.CARw st) -> returned r s' R' ms'.
Proof.
  intros ctx top fake len fp inv origin grow dh dt db saved ticks
      (inv5 & frame5 & fk5 & pres5 & di5 & mu & mono) native props.
  destruct r as [[os zr] d']. pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof inv as (_ & rel & wf & chain & _ & heap & _).
  pose proof ctx as (_ & floor & depth & limit & ceiling & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  pose proof (@ATOP_lo rc). pose proof (@ATOP_hi rc).
  assert (vt:V+SAU_V_SIZE<=ATOP) by (change (V_A G+SAU_V_SIZE<=ATOP);eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.A_sitesA.zV_top;[exact site|exact heap]).
  assert (save5:save m5).
  { eapply rw_cells_transport;[exact saved|exact mu|exact mono|].
    cbn [DriverAstrInfChoiceStateAU.writes disjoint_from]. unfold SAU_V_SIZE in vt;repeat split;lia. }
  pose proof (arena_chain_blocks_ofA m _ _ _ chain) as map0.
  unfold arena_blocks_ofA in map0. rewrite grow in map0. cbn [map fst] in map0. injection map0 as amap.
  assert (origin5:fixed m5 before (pws c5) LA LBL).
  { change (fixed m5 before (pws c) LA LBL).
    eapply (DriverAstrStreamOriginAU.keep G R s m m5 p A LA LBL HA before (pws c) site heap amap origin);[|exact mono].
    intros x out. apply mu. cbn [DriverAstrStreamOriginAU.writes DriverAstrInfChoiceStateAU.writes outside] in *.
    change (ac_lo G) with (ac_lo F) in out. change (ac_sp G) with (ac_sp F) in out. intuition lia. }
  assert (end_state:DriverAstrInfInitOutcomeAU.result G p A HA R m5 d5 c5 LA LBL er (sp + -64) wb os zr d' s' R' ms').
  { eapply (DriverAstrInfInitOutcomeAU.close G p A HA R s m5 before d5 c5 LA LBL er (sp + -64) wb);first [solve [intros ist E;subst os;eapply props;reflexivity]|exact site|exact inv5|exact origin5|exact grow|exact dh|exact dt|exact db|exact di5|exact ticks|exact native|solve [change (ac_lo F<=sp + -64<=ac_sp F);lia]]. }
  destruct native as (_ & y5 & y6 & y7 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & y28 & y29 & y30 & y31 & fr & fc' & m' & nb & nl & -> & f0 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & rc_range & _).
  destruct end_state as (g & valid & mf & above & empty_pres & ends). cbn [ms_mem MS] in *.
  pose proof (InfCallerFramesA.keep F FB R d5 s m5 m' c5 head LBL er x1 x8 x9 x18 x19 x20 x21 nw lo mid sv fixed ctx top fake len inv5 above
    (ASpPresSAU.presFA_weaken AI G _ _ m5 m' empty_pres ltac:(tauto)) save5 frame5 fk5) as (save' & frame' & fk' & keep5).
  assert (closed:MemInvAc fixed hp AI G R d s m c) by (apply MemInvAc_iff;now exists head,LBL,er).
  assert (fp':fpA F R').
  { change (fpA G R'). eapply AFpZoneSAU.fpA_fpk_minvc;[exact site|exact closed|exact g|exact fp]. }
  assert (progress:mfSA 0 d d5).
  { pose proof rel as (_ & _ & pc & _ & fe & _). pose proof (vw_cur _ wf) as bounds.
    pose proof (DriverAstrStreamChoiceStateAU.pc_iter 2 c ltac:(lia)) as (cursor & _). change (mv_pc c<=mv_pc c5<=mv_frame_end c) in cursor.
    pose proof (mf_reflA 0 d ltac:(lia) ltac:(lia)) as equal. destruct equal;constructor;first [assumption|change (d_pc d<=mv_pc c5<=d_fe d);lia]. }
  do 17 eexists. split;[reflexivity|]. split;[exact f0|]. unfold state.
  repeat first [assumption|split;[assumption|]|split;[exact (mf_transA 0 1 _ _ _ progress mf ltac:(lia) ltac:(lia))|]
               |split;[eapply ASpPresSAU.presFA_trans;[exact pres5|exact keep5]|]].
Qed.
End Read.
