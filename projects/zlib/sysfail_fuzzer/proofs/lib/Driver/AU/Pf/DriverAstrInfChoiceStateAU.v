(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrStreamChoiceStateAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require DriverAstrCallsAU DriverAstrRepAU DriverAstrStreamLawsAU.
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase AInstanceFSAU AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wdwalkA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require CoreCallsAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require VmU8S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation HP := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp.LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSAU.AI_SA.

#[local] Abbreviation step := A_wdwalkA.vnx.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require StreamChoiceStateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_wantinfWA.
Section Advance.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (s : PStateA) (d : DS) (m m' : mem) (c : vmc).
Variables (p : AsanCtrl.aptr) (A : Z) (LA LBL : list (AsanCtrl.aptr*Z*Z)) (er : word) (HA : Z->option Z).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation fixed := (DriverAstrStreamLawsAU.fixed HA).
#[local] Abbreviation c5 := (A_wantinfWA.wiA_v2 c).
#[local] Abbreviation d5 := (sd_pc d (mv_pc c5)).
Definition writes := [(V_A F+16,V_A F+24);(sp-80,sp-64)].
Lemma move lo mid sv : actx_okA F -> ac_sp F = sp + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAo fixed HP AI G R d s m c head LBL er -> dframeA F FB lo mid sv m -> dfkA FB m ->
  dinv d -> d_pc d <= d_fe d -> VAT psegsAUS m' (V_A F) c5 -> munch writes m m' -> wmono psegsAUS m m' -> mem_inv psegsAUS m' ->
  MemInvAo fixed HP AI G R d5 s m' c5 head LBL er /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m' /\ dinv d5.
Proof.
  intros ctx top fake len inv frame fk di pc vat mu mono mi.
  pose proof inv as (_ & rel & wf & _). pose proof rel as (_ & _ & cp & _ & fe & _).
  pose proof (DriverAstrStreamChoiceStateAU.pc_iter 2 c ltac:(lia)) as (steps & f5). change (mv_pc c <= mv_pc c5 <= mv_frame_end c) in steps.
  assert (bound : d_pc d<=mv_pc c5<=d_fe d) by lia.
  assert (larger : munch (LocalCursorA.writes F 80) m m').
  { intros a h. apply mu. cbn [writes LocalCursorA.writes outside] in *;intuition lia. }
  pose proof vat as vat5. change (VAT psegsAUS m' (V_A F) (Nat.iter 2 step c)) in vat5. rewrite (DriverAstrStreamChoiceStateAU.iter_is_set 2 c) in vat5 at 1.
  assert (out : MemInvAo fixed HP AI G R d5 s m' (set_pc c (mv_pc c5)) head LBL er /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSAU F FB) m m').
  { unshelve eapply (LocalCursorA.advance_open fixed HP AI _ _ _ _ _ F FB R d s m m' c sv lo mid (mv_pc c5) 80 head LBL er); first [exact (DriverAstrStreamLawsAU.fixed_frame HA)
    |exact (DriverAstrStreamLawsAU.fixed_vm HA)|DriverAstrCallsAU.operation_frame|CoreCallsAU.operation_cell|exact ctx|exact top|exact fake|exact len|exact inv
    |exact frame|exact fk|exact bound|exact vat5|exact larger|exact mono|exact mi|lia]. }
  destruct out as (inv5 & frame5 & fk5 & kept). rewrite <- (DriverAstrStreamChoiceStateAU.iter_is_set 2 c) in inv5. split;[exact inv5|]. split;[exact frame5|]. split;[exact fk5|]. split;[exact kept|].
  pose proof inv5 as (_ & _ & wf5 & _). destruct di;constructor;first [exact wf5|assumption].
Qed.
Lemma stream_word : actx_okA F -> ac_sp F = sp + SAU_DS_FRAME -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk FB (FB+1024) ->
  MemInvAo fixed HP AI G R d s m c head LBL er -> rw_cells psegsAUS m (A+16) A_i2wStmt.fresh_zstreamA ->
  munch writes m m' -> wmono psegsAUS m m' -> rw_cells psegsAUS m' (A+16) A_i2wStmt.fresh_zstreamA.
Proof.
  intros ctx top fake (_ & _ & _ & _ & _ & heap & _) cells mu mono.
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof (V_apart_blk AI G 0 R s head LBL m heap site (p,A,128) ltac:(apply in_or_app;right;now left)) as apart.
  pose proof (StreamAreaA.geometry G R s m p A LA LBL heap) as (_ & _ & _ & _ & _ & below & _).
  pose proof ctx as (_ & lo & depth & _). unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  eapply rw_cells_transport;[exact cells|exact mu|exact mono|]. change (disjoint_from writes (A+16) 112).
  change (A+128<=V_A F \/ V_A F+SAU_V_SIZE<=A) in apart. cbn [writes disjoint_from]. unfold SAU_V_SIZE in apart. repeat split;lia.
Qed.
End Advance.
