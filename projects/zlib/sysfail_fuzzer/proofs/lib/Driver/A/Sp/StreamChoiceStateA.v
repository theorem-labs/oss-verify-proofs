(* SPDX-License-Identifier: MIT *)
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
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import DASImg ShadowA SASpFrame StdioFilesA StackA RTlsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS LibRepFullA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase AInstanceFSA AFpZone.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require AcquireWalkA A_wdsegA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import A_minvA ArmFrameKitSA LocalCursorA ShzArithA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require A_dkitF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require VmU8S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require StreamAreaA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_i2wStmt.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Abbreviation DS := (dstate AsanCtrl.aptr zt zobj).
#[local] Abbreviation HP := LibRepA.hpA.
#[local] Abbreviation AI := AInstanceFSA.AI_SA.

#[local] Abbreviation step := AcquireWalkA.vnx.
#[local] Abbreviation final := AcquireWalkA.wdA_v5.
Lemma pc_iter (n:nat) (c:vmc) : mv_pc c<=mv_frame_end c ->
  mv_pc c<=mv_pc (Nat.iter n step c)<=mv_frame_end c /\ mv_frame_end (Nat.iter n step c)=mv_frame_end c.
Proof.
  intro bound. induction n as [|n [steps frame]];[split;[exact (conj (Z.le_refl _) bound)|reflexivity]|].
  pose proof (VmU8S.u8_pc_mono (Nat.iter n step c) ltac:(lia)) as one.
  change (mv_pc c<=VmU8S.u8_pc (Nat.iter n step c)<=mv_frame_end c /\ mv_frame_end (Nat.iter n step c)=mv_frame_end c);lia.
Qed.
Lemma iter_is_set n (c:vmc) : Nat.iter n step c = set_pc c (mv_pc (Nat.iter n step c)).
Proof.
  induction n as [|n ih];[destruct c;reflexivity|].
  change (set_pc (Nat.iter n step c) (VmU8S.u8_pc (Nat.iter n step c)) = set_pc c (VmU8S.u8_pc (Nat.iter n step c))).
  generalize (VmU8S.u8_pc (Nat.iter n step c));intro k. rewrite ih at 1. reflexivity.
Qed.
Lemma final_is_set (c:vmc) : final c = set_pc c (mv_pc (final c)).
Proof. exact (iter_is_set 5 c). Qed.
Lemma signed c p : let valid := fun z => -2^31 <= z < 2^31 in
  valid (AcquireWalkA.wdA_lv c p) /\ valid (AcquireWalkA.wdA_wb c p) /\ valid (AcquireWalkA.wdA_ml c p) /\ valid (AcquireWalkA.wdA_st c p).
Proof.
  cbv zeta. unfold AcquireWalkA.wdA_lv,AcquireWalkA.wdA_wb,AcquireWalkA.wdA_ml,AcquireWalkA.wdA_st,A_wdsegA.wbA.
  repeat match goal with |- context [if ?x then _ else _] => destruct x end;Z.div_mod_to_equations;repeat split;lia.
Qed.
Section Advance.
Context {rc : runConstT}.
Variables (F : actxA) (FB : Z) (R : ExecF.footprint) (s : PStateA) (d : DS) (m m' : mem) (c : vmc).
Variables (p : AsanCtrl.aptr) (A : Z) (LA LBL : list (AsanCtrl.aptr*Z*Z)) (er : word) (HA : Z->option Z).
#[local] Abbreviation G := (arm_ctxA F FB).
#[local] Abbreviation sp := (ac_s1 F).
#[local] Abbreviation head := ((p,A,128)::LA).
#[local] Abbreviation fixed := (LibRepFullA.librepFullAH HA).
#[local] Abbreviation c5 := (final c).
#[local] Abbreviation d5 := (sd_pc d (mv_pc c5)).
Definition writes := [(V_A F+16,V_A F+24);(sp-112,sp-96)].
Lemma move lo mid sv : actx_okA F -> ac_sp F = sp + SA_DS_FRAME -> ABase.ablk FB (FB+1024) -> length sv = 13%nat ->
  MemInvAo fixed HP AI G R d s m c head LBL er -> dframeA F FB lo mid sv m -> dfkA FB m ->
  dinv d -> d_pc d <= d_fe d -> VAT psegsAS m' (V_A F) c5 -> munch writes m m' -> wmono psegsAS m m' -> mem_inv psegsAS m' ->
  MemInvAo fixed HP AI G R d5 s m' c5 head LBL er /\ dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSA F FB) m m' /\ dinv d5.
Proof.
  intros ctx top fake len inv frame fk di pc vat mu mono mi.
  pose proof inv as (_ & rel & wf & _). pose proof rel as (_ & _ & cp & _ & fe & _).
  pose proof (pc_iter 5 c ltac:(lia)) as (steps & f5). change (mv_pc c <= mv_pc c5 <= mv_frame_end c) in steps.
  assert (bound : d_pc d<=mv_pc c5<=d_fe d) by lia.
  assert (larger : munch (LocalCursorA.writes F 112) m m').
  { intros a h. apply mu. cbn [writes LocalCursorA.writes outside] in *;intuition lia. }
  pose proof vat as vat5. rewrite final_is_set in vat5 at 1.
  assert (out : MemInvAo fixed HP AI G R d5 s m' (set_pc c (mv_pc c5)) head LBL er /\
    dframeA F FB lo mid sv m' /\ dfkA FB m' /\ presFA AI G (winArmSA F FB) m m').
  { unshelve eapply (LocalCursorA.advance_open fixed HP AI _ _ _ _ _ F FB R d s m m' c sv lo mid (mv_pc c5) 112 head LBL er); first [exact (LibRepA.ll_frameA _ _ (LibRepFullA.lib_lawsAH_full HA))
    |exact (LibRepA.ll_vmA _ _ (LibRepFullA.lib_lawsAH_full HA))|CoreCallsA.operation_frame|CoreCallsA.operation_cell|exact ctx|exact top|exact fake|exact len|exact inv
    |exact frame|exact fk|exact bound|exact vat5|exact larger|exact mono|exact mi|lia]. }
  destruct out as (inv5 & frame5 & fk5 & kept). rewrite <- (final_is_set c) in inv5. split;[exact inv5|]. split;[exact frame5|]. split;[exact fk5|]. split;[exact kept|].
  pose proof inv5 as (_ & _ & wf5 & _). destruct di;constructor;first [exact wf5|assumption].
Qed.
Lemma stream_word : actx_okA F -> ac_sp F = sp + SA_DS_FRAME -> ABase.ablk FB (FB+1024) ->
  MemInvAo fixed HP AI G R d s m c head LBL er -> rw_cells psegsAS m (A+16) A_i2wStmt.fresh_zstreamA ->
  munch writes m m' -> wmono psegsAS m m' -> rw_cells psegsAS m' (A+16) A_i2wStmt.fresh_zstreamA.
Proof.
  intros ctx top fake (_ & _ & _ & _ & _ & heap & _) cells mu mono.
  pose proof (proj1 (arm_site_ofSA F FB ctx fake)) as site.
  pose proof (V_apart_blk AI G 0 R s head LBL m heap site (p,A,128) ltac:(apply in_or_app;right;now left)) as apart.
  pose proof (StreamAreaA.geometry G R s m p A LA LBL heap) as (_ & _ & _ & _ & _ & below & _).
  pose proof ctx as (_ & lo & depth & _). unfold ARM_STACK_A in depth. unfold SA_DS_FRAME in top.
  eapply rw_cells_transport;[exact cells|exact mu|exact mono|]. change (disjoint_from writes (A+16) 112).
  change (A+128<=V_A F \/ V_A F+SA_V_SIZE<=A) in apart. cbn [writes disjoint_from]. unfold SA_V_SIZE in apart. repeat split;lia.
Qed.
End Advance.
