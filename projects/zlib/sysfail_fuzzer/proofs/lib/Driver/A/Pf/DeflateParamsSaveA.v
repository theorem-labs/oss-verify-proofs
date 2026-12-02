(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsFrameA DeflateParamsScopeA
  DeflateParamsCellsA SA_A26_glue.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ArmLocalKitSA ArmFrameKitSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require FrameAlignment.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Import ListNotations. Local Open Scope Z_scope.
Module Slots := SA_A26_glue.
Module Scope := DeflateParamsScopeA.
Module Cells := DeflateParamsCellsA.
Module Frame := DeflateParamsFrameA.
Module Params := DeflateParamsBodyA.
Section Save.
Context {rc:runConstT}.
Lemma real_frame F FB m m' lo mid sv hw W (words:list word) :
  dframeA F FB lo mid sv m -> rw_cells psegsAS m (ac_s1 F+112) [C8 hw] -> length words=6%nat ->
  munch W m m' -> wmono psegsAS m m' ->
  disjoint_from W (ac_s1 F) 16 -> disjoint_from W (ac_s1 F+16) 24 -> disjoint_from W (ac_s1 F+88) (32+8*Z.of_nat (length sv)) ->
  disjoint_from W (ac_s1 F+112) 8 -> rw_cells psegsAS m' (ac_s1 F+40) (map C8 words) ->
  exists lo',dframeA F FB lo' mid sv m' /\ rw_cells psegsAS m' (ac_s1 F+112) [C8 hw].
Proof.
  intros df hn count mu mono low clear tail kept new.
  destruct (Slots.dframe_open26 F FB lo mid sv m df) as (s0 & nine & s88).
  set (first:=[Slots.spw26 lo 16;Slots.spw26 lo 24;Slots.spw26 lo 32]%nat).
  change (rw_cells psegsAS m (ac_s1 F+16) (map C8 first ++ map C8 [Slots.spw26 lo 40;Slots.spw26 lo 48;
          Slots.spw26 lo 56;Slots.spw26 lo 64;Slots.spw26 lo 72;Slots.spw26 lo 80]%nat)) in nine.
  apply ABytes.rw_cells_app in nine as [s16 _].
  assert (s16':rw_cells psegsAS m' (ac_s1 F+16) (map C8 (first++words))).
  { rewrite map_app. apply ABytes.rw_cells_app. split.
    - eapply rw_cells_transport;[exact s16|exact mu|exact mono|exact clear].
    - change (ac_s1 F+16+Z.of_nat(cells_size(map C8 first))) with (ac_s1 F+16+24).
      replace (ac_s1 F+16+24) with (ac_s1 F+40) by lia. exact new. }
  exists (firstn 16 lo ++ concat (map Mem.le8 (first++words))). split.
  - apply Slots.dframe_close26.
    + pose proof s0 as ((len & _) & _). exact (proj1 len).
    + rewrite length_app,count. reflexivity.
    + eapply rw_cells_transport;[exact s0|exact mu|exact mono|exact low].
    + exact s16'.
    + eapply rw_cells_transport;[exact s88|exact mu|exact mono|].
      assert (bytes:Z.of_nat (cells_size (map C8 sv))=8*Z.of_nat (length sv)).
      { clear. induction sv as [|w ws ih];[reflexivity|].
        change (Z.of_nat (8+cells_size (map C8 ws))=8*Z.of_nat (S (length ws))).
        rewrite Nat2Z.inj_add,Nat2Z.inj_succ,ih. lia. }
      change (disjoint_from W (ac_s1 F+88) (Z.of_nat (32+cells_size (map C8 sv)))).
      rewrite Nat2Z.inj_add,bytes. exact tail.
  - eapply rw_cells_transport;[exact hn|exact mu|exact mono|exact kept].
Qed.

Lemma fake_frame resv b F FB R d s m m' c sv hw p q :
  Params.ctx04 resv F FB sv -> Scope.state b F FB R d s m c sv hw p q ->
  MemInvAc LR HP AI (arm_ctxA F FB) R d s m' c ->
  presFA AI (arm_ctxA F FB) (winVA (arm_ctxA F FB)) m m' ->
  (exists lo mid,dframeA F FB lo mid sv m') -> rw_cells psegsAS m' (ac_s1 F+112) [C8 hw] ->
  Scope.state b F FB R d s m' c sv hw p q.
Proof.
  intros ctx (fp & inv & _ & rest & (gap & xp & pad & xq) & sh) inv' pr df hn.
  pose proof ctx as (ok & top & fake & len & reserve).
  pose proof (FrameAlignment.A.arm_frame_aligned LR HP F FB R d s m c inv) as align.
  pose proof (Frame.disjoint_vm resv F FB R d s m c sv ctx inv) as sep.
  assert (clear:forall a,FB<=a<FB+1024 -> ~winVA (arm_ctxA F FB) a).
  { intros a ha. change (~(V_A F<=a<V_A F+SA_V_SIZE));lia. }
  assert (infk:In (ds_fkblkA FB) (ac_fk (arm_ctxA F FB))) by (left;reflexivity).
  refine (conj fp (conj inv' (conj (conj df hn) (conj _ (conj _ _))))).
  - eapply Frame.K.dfk_rest2A_presA;[exact rest|exact pr|exact infk|exact fake|exact align|exact Cells.span_ok|lia|lia|].
    unfold SA_DS_FKN. intros a bounds outside hit. exact ((clear a ltac:(lia)) hit).
  - exists gap. split;[|split];eapply Frame.fake_cells;
      first [exact xp|exact pad|exact xq|exact pr|lia|cbn;lia|cbn;intros a ha;apply clear;lia].
  - apply Cells.sh_cells. apply Cells.sh_cells in sh.
    eapply Frame.K.slot_shpresA;[exact sh|exact pr|exact infk|exact fake|exact align|lia|cbn;lia|].
    cbn. intros i hi. exists (FB+8*(52+i)+7);split;[lia|]. apply clear. change (0<=i<3) in hi;lia.
Qed.
End Save.
