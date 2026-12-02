(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith NArith Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import TsafeQA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState DslPrimD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DslZlibS GzqS GzBoundS GzSeekM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require GzRunsKeepD SysWfKeepD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Top Require MokLogicSA MokPrimSA MokTickSA MokRoomSA MokRulesSA MokInvSA MokCapsSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Agreement Require DriverWalk GzipGrant GzipInputs GzipActions GzipSeekRuns GzipPositionInputs
  GzipPositionRange GzipPositions FrameState SlotModes SlotBudget.
Local Open Scope Z_scope.
#[local] Abbreviation pos t d := (GzRunsKeepD.RUN t (d_h d)).
Lemma stable t : FrameState.stable (fun d => pos t d).
Proof. intros d d' R (_ & _ & _ & E & _) _. now rewrite E. Qed.
Section Seek.
  Context {rc : runConstT}.
  Variables (resv : list (Z*Z)) (sc B6 L6 B8 NL0 NA0 N0 Y0 : Z).
  #[local] Abbreviation nm := MokRoomSA.NMAX_A.
  #[local] Abbreviation ks := MokPrimSA.K_SEC_SA.
  #[local] Abbreviation db := (MokPrimSA.DB nm B6 L6 B8 NL0 NA0 N0 Y0 ks MokRoomSA.H_A (MokRulesSA.OWNA_A MokRoomSA.LIM_A)).
  #[local] Abbreviation acc := GzipGrant.account.
  Local Opaque MokRoomSA.NMAX_A.
  Local Ltac framed := first [apply GzipInputs.account_stable|apply GzipInputs.location_stable|apply stable|apply GzipInputs.and_stable; framed].
  Lemma check_input w t X kb c ceiling j : 0 <= t < GzipPositionRange.limit ->
    MokLogicSA.dspecT nm (db X kb c (fun d => (acc X ceiling j d /\ pos t d) /\ GzipInputs.location w d))
      (@dsl_u16 PStateA aptr DslZlibS.zt DslZlibS.zobj)
      (fun mag d s mo R A n => (0<=mag<65536 /\ forall i e g, w = Some (i,e) ->
        DslState.h_p e = Some (DslZlibS.ZO_gz g) -> GzBoundS.gz_bndU g) /\
        db X kb c (fun d => acc X ceiling j d /\ GzipInputs.location w d) d s mo R A n).
  Proof.
    intros T d st mo R A n H. pose proof H as (D & [[[Cap [Ti [W Sys]]] Ru] Loc] & B).
    assert (Q : GzipPositionInputs.QS (t+1) d).
    { split; [split; [replace (t+1-1) with t by lia; exact Ru|split; [|exact W]]|].
      - intros i g E. exact (MokPrimSA.okh_slot_OI _ _ _ (MokCapsSA.cp_okh _ _ _ Cap) E).
      - exact (conj (MokCapsSA.cp_bytes _ _ _ Cap) (MokCapsSA.cp_prog _ _ _ Cap)). }
    pose proof (GzipPositionInputs.RS_u16 (t+1) d st Q) as U.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [|exact U]|].
    - exact (GzipInputs.simple B6 L6 B8 NL0 NA0 N0 Y0 _ ltac:(apply MokPrimSA.VMP_u16) ltac:(apply SysWfKeepD.KHS_u16) X kb c
                (fun d => (acc X ceiling j d /\ pos t d) /\ GzipInputs.location w d) ltac:(framed) d st mo R A n H).
    - intros [[mag d'] st'] R' A' mo' _ [(n' & E & D' & [[P Rk] L] & B') [_ M]]. exists n'. split; [exact E|].
      split; [split; [exact M|]|exact (conj D' (conj (conj P L) B'))]. intros i e g -> Eg.
      apply (GzipPositionRange.bounded t g T), (Rk i). change (e = DslBytes.nthN i (d_h d') DslState.h_empty) in L. now rewrite <- L.
  Qed.
  Hypothesis room : MokInvSA.ROOM_MAX nm NL0 NA0 N0 Y0 MokRoomSA.CARVE_MAX_A MokRoomSA.PTR_MAX_A
    MokRoomSA.SEC_MAX_A ks MokRoomSA.RMAP_MAX_A MokRoomSA.LIM_A.
  Lemma charge t X kb ceiling : 0<=t<GzipPositionRange.limit -> ceiling < 2^31 ->
    MokLogicSA.dspecT nm (db X kb 0 (fun d => acc X ceiling 64 d /\ pos t d)) (DriverWalk.arm resv sc 50%N)
        (fun _ => db X kb 0 (acc X ceiling 0)).
  Proof.
    intros T L. change (DriverWalk.arm resv sc 50%N) with (@ArmsGz4951S.op_gz_seek PStateA aptr (amallocD resv) afreeD psa_so set_so_psa).
    unfold ArmsGz4951S.op_gz_seek.
    eapply MokLogicSA.dspecT_bind; [apply GzipInputs.raw_get; framed|intros w].
    eapply MokLogicSA.dspecT_bind; [eapply GzipInputs.simple; [apply MokPrimSA.VMP_choice|apply SysWfKeepD.KHS_choice|framed]|intros wh].
    eapply MokLogicSA.dspecT_bind; [eapply GzipInputs.simple; [apply MokPrimSA.VMP_choice|apply SysWfKeepD.KHS_choice|framed]|intros sel].
    eapply MokLogicSA.dspecT_bind; [apply check_input, T|intros mag]. apply MokPrimSA.dspecT_pure_pre. intros [M Hg].
    destruct w as [[i e]|]; [destruct (DslState.h_p e) as [o|] eqn:E; [destruct o as [?|?|? ?|? ?|g|?]|]|]; cbv beta iota zeta; try solve [GzipActions.finish].
    eapply MokLogicSA.dspecT_bind; [eapply GzipActions.slot with (ticks:=0) (c:=0) (i:=i) (e:=e) (g:=g) (out:=snd);
      [exact room|exact E|lia|lia|lia|exact L|apply GzipSeekRuns.seek; [intros _; exact (Hg i e g eq_refl E)|]]|].
    - destruct (GzRunsKeepD.seek_off_cases_ru (DslState.h_n e) (Z.of_N wh) sel mag (GzqS.gztell_m g) ltac:(lia)) as [A|[A|[A _]]];
        [lia|rewrite A; unfold ArmsGz4951S.LLONG_MIN|rewrite A; unfold ArmsGz4951S.LLONG_MAX]; unfold GzSeekM.GZ_OFF_MAX; lia.
    - intros [r g']. GzipActions.store. GzipActions.note. GzipActions.finish.
  Qed.
  Lemma ready_50 : DriverWalk.positioned resv sc B6 L6 B8 NL0 NA0 N0 Y0 GzRunsKeepD.RUN 50%N.
  Proof.
    intros X kb t d st mo R A n [(D & [[C M] W] & B & KB & N & L & _) Rk].
    pose proof (GzipPositions.advance resv sc 50%N t X ltac:(lia) ltac:(lia) L d st (conj C (conj W Rk))) as Grow.
    pose proof (SlotModes.modes resv sc 50%N ltac:(lia) d st M) as Modes.
    change (n+38<=kb) in B.
    eapply tsafeQ_epost_mono; [eapply MokTickSA.tsafeQ_tall; [eapply MokTickSA.tsafeQ_tall; [apply (charge t X kb (t+64) ltac:(unfold GzipPositionRange.limit; lia) L d st mo R A n)|exact Modes]|exact Grow]|].
    - split; [exact D|]. split; [split; [split; [exact C|split; [unfold SlotBudget.remaining; lia|exact W]]|exact Rk]|lia].
    - intros [[x d'] st'] R' A' mo' _ [[(n' & E & D' & (C' & [U V] & W') & B' & Hi) M'] T'].
      cbn [fst snd] in *. exists n'. split; [exact E|]. split; [|exact T']. split; [exact D'|]. split; [exact (conj (conj C' M') W')|lia].
  Qed.
End Seek.
