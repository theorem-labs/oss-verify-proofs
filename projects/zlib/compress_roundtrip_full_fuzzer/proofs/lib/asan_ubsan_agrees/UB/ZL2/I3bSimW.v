(* U twin of               (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I3bSimW — the ref run's trips against slow paths that keep every offset at most W (pc-inflate,
                ;        I3b link 3). NEW.

    R2/UB.R2.Z5Sim.sim_step / sim_run with the slow segments' [PathW] (ZL2/I3bLoopW) and with [DDm] (not only Z5Sim's [Rd])
    between the ref state and the slow state at every segment's start:
    - a ref trip that is the slow trip: one slow trip from the [DDm]-related slow state; its offsets by
      ZL2/UB.ZL2.I3bLKO.dispatch_off_eq from the ref trip's (H_OFF1 / H_OFF2);
    - a fast trip: the fast path's slow path from the trip's LEN state (H_FASTW, ZL2/UB.ZL2.I3bLoopW.fast_relW), moved onto
      the slow state's own path by the dead-field lockstep ([path_lock]: [LocW] crosses [DDm], [LocW_DDm]).
    The ref-side facts are Section hypotheses, at the ref states [GOOD] holds at: H_OFF1 (a MATCH offset is at most W),
    H_OFF2 (a trip that runs on from anywhere but LIT to LEN or MATCH ends at most W), H_FASTW (the fast path from a
    trip's LEN state, with its slow path's [PathW]). Link 2 discharges them from RT's.
    [14] (       ,           , P3 at zlib 1.4): 1.4's LEN takes the fast path only when also [bits < 8], so H_FASTW
    is asked only there: it gains the premise [ir_bits (w_r wm) < 8], which [sim_stepW] reads off the fast case of
    [arm_LEN_split14] (R2/Z5Sim.arm_LEN_split with the third test kept). *)

From Stdlib Require Import ZArith List Bool Lia Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateFast.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import InflateArms.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZlibSpec.zmodel.InflateArmsU.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.ZSem.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Dead3.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Split.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2.Z5Sim.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.R2W.ZTrack.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bLKO.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bS1P.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bLoopW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bSplitM.
Local Open Scope Z_scope.

Notation NF := Z_NO_FLUSH.

(** [14] R2/Z5Sim.arm_LEN_split with 1.4's third fast-path test kept in the fast case. *)
Lemma arm_LEN_split14 : forall w,
  arm_LEN ivar_ref w = arm_LEN ivar_slow w
  \/ (6 <= ir_have (w_r w) /\ 258 <= ir_left (w_r w) /\ ir_bits (w_r w) < 8
      /\ arm_LEN ivar_ref w = ARun tt (fastres w)).
Proof.
  intros w. destruct ((6 <=? ir_have (w_r w)) && (258 <=? ir_left (w_r w)) && (ir_bits (w_r w) <? 8)) eqn:G.
  - right. pose proof G as G'. apply andb_prop in G' as [G' G3]. apply andb_prop in G' as [G1 G2].
    apply Z.leb_le in G1. apply Z.leb_le in G2. apply Z.ltb_lt in G3.
    split; [exact G1|]. split; [exact G2|]. split; [exact G3|].
    unfold arm_LEN. rewrite abind_run. cbn [gr]. cbv beta. change (iv_fast ivar_ref) with true. cbn [andb].
    rewrite G. cbv beta iota delta [abind amodify gs aret]. unfold fastres. cbv zeta.
    destruct (is_mode (w_s (LOAD (inflate_fast (RESTORE w)))) =? TYPE); reflexivity.
  - left. unfold arm_LEN. rewrite !abind_run. cbn [gr]. cbv beta.
    change (iv_fast ivar_ref) with true. change (iv_fast ivar_slow) with false. cbn [andb]. rewrite G.
    cbv beta iota. apply app_eq. reflexivity.
Qed.

(** ** StepsN at any machine *)

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma StepsN_S_firstG : forall iv fl n v u, StepsN iv fl (S n) v u ->
  exists a, dispatch iv fl v = ARun tt a /\ StepsN iv fl n a u.
Proof. intros iv fl n v u H. inversion H; subst. eexists. split; eassumption. Qed.

Lemma StepsN_0_invG : forall iv fl v u, StepsN iv fl 0 v u -> u = v.
Proof. intros iv fl v u H. inversion H; reflexivity. Qed.

Lemma StepsN_lastG : forall iv fl n v u, StepsN iv fl (S n) v u ->
  exists p, StepsN iv fl n v p /\ dispatch iv fl p = ARun tt u.
Proof.
  intros iv fl n. induction n as [|n IH]; intros v u H.
  - destruct (StepsN_S_firstG _ _ _ _ _ H) as (a & E & S0). rewrite (StepsN_0_invG _ _ _ _ S0).
    exists v. split; [apply SN0 | exact E].
  - destruct (StepsN_S_firstG _ _ _ _ _ H) as (a & E & S1). destruct (IH a u S1) as (p & Sp & Ep).
    exists p. split; [exact (SNS _ _ _ _ _ _ E Sp) | exact Ep].
Qed.

Lemma StepsN_detG : forall iv fl n v a b, StepsN iv fl n v a -> StepsN iv fl n v b -> a = b.
Proof.
  intros iv fl n. induction n as [|n IH]; intros v a b Ha Hb.
  - rewrite (StepsN_0_invG _ _ _ _ Ha), (StepsN_0_invG _ _ _ _ Hb). reflexivity.
  - destruct (StepsN_S_firstG _ _ _ _ _ Ha) as (x1 & E1 & S1). destruct (StepsN_S_firstG _ _ _ _ _ Hb) as (x2 & E2 & S2).
    rewrite E1 in E2. injection E2 as <-. exact (IH x1 a b S1 S2).
Qed.

(** ** The local facts cross the dead-field relation *)

Lemma DDm_match_off : forall a b, DDm a b -> is_mode (w_s a) = MATCH -> is_offset (w_s a) = is_offset (w_s b).
Proof.
  intros a b E M. unfold DDm in E. rewrite M in E. destruct E as (_ & _ & E3).
  apply (f_equal is_offset) in E3. exact E3.
Qed.

Lemma LocW_DDm : forall W fl a b, DDm a b -> LocW W fl a -> LocW W fl b.
Proof.
  intros W fl a b E (L1 & L2). pose proof (EQD_mode _ _ _ E) as Mab. split.
  - intros Mb. rewrite <- Mab in Mb. rewrite <- (DDm_match_off a b E Mb). exact (L1 Mb).
  - intros Hb u' Eu Hu'. assert (Ha : is_mode (w_s a) <> LIT) by (rewrite Mab; exact Hb).
    pose proof (LKO_dispatch fl a b E Ha) as R. rewrite Eu in R.
    destruct (dispatch ivar_slow fl a) as [[] ua | ua | rc ua] eqn:Ea; cbn in R; try contradiction.
    destruct (dispatch_off_eq fl a b ua u' E Ha Ea Eu) as (Mu & Ou).
    rewrite <- Mu in Hu'. rewrite <- (Ou Hu'). exact (L2 Ha ua eq_refl Hu').
Qed.

Lemma PathW_tail : forall W fl n a a1, PathW W fl (S n) a -> dispatch ivar_slow fl a = ARun tt a1 -> PathW W fl n a1.
Proof. intros W fl n a a1 P E j u Hj Sj. exact (P (S j) u ltac:(lia) (SNS _ _ _ _ _ _ E Sj)). Qed.

(** A slow path from [a] and the slow path from a [DDm]-related [b]: same length, related ends, [PathW] moves. *)
Lemma path_lock : forall W fl n a a', StepsN ivar_slow fl n a a' -> forall b, DDm a b -> PathW W fl n a ->
  exists b', StepsN ivar_slow fl n b b' /\ DDm a' b' /\ PathW W fl n b.
Proof.
  intros W fl n a a' H. induction H as [w | n w a1 v1 Ed _ IH]; intros b E P.
  - exists b. split; [apply SN0|]. split; [exact E|]. intros j u Hj. lia.
  - pose proof (LK_dispatch fl w b E) as R. rewrite Ed in R.
    destruct (dispatch ivar_slow fl b) as [[] b1 | b1 | rc b1] eqn:Eb; cbn in R; try contradiction.
    destruct R as (_ & R1).
    destruct (IH b1 R1 (PathW_tail W fl n w a1 P Ed)) as (b' & Sb & Db & Pb).
    exists b'. split; [exact (SNS _ _ _ _ _ _ Eb Sb)|]. split; [exact Db|].
    intros j u Hj Sj. destruct j as [|j].
    + rewrite (StepsN_0_invG _ _ _ _ Sj). exact (LocW_DDm W fl w b E (P 0%nat w ltac:(lia) (SN0 _ _ _))).
    + destruct (StepsN_S_firstG _ _ _ _ _ Sj) as (x1 & E1 & S1). rewrite Eb in E1. injection E1 as <-.
      exact (Pb j u ltac:(lia) S1).
Qed.

(** ** The simulation *)

Section SimW.
  Variable W : Z.
  Variable PRE : iw -> Prop.
  Variable GOOD : iw -> Prop.
  Hypothesis H_OFF1 : forall r, GOOD r -> is_mode (w_s r) = MATCH -> is_offset (w_s r) <= W.
  Hypothesis H_OFF2 : forall r r', GOOD r -> is_mode (w_s r) <> LIT -> dispatch ivar_ref NF r = ARun tt r' ->
    dispatch ivar_ref NF r = dispatch ivar_slow NF r ->
    (is_mode (w_s r') = LEN \/ is_mode (w_s r') = MATCH) -> is_offset (w_s r') <= W.
  Hypothesis H_FASTW : forall r wm, PRE r -> GOOD r -> WMIDm r wm -> is_mode (w_s wm) = LEN ->
    6 <= ir_have (w_r wm) -> 258 <= ir_left (w_r wm) ->
    ir_bits (w_r wm) < 8 ->   (* [14] *)
    dispatch ivar_ref NF r = arm_LEN ivar_ref wm ->
    exists m v', (0 < m)%nat /\ StepsN ivar_slow NF m wm v' /\ PathW W NF m wm
      /\ EQD mALL (LOAD (inflate_fast (RESTORE wm))) v'.

  (** A ref trip that is the slow trip. *)
  Lemma sim_same : forall r v r', GOOD r -> DDm r v -> dispatch ivar_ref NF r = ARun tt r' ->
    dispatch ivar_ref NF r = dispatch ivar_slow NF r ->
    exists m v', StepsN ivar_slow NF m v v' /\ PathW W NF m v /\ DDm r' v'.
  Proof.
    intros r v r' G E Er Eq.
    pose proof (LK_dispatch NF r v E) as R. rewrite <- Eq, Er in R.
    destruct (dispatch ivar_slow NF v) as [[] v1 | v1 | rc v1] eqn:Ev; cbn in R; try contradiction.
    destruct R as (_ & R1).
    exists 1%nat, v1. split; [exact (SNS _ _ _ _ _ _ Ev (SN0 _ _ _))|]. split; [| exact R1].
    intros j u Hj Sj. assert (j = 0%nat) by lia. subst j. rewrite (StepsN_0_invG _ _ _ _ Sj).
    pose proof (EQD_mode _ _ _ E) as Mrv. split.
    - intros Mv. rewrite <- Mrv in Mv. rewrite <- (DDm_match_off r v E Mv). exact (H_OFF1 r G Mv).
    - intros Hv u' Eu Hu'. rewrite Ev in Eu. injection Eu as <-.
      assert (Hr : is_mode (w_s r) <> LIT) by (rewrite Mrv; exact Hv).
      assert (Esr : dispatch ivar_slow NF r = ARun tt r') by (rewrite <- Eq; exact Er).
      destruct (dispatch_off_eq NF r v r' v1 E Hr Esr Ev) as (Mu & Ou).
      rewrite <- Mu in Hu'. rewrite <- (Ou Hu'). exact (H_OFF2 r r' G Hr Er Eq Hu').
  Qed.

  Theorem sim_stepW : forall r v r', PRE r -> GOOD r -> DDm r v -> dispatch ivar_ref NF r = ARun tt r' ->
    exists m v', StepsN ivar_slow NF m v v' /\ PathW W NF m v /\ DDm r' v'.
  Proof.
    intros r v r' P G E Er.
    destruct (dispatch_splitM r) as [Eq | (wm & Mwm & WM & E1 & E2)]; [exact (sim_same r v r' G E Er Eq)|].
    destruct (arm_LEN_split14 wm) as [EqL | (Hh & Hl & Hb & EF)].   (* [14] *)
    { apply (sim_same r v r' G E Er). rewrite E1, E2. exact EqL. }
    rewrite E1, EF in Er. injection Er as <-.
    destruct (H_FASTW r wm P G WM Mwm Hh Hl Hb E1) as (m & v2 & Hm & S2 & P2 & D2).
    pose proof (fastres_DD wm v2 Mwm D2) as F2.
    assert (Ewm : dispatch ivar_slow NF wm = dispatch ivar_slow NF r)
      by (rewrite E2; exact (dispatch_LEN _ _ wm Mwm)).
    destruct m as [|m]; [lia|].
    destruct (StepsN_S_firstG _ _ _ _ _ S2) as (u1 & Eu1 & S21).
    pose proof (LK_dispatch NF r v E) as R. rewrite <- Ewm, Eu1 in R.
    destruct (dispatch ivar_slow NF v) as [[] u2 | u2 | rc u2] eqn:Ev; cbn in R; try contradiction.
    destruct R as (_ & R1).
    destruct (path_lock W NF m u1 v2 S21 u2 R1 (PathW_tail W NF m wm u1 P2 Eu1)) as (v4 & S4 & D4 & P4).
    exists (S m), v4. split; [exact (SNS _ _ _ _ _ _ Ev S4)|]. split; [| exact (DDm_trans _ _ _ F2 D4)].
    intros j u Hj Sj. destruct j as [|j].
    - rewrite (StepsN_0_invG _ _ _ _ Sj). pose proof (EQD_mode _ _ _ E) as Mrv. split.
      + intros Mv. rewrite <- Mrv in Mv. rewrite <- (DDm_match_off r v E Mv). exact (H_OFF1 r G Mv).
      + intros Hv u' Eu Hu'. rewrite Ev in Eu. injection Eu as <-.
        assert (Hr : is_mode (w_s r) <> LIT) by (rewrite Mrv; exact Hv).
        assert (Er1 : dispatch ivar_slow NF r = ARun tt u1) by (rewrite <- Ewm; exact Eu1).
        destruct (dispatch_off_eq NF r v u1 u2 E Hr Er1 Ev) as (Mu & Ou).
        rewrite <- Mu in Hu'. rewrite <- (Ou Hu').
        destruct (P2 0%nat wm ltac:(lia) (SN0 _ _ _)) as (_ & L2).
        exact (L2 ltac:(rewrite Mwm; discriminate) u1 Eu1 Hu').
    - destruct (StepsN_S_firstG _ _ _ _ _ Sj) as (x1 & E1' & S1'). rewrite Ev in E1'. injection E1' as <-.
      exact (P4 j u ltac:(lia) S1').
  Qed.

  (** Along a ref run of PRE and GOOD states. *)
  Variable r0 : iw.
  Hypothesis H_PRE : forall r, Steps ivar_ref NF r0 r -> PRE r.
  Hypothesis H_GOOD : forall r, Steps ivar_ref NF r0 r -> GOOD r.

  Theorem sim_runW : forall k r, StepsN ivar_ref NF k r0 r ->
    exists m v, StepsN ivar_slow NF m r0 v /\ PathW W NF m r0 /\ DDm r v.
  Proof.
    induction k as [|k IH]; intros r H.
    - rewrite (StepsN_0_invG _ _ _ _ H). exists 0%nat, r0. split; [apply SN0|]. split; [intros j u Hj; lia|].
      exact (DDm_refl r0).
    - destruct (StepsN_lastG _ _ _ _ _ H) as (p & Sp & Ep).
      destruct (IH p Sp) as (m & v & Sv & Pv & Dv).
      assert (Rp : Steps ivar_ref NF r0 p) by exact (StepsN_Steps _ _ _ _ _ Sp).
      destruct (sim_stepW p v r (H_PRE p Rp) (H_GOOD p Rp) Dv Ep) as (m2 & v2 & S2 & P2 & D2).
      exists (m + m2)%nat, v2. split; [exact (StepsN_app _ _ _ _ _ _ Sv S2)|].
      split; [exact (PathW_app _ _ _ _ _ _ Sv Pv P2) | exact D2].
  Qed.
End SimW.

End RtBudS.
