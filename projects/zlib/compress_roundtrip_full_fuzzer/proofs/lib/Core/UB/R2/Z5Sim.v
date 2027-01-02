(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, TrArms route P): rt14 REPLACE; arm_LEN_split splits on the 1.4
   fast-path test (bits < 8 added).  Edit marked [14]. *)
(* U twin of            (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.Z5Sim — the ref machine's trips against the slow machine's (pc-inflate,           ; Z1's 5c)

    [Rd r v]: the slow trips from [r] and from [v] answer alike, at [DDm]-related states.
    - [sim_step]: a ref trip from [r] that runs to [r'] is matched by slow trips from [v] to some [v'] with [Rd r' v'].
      A fast trip that matches zero slow trips needs no special case: then [r'] is [DDm] to the state where the fast
      path started, whose slow trip is [r]'s.
    - [sim_end]: a ref trip from [r] that leaves or returns is matched by the slow trip from [v], at a [DDm]-related
      state.
    The fast path's slow counterpart is a Section hypothesis [H_FAST] (S1 through UB.R2.Z5Fast2.fast_rel, with its premises
    from the ref state's invariant; discharged in Z5Pre). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Inftrees.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Dead3.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.Z5Split.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.R2.Z5Fast2.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** The modes inflate_fast stops in *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition FMOK (r : fstep) : Prop := match r with FBreak _ m _ => m = TYPE \/ m = BAD | FCont _ => True end.

End RtBudS.
Ltac fmok_step Hd Hl :=
  lazymatch goal with
  | |- FMOK (if ?b then _ else _) => destruct b
  | |- FMOK (FCont _) => exact I
  | |- FMOK (FBreak _ _ _) => cbn [FMOK]; first [left; reflexivity | right; reflexivity]
  | |- FMOK (dodist _ _ _ _ _) => apply Hd
  | |- FMOK (dolen _ _ _ _ _) => apply Hl
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma dodist_modes : forall k x s here f, FMOK (dodist k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. cbn [dodist]. cbv zeta. repeat fmok_step IH IH.
Qed.

Lemma dolen_modes : forall k x s here f, FMOK (dolen k x s here f).
Proof.
  induction k as [|k IH]; intros x s here f; [exact I|]. cbn [dolen]. cbv zeta.
  repeat fmok_step dodist_modes IH.
Qed.

Lemma fast_trip_modes : forall x s f, FMOK (fast_trip x s f).
Proof. intros x s f. unfold fast_trip. apply dolen_modes. Qed.

Lemma iterZ_inv : forall {A B} (P : B -> Prop) n (step : A -> A + B) dflt a,
  (forall a, P (dflt a)) -> (forall a b, step a = inr b -> P b) -> P (iterZ n step dflt a).
Proof.
  intros A B P n step dflt a H1 H2. rewrite iterZ_nat. revert a. induction (Z.to_nat n) as [|k IH]; intros a0;
    cbn [iterK_nat]; [apply H1|].
  destruct (step a0) as [a1|b] eqn:E; [apply IH | exact (H2 a0 b E)].
Qed.

Lemma fast_mode : forall w, let m := is_mode (w_s (LOAD (inflate_fast (RESTORE w)))) in
  m = is_mode (w_s w) \/ m = TYPE \/ m = BAD.
Proof.
  intros w. cbv zeta. unfold inflate_fast. cbv zeta.
  match goal with |- context [iterZ ?n ?st ?df ?a] =>
    assert (HP : match snd (iterZ n st df a) with Some (m, _) => m = TYPE \/ m = BAD | None => True end);
    [ apply (iterZ_inv (fun r : ffs * option (Z * option Z) =>
               match snd r with Some (m, _) => m = TYPE \/ m = BAD | None => True end));
      [ intros a0; exact I
      | intros a0 b E; cbv beta in E;
        match type of E with context [fast_trip ?X ?S a0] =>
          pose proof (fast_trip_modes X S a0) as FM; revert E FM;
          destruct (fast_trip X S a0) as [f'|f' m msg]; intros E FM end;
        [ match type of E with context [if ?c then _ else _] => revert E; destruct c; intros E end;
          [discriminate E | injection E as <-; exact I]
        | injection E as <-; exact FM ] ]
    | destruct (iterZ n st df a) as [f mm] ] end.
  cbn [snd] in HP. destruct mm as [[m [msg|]]|]; cbv beta iota zeta;
    [right; exact HP | right; exact HP | left; reflexivity].
Qed.

(** ** The fast branch *)

Definition fastres (w : iw) : iw :=
  let w' := LOAD (inflate_fast (RESTORE w)) in
  if is_mode (w_s w') =? TYPE then wset_s w' (iset_back (w_s w') (-1)) else w'.

Lemma arm_LEN_split : forall w,
  arm_LEN ivar_ref w = arm_LEN ivar_slow w
  \/ (6 <= ir_have (w_r w) /\ 258 <= ir_left (w_r w) /\ arm_LEN ivar_ref w = ARun tt (fastres w)).
Proof.
  (* [14] zlib 1.4 LEN: the fast path also needs bits < 8; with bits >= 8 the ref machine takes the slow path *)
  intros w. destruct ((6 <=? ir_have (w_r w)) && (258 <=? ir_left (w_r w)) && (ir_bits (w_r w) <? 8)) eqn:G.
  - right. pose proof G as G'. apply andb_prop in G' as [G' _]. apply andb_prop in G' as [G1 G2].
    apply Z.leb_le in G1. apply Z.leb_le in G2.
    split; [exact G1|]. split; [exact G2|].
    unfold arm_LEN. rewrite abind_run. cbn [gr]. cbv beta. change (iv_fast ivar_ref) with true. cbn [andb].
    rewrite G. cbv beta iota delta [abind amodify gs aret]. unfold fastres. cbv zeta.
    destruct (is_mode (w_s (LOAD (inflate_fast (RESTORE w)))) =? TYPE); reflexivity.
  - left. unfold arm_LEN. rewrite !abind_run. cbn [gr]. cbv beta.
    change (iv_fast ivar_ref) with true. change (iv_fast ivar_slow) with false. cbn [andb]. rewrite G.
    cbv beta iota. apply app_eq. reflexivity.
Qed.

(** ** [DDm] is an equivalence; [RR DDm DDm] is transitive *)

Lemma DDm_refl : forall w, DDm w w.
Proof. intros w. split; [reflexivity | split; reflexivity]. Qed.

Lemma DDm_trans : forall a b c, DDm a b -> DDm b c -> DDm a c.
Proof.
  intros a b c E1 E2. pose proof (EQD_mode _ _ _ E1) as M. unfold DDm in *. rewrite <- M in E2.
  destruct E1 as (A1 & A2 & A3), E2 as (B1 & B2 & B3). split; [congruence | split; congruence].
Qed.

Lemma RR_trans : forall {A} (a b c : ares A), RR DDm DDm a b -> RR DDm DDm b c -> RR DDm DDm a c.
Proof.
  intros A a b c H1 H2. destruct a, b, c; cbn in *; try contradiction.
  - destruct H1 as (-> & H1), H2 as (-> & H2). split; [reflexivity | exact (DDm_trans _ _ _ H1 H2)].
  - exact (DDm_trans _ _ _ H1 H2).
  - destruct H1 as (-> & H1), H2 as (-> & H2). split; [reflexivity | exact (DDm_trans _ _ _ H1 H2)].
Qed.

Lemma Steps_lock : forall fl w1 u1, Steps ivar_slow fl w1 u1 -> forall w2, DDm w1 w2 ->
  exists u2, Steps ivar_slow fl w2 u2 /\ DDm u1 u2.
Proof.
  intros fl w1 u1 H. induction H as [w | w x y Ed _ IH]; intros w2 E; [exists w2; split; [apply St_refl | exact E]|].
  pose proof (LK_dispatch fl w w2 E) as R. rewrite Ed in R.
  destruct (dispatch ivar_slow fl w2) as [[] x2 | x2 | rc x2] eqn:E2; cbn in R; try contradiction.
  destruct R as (_ & R). destruct (IH x2 R) as (u2 & S2 & D2).
  exists u2. split; [exact (St_step _ _ _ _ _ E2 S2) | exact D2].
Qed.

(** derase's equality is [EQD mALL]. *)
Lemma EQD_of_derase : forall w1 w2, UB.R2.Z5Fast2.derase w1 = UB.R2.Z5Fast2.derase w2 -> EQD mALL w1 w2.
Proof.
  intros w1 w2 H. split; [exact (f_equal w_r H)|]. split; [exact (f_equal w_c H) | exact (f_equal w_s H)].
Qed.

(** ** The simulation *)

Definition Rd (r v : iw) : Prop := RR DDm DDm (dispatch ivar_slow Z_NO_FLUSH r) (dispatch ivar_slow Z_NO_FLUSH v).

Lemma Rd_of_DDm : forall r v, DDm r v -> Rd r v.
Proof. intros r v E. exact (LK_dispatch Z_NO_FLUSH r v E). Qed.

(** [RR_trans] at [Rd], proved once at variables: no use of it opens [dispatch]. *)
Local Lemma Rd_trans : forall a b c, Rd a b -> Rd b c -> Rd a c.
Proof. intros a b c H1 H2. unfold Rd in H1, H2 |- *. exact (RR_trans _ _ _ H1 H2). Qed.

Section Sim.
  (** [PRE]: the ref state's invariant (pinv), kept by its trips. *)
  Variable PRE : iw -> Prop.
  (** The fast path from a state where the trip reaches it, through S1. *)
  Hypothesis H_FAST : forall r wm, PRE r -> WMID r wm -> is_mode (w_s wm) = LEN ->
    6 <= ir_have (w_r wm) -> 258 <= ir_left (w_r wm) ->
    exists v', Steps ivar_slow Z_NO_FLUSH wm v' /\ EQD mALL (LOAD (inflate_fast (RESTORE wm))) v'.

  Lemma fastres_DD : forall wm v', is_mode (w_s wm) = LEN -> EQD mALL (LOAD (inflate_fast (RESTORE wm))) v' ->
    DDm (fastres wm) v'.
  Proof.
    intros wm v' M E. pose proof (fast_mode wm) as FM. cbv zeta in FM. rewrite M in FM.
    unfold fastres. cbv zeta. revert FM E. generalize (LOAD (inflate_fast (RESTORE wm))) as w'. intros w' FM E.
    destruct (is_mode (w_s w') =? TYPE) eqn:T.
    - apply Z.eqb_eq in T. unfold DDm.
      change (is_mode (w_s (wset_s w' (iset_back (w_s w') (-1))))) with (is_mode (w_s w')). rewrite T.
      destruct E as (E1 & E2 & E3). exact (conj E1 (conj E2 E3)).
    - unfold DDm. destruct FM as [F|[F|F]]; rewrite F; exact E.
  Qed.

  Theorem sim_step : forall r v r', PRE r -> Rd r v -> dispatch ivar_ref Z_NO_FLUSH r = ARun tt r' ->
    exists v', Steps ivar_slow Z_NO_FLUSH v v' /\ Rd r' v'.
  Proof.
    intros r v r' P R Er.
    assert (Same : dispatch ivar_ref Z_NO_FLUSH r = dispatch ivar_slow Z_NO_FLUSH r ->
                   exists v', Steps ivar_slow Z_NO_FLUSH v v' /\ Rd r' v').
    { intros Eq. unfold Rd in R. rewrite <- Eq, Er in R.
      destruct (dispatch ivar_slow Z_NO_FLUSH v) as [[] v1 | v1 | rc v1] eqn:Ev; cbn in R; try contradiction.
      destruct R as (_ & R). exists v1. split; [exact (Steps_one _ _ _ _ Ev) | exact (Rd_of_DDm _ _ R)]. }
    destruct (dispatch_split r) as [Eq | (wm & Mwm & WM & E1 & E2)]; [exact (Same Eq)|].
    destruct (arm_LEN_split wm) as [EqL | (Hh & Hl & EF)]; [apply Same; rewrite E1, E2; exact EqL|].
    rewrite E1, EF in Er. injection Er as <-.
    destruct (H_FAST r wm P WM Mwm Hh Hl) as (v2 & S2 & D2).
    pose proof (fastres_DD wm v2 Mwm D2) as F2.
    assert (Ewm : dispatch ivar_slow Z_NO_FLUSH wm = dispatch ivar_slow Z_NO_FLUSH r)
      by (rewrite E2; exact (dispatch_LEN _ _ wm Mwm)).
    inversion S2 as [w0 H0 H1 | w0 u1 v3 Ed S3 H0 H1]; subst.
    - (* the fast trip matched no slow trip *)
      exists v. split; [apply St_refl|].
      refine (Rd_trans _ _ _ (Rd_of_DDm _ _ F2) _). unfold Rd in R |- *. rewrite Ewm. exact R.
    - rewrite Ewm in Ed. unfold Rd in R. rewrite Ed in R.
      destruct (dispatch ivar_slow Z_NO_FLUSH v) as [[] u2 | u2 | rc u2] eqn:Ev; cbn in R; try contradiction.
      destruct R as (_ & R). destruct (Steps_lock _ _ _ S3 u2 R) as (v4 & S4 & D4).
      exists v4. split; [exact (St_step _ _ _ _ _ Ev S4)|]. exact (Rd_of_DDm _ _ (DDm_trans _ _ _ F2 D4)).
  Qed.

  (** A leave or a return is never the fast branch. *)
  Lemma ref_end_same : forall r a, (forall u, a <> ARun tt u) -> dispatch ivar_ref Z_NO_FLUSH r = a ->
    dispatch ivar_slow Z_NO_FLUSH r = a.
  Proof.
    intros r a Ha Er. destruct (dispatch_split r) as [Eq | (wm & Mwm & WM & E1 & E2)]; [rewrite <- Eq; exact Er|].
    destruct (arm_LEN_split wm) as [EqL | (Hh & Hl & EF)]; [rewrite E2, <- EqL, <- E1; exact Er|].
    rewrite E1, EF in Er. exfalso. exact (Ha _ (eq_sym Er)).
  Qed.

  Theorem sim_leave : forall r v y, Rd r v -> dispatch ivar_ref Z_NO_FLUSH r = ALeave y ->
    exists y', dispatch ivar_slow Z_NO_FLUSH v = ALeave y' /\ DDm y y'.
  Proof.
    intros r v y R Er. apply ref_end_same in Er; [| intros u; discriminate].
    unfold Rd in R. rewrite Er in R.
    destruct (dispatch ivar_slow Z_NO_FLUSH v) as [[] y' | y' | rc y']; cbn in R; try contradiction.
    exists y'. split; [reflexivity | exact R].
  Qed.

  Theorem sim_ret : forall r v rc y, Rd r v -> dispatch ivar_ref Z_NO_FLUSH r = ARet rc y ->
    exists y', dispatch ivar_slow Z_NO_FLUSH v = ARet rc y' /\ DDm y y'.
  Proof.
    intros r v rc y R Er. apply ref_end_same in Er; [| intros u; discriminate].
    unfold Rd in R. rewrite Er in R.
    destruct (dispatch ivar_slow Z_NO_FLUSH v) as [[] y' | y' | rc' y']; cbn in R; try contradiction.
    destruct R as (<- & R). exists y'. split; [reflexivity | exact R].
  Qed.

  (** Along a ref run of PRE states. *)
  Hypothesis PRE_step : forall r r', PRE r -> dispatch ivar_ref Z_NO_FLUSH r = ARun tt r' -> PRE r'.

  Theorem sim_run : forall r0 r, Steps ivar_ref Z_NO_FLUSH r0 r -> PRE r0 -> forall v0, Rd r0 v0 ->
    exists v, Steps ivar_slow Z_NO_FLUSH v0 v /\ Rd r v /\ PRE r.
  Proof.
    intros r0 r H. induction H as [w | w x y Ed _ IH]; intros P v0 R; [exists v0; split; [apply St_refl | tauto]|].
    destruct (sim_step w v0 x P R Ed) as (v1 & S1 & R1).
    destruct (IH (PRE_step w x P Ed) v1 R1) as (v & S & Rv & Pv).
    exists v. split; [exact (Steps_trans _ _ _ _ _ S1 S) | tauto].
  Qed.
End Sim.

End RtBudS.
