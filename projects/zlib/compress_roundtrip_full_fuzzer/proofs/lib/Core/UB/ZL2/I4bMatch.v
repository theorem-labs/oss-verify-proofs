(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * ZL2.I4bMatch — a trip at any flush is matched exactly by the big run, or is the no-flush trip's leave
      (pc-inflate,           ;        I4b)

    R2/UB.R2.ZDisp.dispatch_MonoCP holds at every flush, but its leave clause reads "the big trip leaves at a More-related
    state, or the small leave is Starved". A flush exit can happen with no input left, so that clause does not say
    the big trip exits as well. Here:
    - [ExitL m mN]: a leave of [m] is matched exactly by [m] on the bigger state, or [mN] (the same program at
      Z_NO_FLUSH) makes the same leave;
    - [exit_match]: so a trip at [fl] that leaves is matched by the big trip at [fl], or the no-flush trip makes the
      same leave (then R2/ZRestart6.dispatch_restart applies as before);
    - [exit_partner]: when matched, and the big trip keeps the six call fields (KEEP and OF at [fl]), the big trip
      leaves AT the partner of the small leave, and the big trip at Z_NO_FLUSH leaves there, or goes on from it
      (ZL2/I4bExit's EXR). Every step is constructive: no case on an equality of states. NEW. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMono.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsF.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZDisp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZRestart.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZRestart2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.I4bExit.
Import ListNotations.
Local Open Scope Z_scope.
Local Open Scope am_scope.

(** ** Exact leaves, exit leaves, and runs that the no-flush program makes too *)

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Definition ExactL {A} (m : AM A) : Prop := forall dI dO V u V1, More dI dO V u -> m V = ALeave V1 ->
  exists u1, m u = ALeave u1 /\ More dI dO V1 u1.

Definition ExitL {A} (m mN : AM A) : Prop := forall dI dO V u V1, More dI dO V u -> m V = ALeave V1 ->
  (exists u1, m u = ALeave u1 /\ More dI dO V1 u1) \/ mN V = ALeave V1.

Definition RunSame {A} (m mN : AM A) : Prop := forall V a V1, m V = ARun a V1 -> mN V = ARun a V1.

Definition NoRun {A} (m : AM A) : Prop := forall V a V1, m V <> ARun a V1.

Lemma ExactL_leave : forall {A}, ExactL (@aleave A).
Proof.
  intros A dI dO V u V1 M E. unfold aleave in E |- *. injection E as <-. exists u. split; [reflexivity | exact M].
Qed.

Lemma ExactL_NL : forall {A} (m : AM A), NoLeave m -> ExactL m.
Proof. intros A m H dI dO V u V1 M E. exfalso. exact (H V V1 E). Qed.

Lemma ExactL_bind : forall {A B} (m : AM A) (f : A -> AM B), MonoA m -> ExactL m -> (forall a, ExactL (f a)) ->
  ExactL (abind m f).
Proof.
  intros A B m f Hm He Hf dI dO V u V1 M E. rewrite abind_run in E |- *.
  destruct (m V) as [a V2 | V2 | rc V2] eqn:Em; [| | discriminate E].
  - destruct (Hm dI dO V u M) as (R1 & _ & _). destruct (R1 a V2 Em) as (u2 & Eu & M2). rewrite Eu.
    exact (Hf a dI dO V2 u2 V1 M2 E).
  - injection E as <-. destruct (He dI dO V u V2 M Em) as (u1 & Eu & M1). rewrite Eu.
    exists u1. split; [reflexivity | exact M1].
Qed.

Lemma ExactL_if : forall {A} (b : bool) (m1 m2 : AM A), ExactL m1 -> ExactL m2 -> ExactL (if b then m1 else m2).
Proof. intros A b m1 m2 H1 H2. destruct b; assumption. Qed.

Lemma ExitL_same : forall {A} (m : AM A), ExitL m m.
Proof. intros A m dI dO V u V1 M E. right. exact E. Qed.

Lemma ExitL_exact : forall {A} (m mN : AM A), ExactL m -> ExitL m mN.
Proof. intros A m mN H dI dO V u V1 M E. left. exact (H dI dO V u V1 M E). Qed.

Lemma ExitL_if : forall {A} (b : bool) (m1 m2 n1 n2 : AM A), ExitL m1 n1 -> ExitL m2 n2 ->
  ExitL (if b then m1 else m2) (if b then n1 else n2).
Proof. intros A b m1 m2 n1 n2 H1 H2. destruct b; assumption. Qed.

Lemma ExitL_bind_same : forall {A B} (p : AM A) (k kN : A -> AM B), MonoA p -> (forall a, ExitL (k a) (kN a)) ->
  ExitL (abind p k) (abind p kN).
Proof.
  intros A B p k kN Hp Hk dI dO V u V1 M E. rewrite abind_run in E |- *. rewrite (abind_run p kN V).
  destruct (p V) as [a V2 | V2 | rc V2] eqn:Ep; [| right; exact E | discriminate E].
  destruct (Hp dI dO V u M) as (R1 & _ & _). destruct (R1 a V2 Ep) as (u2 & Eu & M2). rewrite Eu.
  exact (Hk a dI dO V2 u2 V1 M2 E).
Qed.

Lemma ExitL_bind : forall {A B} (p pN : AM A) (k kN : A -> AM B), MonoA p -> ExitL p pN -> RunSame p pN ->
  (forall a, ExitL (k a) (kN a)) -> ExitL (abind p k) (abind pN kN).
Proof.
  intros A B p pN k kN Hp He Hr Hk dI dO V u V1 M E. rewrite abind_run in E |- *. rewrite (abind_run pN kN V).
  destruct (p V) as [a V2 | V2 | rc V2] eqn:Ep; [| | discriminate E].
  - rewrite (Hr V a V2 Ep).
    destruct (Hp dI dO V u M) as (R1 & _ & _). destruct (R1 a V2 Ep) as (u2 & Eu & M2). rewrite Eu.
    exact (Hk a dI dO V2 u2 V1 M2 E).
  - injection E as <-.
    destruct (He dI dO V u V2 M Ep) as [(u1 & Eu & M1) | EN].
    + left. rewrite Eu. exists u1. split; [reflexivity | exact M1].
    + right. rewrite EN. reflexivity.
Qed.

Lemma RunSame_same : forall {A} (m : AM A), RunSame m m.
Proof. intros A m V a V1 E. exact E. Qed.

Lemma RunSame_if : forall {A} (b : bool) (m1 m2 n1 n2 : AM A), RunSame m1 n1 -> RunSame m2 n2 ->
  RunSame (if b then m1 else m2) (if b then n1 else n2).
Proof. intros A b m1 m2 n1 n2 H1 H2. destruct b; assumption. Qed.

Lemma RunSame_bind : forall {A B} (p pN : AM A) (k kN : A -> AM B), RunSame p pN -> (forall a, RunSame (k a) (kN a)) ->
  RunSame (abind p k) (abind pN kN).
Proof.
  intros A B p pN k kN Hp Hk V b V1 E. rewrite abind_run in E |- *.
  destruct (p V) as [a V2 | V2 | rc V2] eqn:Ep; try discriminate E.
  rewrite (Hp V a V2 Ep). exact (Hk a V2 b V1 E).
Qed.

Lemma NoRun_leave : forall {A}, NoRun (@aleave A).
Proof. intros A V a V1 E. discriminate E. Qed.

Lemma NoRun_bind : forall {A B} (m : AM A) (f : A -> AM B), (forall a, NoRun (f a)) -> NoRun (abind m f).
Proof.
  intros A B m f H V b V1 E. rewrite abind_run in E.
  destruct (m V) as [a V2 | V2 | rc V2]; try discriminate E. exact (H a V2 b V1 E).
Qed.

Lemma RunSame_norun : forall {A} (m mN : AM A), NoRun m -> RunSame m mN.
Proof. intros A m mN H V a V1 E. exfalso. exact (H V a V1 E). Qed.

(** ** The tactics: both programs side by side; they differ only where the flush is read *)

End RtBudS.
Ltac exactl_step :=
  lazymatch goal with
  | |- ExactL aleave => apply ExactL_leave
  | |- ExactL (abind _ _) => apply ExactL_bind; [ monoa | | intros ? ]
  | |- ExactL (if _ then _ else _) => apply ExactL_if
  | |- ExactL _ => apply ExactL_NL; noleave
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac exactl := repeat exactl_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac nr := repeat first [ apply NoRun_leave | (apply NoRun_bind; intros ?) ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac rs_step :=
  lazymatch goal with
  | |- RunSame ?m ?m => apply RunSame_same
  | |- RunSame (if ?b then _ else _) (if ?b then _ else _) => apply RunSame_if
  | |- RunSame (abind ?p _) (abind ?p _) => apply RunSame_bind; [ apply RunSame_same | intros ? ]
  | |- RunSame (abind _ _) (abind _ _) => apply RunSame_bind; [ | intros ? ]
  | |- RunSame _ _ => apply RunSame_norun; nr
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac rs := repeat rs_step.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

End RtBudS.
Ltac el_mono := first [ apply MonoA_codelens_while | apply MonoA_lenlens_while1 | apply MonoA_lenlens_while2 | monoa ].
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** [arm_tac] closes a chained arm's goal by its lemma and fails elsewhere. *)
End RtBudS.
Ltac el_step arm_tac :=
  lazymatch goal with
  | |- ExitL ?m ?m => apply ExitL_same
  | |- ExitL (abind ?p _) (abind ?p _) => apply ExitL_bind_same; [ el_mono | intros ? ]
  | |- ExitL (abind _ _) (abind _ _) => apply ExitL_bind; [ el_mono | | rs | intros ? ]
  | |- ExitL (if ?b then _ else _) (if ?b then _ else _) => apply ExitL_if
  | |- ExitL (match ?x with pair _ _ => _ end) (match ?x with pair _ _ => _ end) => destruct x; cbv beta iota
  | |- ExitL (let _ := _ in _) _ => cbv zeta
  | |- ExitL _ _ => first [ arm_tac | (apply ExitL_exact; exactl) ]
  end.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.
End RtBudS.
Ltac el arm_tac := repeat (el_step arm_tac).
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

(** ** The arms that read the flush *)

Lemma EL_TYPEDO : forall fl, ExitL (arm_TYPEDO ivar_slow fl) (arm_TYPEDO ivar_slow Z_NO_FLUSH).
Proof.
  intros fl. unfold arm_TYPEDO.
  change (iv_flush_exits ivar_slow && (Z_NO_FLUSH =? Z_TREES)) with false.
  destruct (iv_flush_exits ivar_slow && (fl =? Z_TREES)); [| apply ExitL_same].
  cbv beta iota. el fail.
Qed.

Lemma EL_TYPE : forall fl, ExitL (arm_TYPE ivar_slow fl) (arm_TYPE ivar_slow Z_NO_FLUSH).
Proof.
  intros fl. unfold arm_TYPE.
  change (iv_flush_exits ivar_slow && ((Z_NO_FLUSH =? Z_BLOCK) || (Z_NO_FLUSH =? Z_TREES))) with false.
  destruct (iv_flush_exits ivar_slow && ((fl =? Z_BLOCK) || (fl =? Z_TREES))).
  - apply ExitL_exact. apply ExactL_leave.
  - apply EL_TYPEDO.
Qed.

Lemma EL_STORED : forall fl, ExitL (arm_STORED ivar_slow fl) (arm_STORED ivar_slow Z_NO_FLUSH).
Proof.
  intros fl. unfold arm_STORED.
  change (iv_flush_exits ivar_slow && (Z_NO_FLUSH =? Z_TREES)) with false.
  destruct (iv_flush_exits ivar_slow && (fl =? Z_TREES)); [| apply ExitL_same].
  cbv beta iota. el fail.
Qed.

Lemma EL_CODELENS : forall fl, ExitL (arm_CODELENS ivar_slow fl) (arm_CODELENS ivar_slow Z_NO_FLUSH).
Proof.
  intros fl. unfold arm_CODELENS.
  change (iv_flush_exits ivar_slow && (Z_NO_FLUSH =? Z_TREES)) with false.
  destruct (iv_flush_exits ivar_slow && (fl =? Z_TREES)); [| apply ExitL_same].
  cbv beta iota. el fail.
Qed.

Lemma EL_LENLENS : forall fl, ExitL (arm_LENLENS ivar_slow fl) (arm_LENLENS ivar_slow Z_NO_FLUSH).
Proof.
  intros fl. unfold arm_LENLENS.
  el ltac:(idtac; lazymatch goal with |- ExitL (arm_CODELENS _ _) _ => apply EL_CODELENS end).
Qed.

Lemma EL_TABLE : forall fl, ExitL (arm_TABLE ivar_slow fl) (arm_TABLE ivar_slow Z_NO_FLUSH).
Proof.
  intros fl. unfold arm_TABLE.
  el ltac:(idtac; lazymatch goal with |- ExitL (arm_LENLENS _ _) _ => apply EL_LENLENS end).
Qed.

(** ** The trip *)

Theorem exit_match : forall fl dI dO V u V1, More dI dO V u -> Good V -> dispatch ivar_slow fl V = ALeave V1 ->
  (exists u1, dispatch ivar_slow fl u = ALeave u1 /\ More dI dO V1 u1)
  \/ dispatch ivar_slow Z_NO_FLUSH V = ALeave V1.
Proof.
  intros fl dI dO V u V1 M HG E. pose proof (mo_s _ _ _ _ M) as Hs.
  rewrite (dispatch_sel fl u), Hs. rewrite (dispatch_sel fl V) in E. rewrite (dispatch_sel Z_NO_FLUSH V).
  destruct HG as (_ & ND1 & ND2).
  enough (EL : ExitL (sel fl (is_mode (w_s V))) (sel Z_NO_FLUSH (is_mode (w_s V)))) by exact (EL dI dO V u V1 M E).
  clear E Hs M. unfold sel. cbv zeta.
  repeat (match goal with |- context [if is_mode (w_s V) =? ?X then _ else _] =>
            destruct (Z.eqb_spec (is_mode (w_s V)) X); cbv beta iota end);
  first [ contradiction
        | lazymatch goal with
          | |- ExitL (arm_TYPE _ _) _ => apply EL_TYPE
          | |- ExitL (arm_TYPEDO _ _) _ => apply EL_TYPEDO
          | |- ExitL (arm_STORED _ _) _ => apply EL_STORED
          | |- ExitL (arm_TABLE _ _) _ => apply EL_TABLE
          | |- ExitL (arm_LENLENS _ _) _ => apply EL_LENLENS
          | |- ExitL (arm_CODELENS _ _) _ => apply EL_CODELENS
          | _ => apply ExitL_same
          end ].
Qed.

(** When matched, and the big trip keeps the six call fields: the big trip at [fl] leaves at the partner, and the
    big trip at Z_NO_FLUSH leaves there too, or reaches the same answer from there, or runs into it. *)
Theorem exit_partner : forall fl dI dO W V' u1,
  dispatch ivar_slow fl W = ALeave u1 -> More dI dO V' u1 -> IC6 (w_c W) (w_c u1) ->
  partner dI dO W V' = u1
  /\ (dispatch ivar_slow Z_NO_FLUSH W = ALeave (partner dI dO W V')
      \/ dispatch ivar_slow Z_NO_FLUSH W = dispatch ivar_slow Z_NO_FLUSH (partner dI dO W V')
      \/ dispatch ivar_slow Z_NO_FLUSH W = ARun tt (partner dI dO W V')).
Proof.
  intros fl dI dO W V' u1 Eu M1 IC.
  assert (EP : partner dI dO W V' = u1).
  { rewrite (partner_ic6 dI dO W u1 V' IC). exact (partner_more_eq dI dO V' u1 M1). }
  rewrite EP. split; [reflexivity|].
  destruct (dispatch_fl_exit ivar_slow fl W) as [X2 | (w2 & X2 & _ & Y2)].
  - left. rewrite <- X2. exact Eu.
  - rewrite Eu in X2. injection X2 as <-. right. exact Y2.
Qed.

End RtBudS.
