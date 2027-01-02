(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* BridgeW twin of                           (md5                                 ), pc-inflate           , I3a; module paths only *)
(** * Bridge.Infl.IFastBytes — pair I16, an RT-only fact: [inflate_fast] writes bytes.

    Every byte RT's [inflate_fast] puts in the output is a literal ([u8]) or a copy out of
    the window or the output itself, so if both hold bytes on entry, the output still does
    on every exit ([fast_loop_bytes]).  [IInv.icore] carries "RT's output holds bytes" for
    CHECK's Adler-32 fold; [IFast] uses this file to keep it across the fast path. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Spec.PngModel.Base
  Core.Spec.PngModel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.BridgeW.Infl.IInv.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.


Definition bbody (r : Core.Spec.PngModel.InflateFast.IfBody) : Prop :=
  match r with
  | Core.Spec.PngModel.InflateFast.BodyOk s' | Core.Spec.PngModel.InflateFast.BodyEob s' |
    Core.Spec.PngModel.InflateFast.BodyBad s' _ => zbytes (Core.Spec.PngModel.InflateFast.f_buf s')
  | Core.Spec.PngModel.InflateFast.BodyFuel => True
  end.

Definition bstep (r : Core.Spec.PngModel.InflateFast.IfStep) : Prop :=
  match r with
  | Core.Spec.PngModel.InflateFast.IfCont s' | Core.Spec.PngModel.InflateFast.IfStop s' |
    Core.Spec.PngModel.InflateFast.IfEob s' | Core.Spec.PngModel.InflateFast.IfBad s' _ => zbytes
    (Core.Spec.PngModel.InflateFast.f_buf s')
  | Core.Spec.PngModel.InflateFast.IfFuel => True
  end.

Lemma u8_byte_f : forall v, 0 <= Base.u8 v < 256.
Proof. intros v. unfold Base.u8. apply Z.mod_pos_bound. lia. Qed.

Section Bytes.
  Variable c : Core.Spec.PngModel.InflateFast.IfCtx.
  Hypothesis Hw : zbytes (Core.Spec.PngModel.InflateFast.f_window c).

  Lemma b_put : forall v s, 0 <= v < 256 -> zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> zbytes
    (Core.Spec.PngModel.InflateFast.f_buf (Core.Spec.PngModel.InflateFast.if_put v s)).
  Proof. intros v s Hv Hs. unfold Core.Spec.PngModel.InflateFast.if_put. cbn [Core.Spec.PngModel.InflateFast.f_buf].
    apply zbytes_zset; assumption. Qed.

  Lemma b_read : forall s r, zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> 0 <=
    Core.Spec.PngModel.InflateFast.if_read c s r < 256.
  Proof. intros s [i|i] Hs; cbn [Core.Spec.PngModel.InflateFast.if_read]; [apply Hw | apply Hs]. Qed.

  Lemma b_copyn : forall n s r s1 r1, Core.Spec.PngModel.InflateFast.if_copyn n c s r = (s1, r1) ->
    zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> zbytes (Core.Spec.PngModel.InflateFast.f_buf s1).
  Proof.
    induction n as [|n IH]; intros s r s1 r1 E Hs; cbn [Core.Spec.PngModel.InflateFast.if_copyn] in E.
    - injection E as <- _. exact Hs.
    - apply (IH _ _ _ _ E). apply b_put; [apply b_read; exact Hs | exact Hs].
  Qed.

  Lemma b_copy3w : forall f s r len s' r' l, Core.Spec.PngModel.InflateFast.if_copy3w f c s r len = Some (s', r', l) ->
    zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> zbytes (Core.Spec.PngModel.InflateFast.f_buf s').
  Proof.
    induction f as [|f IH]; intros s r len s' r' l E Hs; cbn [Core.Spec.PngModel.InflateFast.if_copy3w] in E;
      [discriminate E|].
    destruct (2 <? len); [|injection E as <- _ _; exact Hs].
    destruct (Core.Spec.PngModel.InflateFast.if_copyn 3 c s r) as [s1 r1] eqn:E1.
    exact (IH _ _ _ _ _ _ E (b_copyn _ _ _ _ _ E1 Hs)).
  Qed.

  Lemma b_copytail : forall s r len, zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> zbytes
    (Core.Spec.PngModel.InflateFast.f_buf (Core.Spec.PngModel.InflateFast.if_copytail c s r len)).
  Proof.
    intros s r len Hs. unfold Core.Spec.PngModel.InflateFast.if_copytail.
    destruct (len =? 0); [exact Hs|].
    destruct (Core.Spec.PngModel.InflateFast.if_copyn 1 c s r) as [s1 r1] eqn:E1.
    pose proof (b_copyn _ _ _ _ _ E1 Hs) as H1.
    destruct (1 <? len); [|exact H1].
    destruct (Core.Spec.PngModel.InflateFast.if_copyn 1 c s1 r1) as [s2 r2] eqn:E2. cbn [fst]. exact (b_copyn _ _ _ _ _
      E2 H1).
  Qed.

  Lemma b_copydirect : forall s r len s', Core.Spec.PngModel.InflateFast.if_copydirect c s r len = Some s' ->
    zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> zbytes (Core.Spec.PngModel.InflateFast.f_buf s').
  Proof.
    intros s r len s' E Hs. unfold Core.Spec.PngModel.InflateFast.if_copydirect in E.
    destruct (Core.Spec.PngModel.InflateFast.if_copyn 3 c s r) as [s1 r1] eqn:E1.
    destruct (Core.Spec.PngModel.InflateFast.if_copy3w Core.Spec.PngModel.InflateFast.copy_fuel c s1 r1 (Base.u32 (len -
      3))) as [[[s2 r2] l2]|] eqn:E2;
      [|discriminate E].
    injection E as <-. apply b_copytail. exact (b_copy3w _ _ _ _ _ _ _ E2 (b_copyn _ _ _ _ _ E1 Hs)).
  Qed.

  Ltac chain_copyn :=
    repeat match goal with
    | Ec : Core.Spec.PngModel.InflateFast.if_copyn _ c ?x _ = (?y, _), Hx : zbytes (Core.Spec.PngModel.InflateFast.f_buf
      ?x) |- _ =>
        pose proof (b_copyn _ _ _ _ _ Ec Hx); clear Ec
    end.

  Lemma b_winphase : forall s dist op len s' r' l, Core.Spec.PngModel.InflateFast.if_winphase c s dist op len = (s', r',
    l) ->
    zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> zbytes (Core.Spec.PngModel.InflateFast.f_buf s').
  Proof.
    intros s dist op len s' r' l E Hs. unfold Core.Spec.PngModel.InflateFast.if_winphase in E. cbv zeta in E.
    repeat first
      [ match type of E with context [match Core.Spec.PngModel.InflateFast.if_copyn ?n c ?x ?y with _ => _ end] =>
          let Ec := fresh "Ec" in destruct (Core.Spec.PngModel.InflateFast.if_copyn n c x y) as [? ?] eqn:Ec end
      | match type of E with context [if ?b then _ else _] => destruct b end ];
    injection E as <- _ _; chain_copyn; assumption.
  Qed.

  Lemma b_dodist : forall f len s h, zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> bbody
    (Core.Spec.PngModel.InflateFast.if_dodist f c len s h).
  Proof.
    induction f as [|f IH]; intros len s h Hs; cbn [Core.Spec.PngModel.InflateFast.if_dodist]; [exact I|]. cbv zeta.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end;
    repeat first
      [ match goal with |- context [match Core.Spec.PngModel.InflateFast.if_winphase ?c0 ?x ?d ?o ?l with _ => _ end] =>
          let E := fresh "Ew" in destruct (Core.Spec.PngModel.InflateFast.if_winphase c0 x d o l) as [[? ?] ?] eqn:E end
      | match goal with |- context [match Core.Spec.PngModel.InflateFast.if_copy3w ?f0 ?c0 ?x ?r ?l with _ => _ end] =>
          let E := fresh "E3" in destruct (Core.Spec.PngModel.InflateFast.if_copy3w f0 c0 x r l) as [[[? ?] ?]|] eqn:E
            end
      | match goal with |- context [match Core.Spec.PngModel.InflateFast.if_copydirect ?c0 ?x ?r ?l with _ => _ end] =>
          let E := fresh "Ed" in destruct (Core.Spec.PngModel.InflateFast.if_copydirect c0 x r l) as [?|] eqn:E end
      | match goal with |- context [if ?b then _ else _] => destruct b end ];
    cbn [bbody];
    first
      [ exact I
      | exact Hs
      | apply IH; exact Hs
      | (eapply b_copydirect; [eassumption | exact Hs])
      | (apply b_copytail; eapply b_copy3w; [eassumption|]; eapply b_winphase; [eassumption | exact Hs]) ].
  Qed.

  (** One exit of a [dolen] level.  The branches are tried by goal shape, so no unification
      ever reduces [if_dodist] at the literal fuel [tbl_fuel] (exponential). *)
  Ltac dl_close Hs IH :=
    match goal with
    | |- bbody (Core.Spec.PngModel.InflateFast.if_dodist _ _ _ _ _) =>
        apply b_dodist; unfold Core.Spec.PngModel.InflateFast.if_refill15;
        repeat match goal with |- context [if ?b then _ else _] => destruct b end; exact Hs
    | |- bbody (Core.Spec.PngModel.InflateFast.if_dolen _ _ _ _) => apply IH; exact Hs
    | |- bbody (Core.Spec.PngModel.InflateFast.BodyOk (Core.Spec.PngModel.InflateFast.if_put _ _)) => cbn [bbody]; apply
      b_put; [apply u8_byte_f | exact Hs]
    | |- bbody (Core.Spec.PngModel.InflateFast.BodyEob _) => cbn [bbody]; exact Hs
    | |- bbody (Core.Spec.PngModel.InflateFast.BodyBad _ _) => cbn [bbody]; exact Hs
    | |- bbody Core.Spec.PngModel.InflateFast.BodyFuel => exact I
    end.

  Lemma b_dolen : forall f s h, zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> bbody
    (Core.Spec.PngModel.InflateFast.if_dolen f c s h).
  Proof.
    induction f as [|f IH]; intros s h Hs; [exact I|].
    cbn [Core.Spec.PngModel.InflateFast.if_dolen]. cbv zeta.
    repeat match goal with |- context [if ?b then _ else _] => destruct b end.
    all: cbn beta iota.
    all: dl_close Hs IH.
  Qed.

  Lemma b_step : forall s, zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> bstep
    (Core.Spec.PngModel.InflateFast.if_step c s).
  Proof.
    intros s Hs. unfold Core.Spec.PngModel.InflateFast.if_step, Core.Spec.PngModel.InflateFast.if_body.
    generalize Core.Spec.PngModel.InflateFast.tbl_fuel as tf; intros tf.
    assert (H0 : zbytes (Core.Spec.PngModel.InflateFast.f_buf (Core.Spec.PngModel.InflateFast.if_refill15 c s))).
    { unfold Core.Spec.PngModel.InflateFast.if_refill15. destruct (_ <? _); exact Hs. }
    pose proof (b_dolen tf (Core.Spec.PngModel.InflateFast.if_refill15 c s)
                  (Core.Spec.PngModel.InflateFast.f_lcode c (Z.land (Core.Spec.PngModel.InflateFast.f_hold
                    (Core.Spec.PngModel.InflateFast.if_refill15 c s)) (Core.Spec.PngModel.InflateFast.f_lmask c))) H0)
                    as Hb.
    revert Hb.
    destruct (Core.Spec.PngModel.InflateFast.if_dolen tf c (Core.Spec.PngModel.InflateFast.if_refill15 c s)
                (Core.Spec.PngModel.InflateFast.f_lcode c (Z.land (Core.Spec.PngModel.InflateFast.f_hold
                  (Core.Spec.PngModel.InflateFast.if_refill15 c s)) (Core.Spec.PngModel.InflateFast.f_lmask c))))
      as [s'|s'|s' m|]; cbn [bbody bstep]; intros Hb; try exact I; try exact Hb.
    destruct (Core.Spec.PngModel.InflateFast.if_guard c s'); exact Hb.
  Qed.

  Lemma b_loop : forall n s r, zbytes (Core.Spec.PngModel.InflateFast.f_buf s) -> Core.Spec.PngModel.InflateFast.if_loop
    n c s = Some r -> bstep r.
  Proof using c Hw.
    (* step with [if_loop_S], never [cbn]: RT's own note, a [cbn] through the loop does not finish *)
    induction n as [|n IH]; intros s r Hs E; [discriminate E|].
    rewrite Core.Spec.PngModel.InflateFast.if_loop_S in E.
    pose proof (b_step s Hs) as Hb. revert Hb E.
    destruct (Core.Spec.PngModel.InflateFast.if_step c s) as [s'|s'|s'|s' m|]; cbn [bstep]; intros Hb E;
      try (injection E as <-; cbn [bstep]; exact Hb).
    exact (IH s' r Hb E).
  Qed.
End Bytes.

(** What [IFast] uses: the output after RT's fast loop holds bytes. *)
Lemma fast_loop_bytes : forall n c s r,
  zbytes (Core.Spec.PngModel.InflateFast.f_window c) -> zbytes (Core.Spec.PngModel.InflateFast.f_buf s) ->
    Core.Spec.PngModel.InflateFast.if_loop n c s = Some r -> bstep r.
Proof. intros n c s r Hw Hs E. exact (b_loop c Hw n s r Hs E). Qed.
