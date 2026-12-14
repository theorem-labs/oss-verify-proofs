(** * ZL2.D4dRoom3 —        D4d: [OI] for a whole deflate() call, class-free.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Status.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require M2L0Keep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.D4dRoom ubsan_agrees.ZL2.D4dRoom2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma oi_lf : forall a b v, OI a b -> OI a (setD_lastflush v b).
Proof. intros a b v H. exact H. Qed.
Lemma oi_st : forall a b v, OI a b -> OI a (setD_status v b).
Proof. intros a b v H. exact H. Qed.
Lemma oi_wr : forall a b v, OI a b -> OI a (setD_wrap v b).
Proof. intros a b v H. exact H. Qed.

Lemma oi_trailer : forall a s c t, OI a s -> deflate_trailer s = DfRet c t -> OI a t.
Proof.
  intros a s c t H E. unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-.
  match goal with |- OI _ (if ?c then _ else _) => destruct c end;
    [apply oi_wr|]; apply oi_fp; apply oi_setts; exact H.
Qed.

Lemma oi_header : forall s, OI s (zlib_header s) /\ OI s (gzip_header s).
Proof.
  intros s. split; [unfold zlib_header | unfold gzip_header]; cbv zeta; apply oi_fields; reflexivity.
Qed.

(** What a state at deflate_run needs for [dispatch_oi] *)
Definition RQ (s : DSt) : Prop :=
  rkI s /\ QE s /\ 1 <= dg_w_size (d_cfg s) /\ 6 <= dg_pending_buf_size (d_cfg s).

Theorem run_oi : forall f s c t, RQ s -> deflate_run f s = DfRet c t -> OI s t.
Proof.
  intros f s c t (Is & Qs & Hw & Hp) E. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - destruct (dispatch f s) as [bs sa] eqn:Ed.
    pose proof (dispatch_oi f s bs sa Is Qs Hw Hp Ed) as O.
    destruct bs; cbv iota in E.
    + injection E as _ <-. destruct (Z.eqb _ 0); [apply oi_lf|]; exact O.
    + match type of E with context [flush_pending ?X] => change X with (bd_sc f sa) in E end.
      assert (Oc : OI s (flush_pending (bd_sc f sa))).
      { apply oi_fp. unfold bd_sc. cbv zeta.
        repeat match goal with |- OI _ (if ?c then _ else _) => destruct c end;
          repeat first [apply oi_setls | apply oi_setts]; exact O. }
      destruct (Z.eqb _ 0); [injection E as _ <-; apply oi_lf; exact Oc|].
      destruct (negb _); [injection E as _ <-; exact Oc|].
      destruct (Z.leb _ 0); [injection E as _ <-; exact Oc | exact (oi_trailer _ _ _ _ Oc E)].
    + injection E as _ <-. destruct (Z.eqb _ 0); [apply oi_lf|]; apply oi_st; exact O.
    + destruct (negb _); [injection E as _ <-; apply oi_st; exact O|].
      destruct (Z.leb _ 0); [injection E as _ <-; apply oi_st; exact O|].
      exact (oi_trailer _ _ _ _ (oi_st _ _ _ O) E).
  - destruct (negb _); [injection E as _ <-; apply oi_refl|].
    destruct (Z.leb _ 0); [injection E as _ <-; apply oi_refl | exact (oi_trailer _ _ _ _ (oi_refl s) E)].
Qed.

Lemma fp_qe : forall s, 0 <= bw_valid (ts_bw (d_ts s)) <= 16 -> 0 <= zs_availout (d_strm s) ->
  zs_availout (d_strm (flush_pending s)) <> 0 -> QE (flush_pending s).
Proof.
  intros s V A N. split; [exact (M2L0Keep.fp_drained_any s A N)|].
  exact (proj2 (proj2 (proj2 (proj2 (fp_parts s)))) V).
Qed.

Lemma zlen0_nil : forall (l : list Z), zlen l = 0 -> l = [].
Proof. intros [|a r] H; [reflexivity | unfold zlen in H; cbn [length] in H; lia]. Qed.

Theorem body_oi : forall f s c t, rkI s -> 0 <= bw_valid (ts_bw (d_ts s)) <= 16 -> bw_out (ts_bw (d_ts s)) = [] ->
  1 <= dg_w_size (d_cfg s) -> 6 <= dg_pending_buf_size (d_cfg s) ->
  deflate_body f s = DfRet c t -> OI s t.
Proof.
  intros f s c t Is V Q Hw Hp E. unfold deflate_body in E. cbv zeta in E.
  destruct (_ && _); [injection E as _ <-; apply oi_refl|].
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (R0 : RQ s0 /\ OI s s0 /\ 0 <= bw_valid (ts_bw (d_ts s0)) <= 16).
  { unfold s0. destruct (_ && _); (split; [split; [exact Is|]; split; [split; [exact Q | exact V]|]; split; [exact Hw | exact Hp]|]);
      (split; [first [apply oi_refl | apply oi_st; apply oi_refl] | exact V]). }
  destruct R0 as (R0 & O0 & V0).
  assert (Hh : forall h, (h = zlib_header \/ h = gzip_header) ->
            (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)
             then DfRet Z_OK (setD_lastflush (-1) (flush_pending (h s0)))
             else deflate_run f (flush_pending (h s0))) = DfRet c t -> OI s t).
  { intros h Hh E2.
    assert (Oh : OI s (flush_pending (h s0)))
      by (apply oi_fp; apply (oi_trans _ s0); [exact O0 | destruct Hh as [-> | ->]; apply oi_header]).
    destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)) eqn:Ep.
    - injection E2 as _ <-. apply oi_lf. exact Oh.
    - apply negb_false_iff, Z.eqb_eq in Ep. apply zlen0_nil in Ep.
      apply (oi_trans _ _ _ Oh). apply (run_oi f _ c t); [|exact E2].
      assert (HP : (rkI s0 -> rkI (h s0)) /\ (SV s0 -> SV (h s0)) /\ d_cfg (h s0) = d_cfg s0).
      { destruct Hh as [-> | ->].
        - destruct (zlib_header_parts s0) as (_ & A & _ & _ & B & C & _). split; [exact A|]. split; [exact B | exact C].
        - destruct (gzip_header_parts s0) as (_ & A & _ & _ & B & C & _). split; [exact A|]. split; [exact B | exact C]. }
      destruct HP as (HI & HV & HC). destruct R0 as (I0 & _ & W0 & P0).
      destruct (fp_parts (h s0)) as (FL & FI & FS & FT & FV).
      destruct (flush_pending_frame (h s0)) as (_ & FC & _).
      split; [unfold rkI in *; rewrite FL, FS; exact (HI I0)|].
      split; [split; [exact Ep | exact (FV (HV V0))]|].
      rewrite FC, HC. split; [exact W0 | exact P0]. }
  destruct (Z.eqb (d_status s0) INIT_STATE); [exact (Hh zlib_header (or_introl eq_refl) E)|].
  destruct (Z.eqb (d_status s0) GZIP_STATE); [exact (Hh gzip_header (or_intror eq_refl) E)|].
  exact (oi_trans _ _ _ O0 (run_oi f s0 c t R0 E)).
Qed.

Theorem call_oi : forall f t0 c t1, rkI t0 -> GW t0 -> 0 <= zs_availout (d_strm t0) ->
  deflate f t0 = DfRet c t1 -> OI t0 t1.
Proof.
  intros f t0 c t1 Is (V & Hw & _ & Hp & _) A E. unfold SV in V. unfold deflate in E. cbv zeta in E.
  destruct (_ || _); [injection E as _ <-; apply oi_refl|].
  destruct (_ && _); [injection E as _ <-; apply oi_refl|].
  destruct (Z.eqb (zs_availout (d_strm t0)) 0); [injection E as _ <-; apply oi_refl|].
  set (s0 := setD_lastflush f t0) in E.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0)) eqn:Ep.
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending s0))) 0) eqn:Ea.
    + injection E as _ <-. apply oi_lf. apply oi_fp. apply oi_lf. apply oi_refl.
    + apply Z.eqb_neq in Ea.
      apply (oi_trans _ (flush_pending s0)); [apply oi_fp; apply oi_lf; apply oi_refl|].
      destruct (fp_qe s0 V A Ea) as (Q1 & V1).
      destruct (fp_parts s0) as (FL & FI & FS & _).
      destruct (flush_pending_frame s0) as (_ & FC & _).
      apply (body_oi f (flush_pending s0) c t1); [| exact V1 | exact Q1 | rewrite FC; exact Hw | rewrite FC; unfold s0; cbn [d_cfg setD_lastflush]; lia | exact E].
      unfold rkI in *. rewrite FL, FS. exact Is.
  - apply negb_false_iff, Z.eqb_eq in Ep. apply zlen0_nil in Ep.
    destruct (_ && _ && _); [injection E as _ <-; apply oi_lf; apply oi_refl|].
    apply (oi_trans _ s0); [apply oi_lf; apply oi_refl|].
    exact (body_oi f s0 c t1 Is V Ep Hw ltac:(unfold s0; cbn [d_cfg setD_lastflush]; lia) E).
Qed.
