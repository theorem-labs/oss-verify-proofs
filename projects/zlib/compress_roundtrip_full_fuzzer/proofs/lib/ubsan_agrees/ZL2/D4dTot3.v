(** * ZL2.D4dTot3 —        D4d, the counters, part 3: deflate_run, deflate_body, deflate.

    OWNER: g-residue (          ;           s1, D4d). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    [call_ot]: a deflate() call from a state with D4dCall2's premises keeps total_out - |out| and total_in - |done|
    (with D4dRoom's OI).  The headers touch only the checksum; the trailer writes through the queue. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import
  plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.CresChain plain_halts.Spec.PngModel.CbFold.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.SwWin plain_halts.SwFill plain_halts.SwEv.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.J2M2 Require M2L0Keep.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZL2.D4dRank plain_halts.ZL2.D4dTrip plain_halts.ZL2.D4dStored ubsan_agrees.ZL2.D4dCall ubsan_agrees.ZL2.D4dCall2 plain_halts.ZL2.D4dRoom ubsan_agrees.ZL2.D4dRoom2
  ubsan_agrees.ZL2.D4dRoom3 ubsan_halts.ZL2.D4dTot ubsan_agrees.ZL2.D4dTot2.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

Lemma ot_lf : forall a b v, OT a b -> OT a (setD_lastflush v b).
Proof. intros a b v H. exact H. Qed.
Lemma ot_st : forall a b v, OT a b -> OT a (setD_status v b).
Proof. intros a b v H. exact H. Qed.
Lemma ot_wr : forall a b v, OT a b -> OT a (setD_wrap v b).
Proof. intros a b v H. exact H. Qed.

Lemma ot_trailer : forall a s c t, OT a s -> deflate_trailer s = DfRet c t -> OT a t.
Proof.
  intros a s c t H E. unfold deflate_trailer in E. cbv zeta in E. injection E as _ <-.
  match goal with |- OT _ (if ?c then _ else _) => destruct c end;
    [apply ot_wr|]; apply ot_fp; apply ot_setts; exact H.
Qed.

Lemma ot_header : forall s, OT s (zlib_header s) /\ OT s (gzip_header s).
Proof. intros s. split; [unfold zlib_header | unfold gzip_header]; cbv zeta; apply ot_fields; reflexivity. Qed.

Definition RQ2 (s : DSt) : Prop :=
  rkI s /\ QE s /\ 1 <= dg_w_size (d_cfg s) /\ 6 <= dg_pending_buf_size (d_cfg s)
  /\ dg_w_size (d_cfg s) <= ls_windowsize (d_ls s) /\ ls_strstart (d_ls s) <= ls_windowsize (d_ls s).

Theorem run_ot : forall f s c t, RQ2 s -> deflate_run f s = DfRet c t -> OT s t.
Proof.
  intros f s c t (Is & Qs & Hw & Hp & Hwsz & Hss) E. unfold deflate_run in E. cbv zeta in E.
  destruct (_ || _ || _).
  - destruct (dispatch f s) as [bs sa] eqn:Ed.
    pose proof (dispatch_ot f s bs sa Is Qs Hw Hp Hwsz Hss Ed) as O.
    destruct bs; cbv iota in E.
    + injection E as _ <-. destruct (Z.eqb _ 0); [apply ot_lf|]; exact O.
    + match type of E with context [flush_pending ?X] => change X with (bd_sc f sa) in E end.
      assert (Oc : OT s (flush_pending (bd_sc f sa))).
      { apply ot_fp. unfold bd_sc. cbv zeta.
        repeat match goal with |- OT _ (if ?c then _ else _) => destruct c end;
          repeat first [apply ot_setls | apply ot_setts]; exact O. }
      destruct (Z.eqb _ 0); [injection E as _ <-; apply ot_lf; exact Oc|].
      destruct (negb _); [injection E as _ <-; exact Oc|].
      destruct (Z.leb _ 0); [injection E as _ <-; exact Oc | exact (ot_trailer _ _ _ _ Oc E)].
    + injection E as _ <-. destruct (Z.eqb _ 0); [apply ot_lf|]; apply ot_st; exact O.
    + destruct (negb _); [injection E as _ <-; apply ot_st; exact O|].
      destruct (Z.leb _ 0); [injection E as _ <-; apply ot_st; exact O|].
      exact (ot_trailer _ _ _ _ (ot_st _ _ _ O) E).
  - destruct (negb _); [injection E as _ <-; apply ot_refl|].
    destruct (Z.leb _ 0); [injection E as _ <-; apply ot_refl | exact (ot_trailer _ _ _ _ (ot_refl s) E)].
Qed.

Theorem body_ot : forall f s c t, rkI s -> 0 <= bw_valid (ts_bw (d_ts s)) <= 16 -> bw_out (ts_bw (d_ts s)) = [] ->
  1 <= dg_w_size (d_cfg s) -> 6 <= dg_pending_buf_size (d_cfg s) ->
  dg_w_size (d_cfg s) <= ls_windowsize (d_ls s) -> ls_strstart (d_ls s) <= ls_windowsize (d_ls s) ->
  deflate_body f s = DfRet c t -> OT s t.
Proof.
  intros f s c t Is V Q Hw Hp Hwsz Hss E. unfold deflate_body in E. cbv zeta in E.
  destruct (_ && _); [injection E as _ <-; apply ot_refl|].
  set (s0 := if (Z.eqb (d_status s) INIT_STATE) && (Z.eqb (d_wrap s) 0) then setD_status BUSY_STATE s else s) in E.
  assert (R0 : RQ2 s0 /\ OT s s0 /\ 0 <= bw_valid (ts_bw (d_ts s0)) <= 16).
  { unfold s0. destruct (_ && _);
      (split; [split; [exact Is|]; split; [split; [exact Q | exact V]|]; split; [exact Hw|]; split; [exact Hp|];
               split; [exact Hwsz | exact Hss]|]);
      (split; [first [apply ot_refl | apply ot_st; apply ot_refl] | exact V]). }
  destruct R0 as (R0 & O0 & V0).
  assert (Hh : forall h, (h = zlib_header \/ h = gzip_header) ->
            (if negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)
             then DfRet Z_OK (setD_lastflush (-1) (flush_pending (h s0)))
             else deflate_run f (flush_pending (h s0))) = DfRet c t -> OT s t).
  { intros h Hh E2.
    assert (Oh : OT s (flush_pending (h s0)))
      by (apply ot_fp; apply (ot_trans _ s0); [exact O0 | destruct Hh as [-> | ->]; apply ot_header]).
    destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts (flush_pending (h s0)))))) 0)) eqn:Ep.
    - injection E2 as _ <-. apply ot_lf. exact Oh.
    - apply negb_false_iff, Z.eqb_eq in Ep. apply zlen0_nil in Ep.
      apply (ot_trans _ _ _ Oh). apply (run_ot f _ c t); [|exact E2].
      assert (HP : (rkI s0 -> rkI (h s0)) /\ (SV s0 -> SV (h s0)) /\ d_cfg (h s0) = d_cfg s0 /\ d_ls (h s0) = d_ls s0).
      { destruct Hh as [-> | ->].
        - destruct (zlib_header_parts s0) as (_ & A & _ & _ & B & C & D). split; [exact A|]. split; [exact B|].
          split; [exact C | exact D].
        - destruct (gzip_header_parts s0) as (_ & A & _ & _ & B & C & D). split; [exact A|]. split; [exact B|].
          split; [exact C | exact D]. }
      destruct HP as (HI & HV & HC & HL). destruct R0 as (I0 & _ & W0 & P0 & Z0 & S0).
      destruct (fp_parts (h s0)) as (FL & FI & FS & FT & FV).
      destruct (flush_pending_frame (h s0)) as (_ & FC & _).
      split; [unfold rkI in *; rewrite FL, FS; exact (HI I0)|].
      split; [split; [exact Ep | exact (FV (HV V0))]|].
      rewrite FC, HC, FL, HL. split; [exact W0|]. split; [exact P0|]. split; [exact Z0 | exact S0]. }
  destruct (Z.eqb (d_status s0) INIT_STATE); [exact (Hh zlib_header (or_introl eq_refl) E)|].
  destruct (Z.eqb (d_status s0) GZIP_STATE); [exact (Hh gzip_header (or_intror eq_refl) E)|].
  exact (ot_trans _ _ _ O0 (run_ot f s0 c t R0 E)).
Qed.

Theorem call_ot : forall f t0 c t1, rkI t0 -> GW t0 -> 0 <= zs_availout (d_strm t0) ->
  deflate f t0 = DfRet c t1 -> OT t0 t1.
Proof.
  intros f t0 c t1 Is (V & Hw & Hwsz & Hp & Hss) A E. unfold SV in V. unfold deflate in E. cbv zeta in E.
  destruct (_ || _); [injection E as _ <-; apply ot_refl|].
  destruct (_ && _); [injection E as _ <-; apply ot_refl|].
  destruct (Z.eqb (zs_availout (d_strm t0)) 0); [injection E as _ <-; apply ot_refl|].
  set (s0 := setD_lastflush f t0) in E.
  destruct (negb (Z.eqb (zlen (bw_out (ts_bw (d_ts s0)))) 0)) eqn:Ep.
  - destruct (Z.eqb (zs_availout (d_strm (flush_pending s0))) 0) eqn:Ea.
    + injection E as _ <-. apply ot_lf. apply ot_fp. apply ot_lf. apply ot_refl.
    + apply Z.eqb_neq in Ea.
      apply (ot_trans _ (flush_pending s0)); [apply ot_fp; apply ot_lf; apply ot_refl|].
      destruct (fp_qe s0 V A Ea) as (Q1 & V1).
      destruct (fp_parts s0) as (FL & FI & FS & _).
      destruct (flush_pending_frame s0) as (_ & FC & _).
      apply (body_ot f (flush_pending s0) c t1); [| exact V1 | exact Q1 | rewrite FC; exact Hw
        | rewrite FC; unfold s0; cbn [d_cfg setD_lastflush]; lia | rewrite FC, FL; exact Hwsz | rewrite FL; exact Hss | exact E].
      unfold rkI in *. rewrite FL, FS. exact Is.
  - apply negb_false_iff, Z.eqb_eq in Ep. apply zlen0_nil in Ep.
    destruct (_ && _ && _); [injection E as _ <-; apply ot_lf; apply ot_refl|].
    apply (ot_trans _ s0); [apply ot_lf; apply ot_refl|].
    exact (body_ot f s0 c t1 Is V Ep Hw ltac:(unfold s0; cbn [d_cfg setD_lastflush]; lia) Hwsz Hss E).
Qed.
