(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                    (HNE-2, both builds; image-free): one inflate call at ANY variant keeps the stream's wrap and never
   enters SYNC. gzio's srepS_at holds the exact twin at wrap 6 and mode <> SYNC (          's D4 core), so the post
   needs both of the twin after the call. InflateWbFrame.inflate_p_wb gives wrap with wbits <= 15 at iv_16 only (and
   wbits <= 15 is false at ivar_ref: its zlib branch stores len up to 23 before the size check); here the predicate is
   wrap and mode alone, so no arm needs iv_16. InflateWbFrame's kp pattern; the leave by InflateCarInflate's F5 facts
   (wrap and mode kept) and its MEM exit. NEW. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflateWbFrame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZlibSpec.zmodel.InflateLxsFrame
  Core.ZlibSpec.zmodel.InflateCarInflate.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZlibSpec.zmodel.InflateLeave.
Local Open Scope Z_scope.

Section Wn.
  Variable W : Z.
  Definition WNS (s : inflate_state) : Prop := is_wrap s = W /\ is_mode s <> SYNC.

  Lemma kp_crc_input_wn : forall n, kp WNS (crc_input n). Proof. intros n [s c r] H. exact H. Qed.

  Lemma kp_fast_wn : kp WNS (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof.
    apply kp_amodify. intros w [Hw Hm]. unfold WNS.
    change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
    destruct (InflateLxsFrame.fast_fields (RESTORE w)) as (K1 & _).
    pose proof (InflateLxsFrame.fast_mode_lx (RESTORE w)) as KM.
    rewrite K1. destruct w as [s c r]. split; [exact Hw|].
    destruct KM as [E|[E|E]]; rewrite E; [exact Hm| unfold TYPE, SYNC; lia| unfold BAD, SYNC; lia].
  Qed.
End Wn.

Ltac mconstW := unfold HEAD, FLAGS, TIME, OS, EXLEN, EXTRA, NAME, COMMENT, HCRC, DICTID, DICT, TYPE, TYPEDO, STORED, COPY_,
  COPY, TABLE, LENLENS, CODELENS, LEN_, LEN, LENEXT, DIST, DISTEXT, MATCH, LIT, CHECK, LENGTH, DONE, BAD, MEM, SYNC in *.

(* InflateWbFrame's cbw with is_mode added in the SAME pass (a setter is unfolded only where a projection reduces it) *)
Ltac cbwn := cbn [is_mode is_wbits is_wrap iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check
  iset_total iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits
  iset_length iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen
  iset_ndist iset_have iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk] in *.

(* an `us f` step: f writes no wrap, and any mode it writes is a constant other than SYNC *)
Ltac wn_close Hw Hm :=
  split; [exact Hw| first [exact Hm | (repeat match goal with |- context [if ?b then _ else _] => destruct b end;
                                      mconstW; lia)]].
Ltac wn_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold WNS in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  cbwn; let Hw := fresh "Hw" in let Hm := fresh "Hm" in destruct Hs as [Hw Hm]; wn_close Hw Hm.

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.
  Variable W : Z.

  Ltac kp_t := first [assumption | kp_t0]
  with kp_t0 :=
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kp_t
    | |- kp _ (abind aget _) => apply kp_aget; intros ?; kp_t
    | |- kp _ (abind _ _) => apply kp_bind; [kp_t| intros ?; kp_t]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; kp_t
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp_t
    | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp_t
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (areturn _) => apply kp_return
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp _ (us _) => apply kp_us; wn_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp _ (crc_input _) => apply kp_crc_input_wn
    | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast_wn
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | wn_us_goal Hw]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp_t
    | |- kp _ _ => progress cbv zeta; kp_t
    end
  with wn_us_goal Hw := unfold WNS in Hw |- *; cbwn; let Hw1 := fresh "Hw" in let Hm1 := fresh "Hm" in
    destruct Hw as [Hw1 Hm1]; wn_close Hw1 Hm1.

  Lemma kp_lenlens_while1_wn : forall k, kp (WNS W) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp_t. Qed.
  Lemma kp_lenlens_while2_wn : forall k, kp (WNS W) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp_t. Qed.
  Lemma kp_codelens_body_wn : kp (WNS W) codelens_body.
  Proof.
    unfold codelens_body. apply kp_gs_id; intros s. apply kp_bind; [kp_t| intros here]. apply kp_ifd; intros E.
    - kp_t.
    - apply kp_bind; [| intros lc].
      + kp_t.
      + kp_t.
  Qed.
  Lemma kp_codelens_while_wn : forall k, kp (WNS W) (codelens_while k).
  Proof. pose proof kp_codelens_body_wn. induction k as [|k IH]; cbn [codelens_while]; kp_t. Qed.

  Lemma kp_dispatch_wn : kp (WNS W) (dispatch iv flush).
  Proof.
    pose proof (kp_lenlens_while1_wn 19) as W1. pose proof (kp_lenlens_while2_wn 19) as W2.
    pose proof (kp_codelens_while_wn 321) as W3.
    unfold dispatch. apply kp_gs_id; intros s. cbv zeta.
    repeat (apply kp_ifd; intros _).
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp_t.
  Qed.
End Arms.

Lemma inf_loop_wn : forall iv flush W w, WNS W (w_s w) -> WNS W (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush W w Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => WNS W (w_s w)) (fun p => WNS W (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp_dispatch_wn iv flush W a Ha) as X.
  destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
Qed.

(** the leave: the tail / window update / write-back keep wrap and the mode (F5); the MEM exit writes MEM *)
Lemma leave_wn : forall W ans flush s c r, WNS W s -> WNS W (fst (fst (inf_leave_p ans flush (mkW s c r)))).
Proof.
  intros W ans flush s c r [Hw Hm].
  unfold inf_leave_p. rewrite RESTORE_eq. cbn [w_s w_c w_r].
  pose proof (InflateCarInflate.f5_hb s (ir_hold r) (ir_bits r)) as F0.
  set (sR := iset_bits (iset_hold s (ir_hold r)) (ir_bits r)) in *. clearbody sR.
  destruct F0 as (G1 & _ & _ & _ & G5).
  assert (K : forall t, InflateLxsFrame.F5 sR t -> WNS W t).
  { intros t (E1 & _ & _ & _ & E5). split; congruence. }
  destruct (leave_need flush sR (cRest c r) r); [destruct (is_window_blk sR); [| destruct ans as [[b g]|]] |]; cbn [fst].
  - apply K. eapply InflateLxsFrame.f5_trans; [apply InflateCarInflate.f5_core| apply InflateCarInflate.f5_tail].
  - apply K. eapply InflateLxsFrame.f5_trans;
      [apply InflateCarInflate.f5_fresh| eapply InflateLxsFrame.f5_trans; [apply InflateCarInflate.f5_core| apply InflateCarInflate.f5_tail]].
  - unfold WNS. cbwn. split; [congruence| unfold MEM, SYNC; lia].
  - apply K. apply InflateCarInflate.f5_tail.
Qed.

Theorem inflate_p_wn : forall iv ans s zc flush, is_mode s <> SYNC ->
  let s' := fst (fst (inflate_p iv ans s zc flush)) in is_wrap s' = is_wrap s /\ is_mode s' <> SYNC.
Proof.
  intros iv ans s zc flush Hm. cbv zeta. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst]. split; [reflexivity| exact Hm].
  - rewrite (inflate_p_entry iv ans s zc flush Hc).
    assert (E0 : WNS (is_wrap s) (w_s (wentry (sent s) (icall_of_zcall zc)))).
    { unfold WNS, sent. unfold wentry, LOAD. cbn [w_s wset_r wset_s].
      destruct (is_mode s =? TYPE); cbwn; split; [reflexivity| unfold TYPEDO, SYNC; lia| reflexivity| exact Hm]. }
    pose proof (inf_loop_wn iv flush (is_wrap s) _ E0) as X.
    destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
    + exact (leave_wn _ ans flush s' c' r' X).
    + exact X.
Qed.
