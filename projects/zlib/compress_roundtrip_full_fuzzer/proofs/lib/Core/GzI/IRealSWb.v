(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzI.IRealSWb — at ivar_ref, an inflate call at wbits 15 keeps wbits 15 and never writes wrap; its window ask is
      32768 (         ,           ; the inflate-facts layer at IRealS,        's split       , F1's frame and F6)

    spec/zmodel/InflateWbFrame's proof at a variant WITHOUT the header check first (iv_16 = false, so ivar_ref). Only
    HEAD writes wbits (InflateArms' arm_HEAD), and only when the state it read at its start has wbits 0. So a state
    with wbits 15 keeps it. The step invariant is [WB15 W], and the reads of the state ([gs (fun s => s)], [aget]) keep
    the invariant of the state they read ([kp_gs_idL] / [kp_agetL]). The rest is InflateWbFrame's text. NEW. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflateWbFrame.
Local Open Scope Z_scope.

(** the step invariant: wbits 15 and wrap fixed *)
Definition WB15 (W : Z) (s : inflate_state) : Prop := is_wbits s = 15 /\ is_wrap s = W.

(** reads of the state keep the invariant's link to the state read *)
Lemma kp_gs_idL : forall (P : inflate_state -> Prop) {B} (k : inflate_state -> AM B),
  (forall s, P s -> kp P (k s)) -> kp P (abind (gs (fun s => s)) k).
Proof. intros P B k Hk w H. unfold abind, gs. exact (Hk (w_s w) H w H). Qed.
Lemma kp_agetL : forall (P : inflate_state -> Prop) {B} (k : iw -> AM B),
  (forall w, P (w_s w) -> kp P (k w)) -> kp P (abind aget k).
Proof. intros P B k Hk w H. unfold abind, aget. exact (Hk w H w H). Qed.

Section Wb15.
  Variable W : Z.
  Lemma kp15_crc_input : forall n, kp (WB15 W) (crc_input n). Proof. intros n [s c r] H. exact H. Qed.
  Lemma kp15_fast : kp (WB15 W) (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof.
    apply kp_amodify. intros w [Hb Hw]. unfold WB15.
    change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
    destruct (fast_keeps (RESTORE w)) as [K1 K2]. rewrite K1, K2.
    destruct w as [s c r]. split; [exact Hb| exact Hw].
  Qed.
End Wb15.

(* an `us f` step: f writes neither wrap nor wbits, or the branch it sits in is dead *)
Ltac wb15_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold WB15 in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  cbw; destruct Hs as [Hb Hw]; split; first [exact Hb | exact Hw | (bool_facts; lia)].

(* a dead branch: HEAD's `if is_wbits s =? 0` at a state read with wbits 15 *)
Ltac wb15_dead E :=
  match type of E with
  | (is_wbits ?s =? 0) = true =>
      exfalso; apply Z.eqb_eq in E;
      repeat match goal with H : WB15 _ s |- _ => destruct H end; lia
  end.

Section Arms15.
  Variable iv : ivariant.
  Variable flush : Z.
  Hypothesis H16 : iv_16 iv = false.
  Variable W : Z.

  Ltac kp_t := first [assumption | kp_t0]
  with kp_t0 :=
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_idL; intros ? ?; kp_t
    | |- kp _ (abind aget _) => apply kp_agetL; intros ? ?; kp_t
    | |- kp _ (abind _ _) => apply kp_bind; [kp_t| intros ?; kp_t]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E;
                                       first [rewrite H16 in E; discriminate E | wb15_dead E | kp_t]
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp_t
    | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp_t
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (areturn _) => apply kp_return
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp _ (us _) => apply kp_us; wb15_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp _ (crc_input _) => apply kp15_crc_input
    | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp15_fast
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | wb15_us_goal Hw]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp_t
    | |- kp _ _ => progress cbv zeta; kp_t
    end
  with wb15_us_goal Hw := unfold WB15 in Hw |- *; cbw; destruct Hw as [Hb Hw']; split; first [exact Hb | exact Hw'].

  Lemma kp15_lenlens_while1 : forall k, kp (WB15 W) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp_t. Qed.
  Lemma kp15_lenlens_while2 : forall k, kp (WB15 W) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp_t. Qed.
  Lemma kp15_codelens_body : kp (WB15 W) codelens_body.
  Proof. unfold codelens_body. kp_t. Qed.
  Lemma kp15_codelens_while : forall k, kp (WB15 W) (codelens_while k).
  Proof. pose proof kp15_codelens_body. induction k as [|k IH]; cbn [codelens_while]; kp_t. Qed.

  Lemma kp15_dispatch : kp (WB15 W) (dispatch iv flush).
  Proof using iv flush H16 W.
    pose proof (kp15_lenlens_while1 19) as W1. pose proof (kp15_lenlens_while2 19) as W2.
    pose proof (kp15_codelens_while 321) as W3.
    unfold dispatch. apply kp_gs_idL; intros s Hs0. cbv zeta.
    repeat (apply kp_ifd; intros _).
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp_t.
  Qed.
End Arms15.

Section Call15.
  Variable iv : ivariant.
  Hypothesis H16 : iv_16 iv = false.

  Lemma inf_loop_wb15 : forall flush W w, WB15 W (w_s w) -> WB15 W (w_s (snd (inf_loop iv flush w))).
  Proof using iv H16.
    intros flush W w Hw. unfold inf_loop.
    apply (iterZ_inv (fun w => WB15 W (w_s w)) (fun p => WB15 W (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
    intros a Ha. pose proof (kp15_dispatch iv flush H16 W a Ha) as X.
    destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
  Qed.

  (** the loop's entry state keeps wbits and wrap *)
  Lemma wb15_entry : forall s zc, is_wbits s = 15 -> WB15 (is_wrap s) (w_s (wentry (sent s) (icall_of_zcall zc))).
  Proof.
    intros s zc Hb. unfold WB15, sent. cbn [w_s wentry]. unfold wentry, LOAD. cbn [w_s wset_r wset_s].
    destruct (is_mode s =? TYPE); split; first [exact Hb| reflexivity].
  Qed.

  Theorem inflate_p_wb15 : forall ans s zc flush, is_wbits s = 15 ->
    is_wbits (fst (fst (inflate_p iv ans s zc flush))) = 15 /\ is_wrap (fst (fst (inflate_p iv ans s zc flush))) = is_wrap s.
  Proof using iv H16.
    intros ans s zc flush Hb. destruct (inflateStateCheck s) eqn:Hc.
    - unfold inflate_p. rewrite Hc. cbn [fst]. split; [exact Hb| reflexivity].
    - rewrite (inflate_p_entry iv ans s zc flush Hc).
      pose proof (inf_loop_wb15 flush (is_wrap s) _ (wb15_entry s zc Hb)) as X.
      destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
      + destruct (leave_keeps ans flush s' c' r') as [K1 K2]. destruct X as [Xb Xw].
        split; [rewrite K2; exact Xb| rewrite K1; exact Xw].
      + exact X.
  Qed.

  (** F6: the window ask of a wbits-15 state is 1 << 15 *)
  Lemma leave_ask : forall ans flush w n, snd (inf_leave_p ans flush w) = Some n ->
    n = mul32 (shl32 1 (is_wbits (w_s w))) 1.
  Proof.
    intros ans flush [s c r] n E. unfold inf_leave_p in E. cbv zeta in E. unfold RESTORE in E. cbn [w_s w_c w_r] in E.
    match type of E with context [if leave_need ?a ?b ?c ?d then _ else _] => destruct (leave_need a b c d) end.
    - match type of E with context [match is_window_blk ?x with Some _ => _ | None => _ end] =>
        destruct (is_window_blk x) end.
      + cbn [snd] in E. discriminate E.
      + cbn [snd] in E. injection E as <-. reflexivity.
    - cbn [snd] in E. discriminate E.
  Qed.

  Theorem inflate_p_ask15 : forall ans s zc flush n, is_wbits s = 15 ->
    snd (inflate_p iv ans s zc flush) = Some n -> n = 32768.
  Proof using iv H16.
    intros ans s zc flush n Hb E. destruct (inflateStateCheck s) eqn:Hc.
    - unfold inflate_p in E. rewrite Hc in E. discriminate E.
    - rewrite (inflate_p_entry iv ans s zc flush Hc) in E.
      pose proof (inf_loop_wb15 flush (is_wrap s) _ (wb15_entry s zc Hb)) as X.
      destruct (inf_loop iv flush _) as [[|rc] w']; cbn [snd] in X, E.
      + rewrite (leave_ask ans flush w' n E). destruct X as [Xb _]. rewrite Xb. reflexivity.
      + discriminate E.
  Qed.
End Call15.
(* LIA_LEAK firewall, as InflateWbFrame's last line: every loader of this file gets back the value the arms run with *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
