(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(*                           (round B of the 1.4 top, TrArms route P,           s3): rt14 REPLACE; the proof meets
   the 1.4 HEAD arm of rt14 spec/zmodel/InflateArms (the window-size check before the wbits store).  Edits marked [14]. *)
(*                    (the iinit re-point,           s3, part C): REPLACE of live M0J/IWb15.v md5                                 ; the inflate arm over W5N (zlib windowBits 0 and 9..15, every window size); edits marked [C]. *)
(* unit-d            (M0 inflate bridge): at ivar_ref, an inflate call at windowBits 15 keeps windowBits 15, and a
   window it asks for is 32768 bytes. Only HEAD writes wbits, and only when the wbits it read is 0 (inflate.c 1.3.1);
   so at 15 it never writes. The frame is spec/zmodel/InflateWbFrame's kp with the HEAD read linked to the state, as
   pc-inflate's ZL2/Z2WbAsk.ht_HEAD links it. NEW file. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflateCall Core.ZlibSpec.zmodel.InflateWbFrame.
Local Open Scope Z_scope.

Definition Q15 (s : inflate_state) : Prop := is_wbits s = 15.

(** a gs whose read is linked to the state it reads *)
Lemma kp_gs_link : forall (P : inflate_state -> Prop) {B} (k : inflate_state -> AM B),
  (forall s, P s -> kp P (k s)) -> kp P (abind (gs (fun s => s)) k).
Proof. intros P B k Hk w Hw. unfold abind, gs. exact (Hk (w_s w) Hw w Hw). Qed.

Ltac cb15 := cbn [is_wbits iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total
  iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length
  iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
  iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk].

Ltac q15_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold Q15 in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  try unfold fixedtables; cb15; exact Hs.
Ltac q15_goal Hw := unfold Q15 in Hw |- *; try unfold fixedtables; cb15; exact Hw.

Lemma kp15_fast : kp Q15 (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply kp_amodify. intros w Hw. unfold Q15 in *.
  change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
  destruct (fast_keeps (RESTORE w)) as [K1 _]. rewrite K1.
  destruct w as [s c r]. cbn [RESTORE w_s w_c w_r]. cb15. exact Hw.
Qed.

Ltac kp15 := first [assumption | kp150]
with kp150 :=
  lazymatch goal with
  | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kp15
  | |- kp _ (abind aget _) => apply kp_aget; intros ?; kp15
  | |- kp _ (abind _ _) => apply kp_bind; [kp15 | intros ?; kp15]
  | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; kp15
  | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp15
  | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp15
  | |- kp _ (aret _) => apply kp_ret
  | |- kp _ aleave => apply kp_leave
  | |- kp _ (areturn _) => apply kp_return
  | |- kp _ (gr _) => apply kp_gr
  | |- kp _ (ur _) => apply kp_ur
  | |- kp _ (uc _) => apply kp_uc
  | |- kp _ (gs _) => apply kp_gs
  | |- kp _ (us _) => apply kp_us; q15_us
  | |- kp _ PULLBYTE => apply kp_PULLBYTE
  | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
  | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
  | |- kp _ (crc_input _) => let w := fresh "w" in let Hw := fresh "Hw" in
                             intros w Hw; destruct w; unfold crc_input; cbn [rkp w_s wset_s] in Hw |- *; q15_goal Hw
  | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
  | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => exact kp15_fast
  | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                            cbn [w_s w_c w_r] in Hw |- *;
                            repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                     lazymatch e with pair _ _ => fail | _ => destruct e end end;
                            cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | q15_goal Hw]
  | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                  set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp15
  | |- kp _ _ => progress cbv zeta; kp15
  end.

(** [14]                           (route P): at zlib 1.4 the zlib-header store sits under the window-size check's own
    state read, so that read is linked too ([kp15h]) *)
Ltac kp15h := first [assumption | kp15h0]
with kp15h0 :=
  lazymatch goal with
  | |- kp _ (abind (gs (fun s => s)) _) =>
      apply kp_gs_link; let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs;
      unfold Q15 in Hs; rewrite ?Hs; try change (15 =? 0) with false; cbv iota; kp15h
  | |- kp _ (abind _ _) => apply kp_bind; [kp15h | intros ?; kp15h]
  | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E; kp15h
  | |- _ => kp15
  end.

(** ** HEAD: the read state has wbits 15, so neither store happens *)
Lemma kp15_HEAD : kp Q15 (arm_HEAD ivar_ref).
Proof.
  unfold arm_HEAD. apply kp_gs_link. intros s0 H0. unfold Q15 in H0. rewrite H0. change (15 =? 0) with false.
  cbv iota. change (iv_16 ivar_ref) with false. cbv iota. kp15h.
Qed.

Section Arms.
  Variable fl : Z.

  Lemma kp15_lenlens_while1 : forall k, kp Q15 (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp15. Qed.
  Lemma kp15_lenlens_while2 : forall k, kp Q15 (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp15. Qed.
  Lemma kp15_codelens_body : kp Q15 codelens_body.
  Proof. unfold codelens_body. kp15. Qed.
  Lemma kp15_codelens_while : forall k, kp Q15 (codelens_while k).
  Proof. pose proof kp15_codelens_body. induction k as [|k IH]; cbn [codelens_while]; kp15. Qed.

  Lemma kp15_dispatch : kp Q15 (dispatch ivar_ref fl).
  Proof.
    pose proof (kp15_lenlens_while1 19) as W1. pose proof (kp15_lenlens_while2 19) as W2.
    pose proof (kp15_codelens_while 321) as W3. pose proof kp15_HEAD as WH.
    unfold dispatch. apply kp_gs_id; intros s.
    repeat (apply kp_ifd; intros _).
    all: first [exact WH | idtac].
    all: unfold arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp15.
  Qed.
End Arms.

Lemma inf_loop_15 : forall fl w, Q15 (w_s w) -> Q15 (w_s (snd (inf_loop ivar_ref fl w))).
Proof.
  intros fl w Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => Q15 (w_s w)) (fun p => Q15 (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp15_dispatch fl a Ha) as X.
  destruct (dispatch ivar_ref fl a) as [u a'|a'|rc a']; exact X.
Qed.

(** the size a leave asks for is 2^wbits of the state it leaves with *)
Lemma leave_ask_size : forall fl w n, snd (inf_leave_p None fl w) = Some n -> n = mul32 (shl32 1 (is_wbits (w_s w))) 1.
Proof.
  intros fl [ws wc wr] n H. unfold inf_leave_p in H. cbv zeta in H. cbn [RESTORE w_s w_c w_r] in H |- *.
  set (s := iset_bits (iset_hold ws (ir_hold wr)) (ir_bits wr)) in H.
  assert (Es : is_wbits s = is_wbits ws) by (unfold s; cb15; reflexivity).
  clearbody s.
  match type of H with context [leave_need ?a ?b ?c ?d] => destruct (leave_need a b c d) end; [| discriminate H].
  destruct (is_window_blk s); [discriminate H|].
  cbn [snd] in H. injection H as <-. rewrite Es. reflexivity.
Qed.

(** ** the call: at windowBits 15, an ask is for 32768 bytes, and windowBits stays 15 *)
Theorem ask15 : forall s zc fl n, is_wbits s = 15 -> snd (inflate_p ivar_ref None s zc fl) = Some n -> n = 32768.
Proof.
  intros s zc fl n Hs H. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p in H. rewrite Hc in H. discriminate H.
  - rewrite (inflate_p_entry ivar_ref None s zc fl Hc) in H.
    assert (E0 : Q15 (w_s (wentry (sent s) (icall_of_zcall zc)))).
    { unfold Q15, wentry, LOAD, sent. cbn [w_s wset_r]. destruct (is_mode s =? TYPE); cb15; exact Hs. }
    pose proof (inf_loop_15 fl _ E0) as X.
    destruct (inf_loop ivar_ref fl _) as [[|rc] w']; cbn [snd] in X, H; [| discriminate H].
    rewrite (leave_ask_size fl w' n H). unfold Q15 in X. rewrite X. reflexivity.
Qed.

Theorem inflate_p_15 : forall ans s zc fl, is_wbits s = 15 -> is_wbits (fst (fst (inflate_p ivar_ref ans s zc fl))) = 15.
Proof.
  intros ans s zc fl Hs. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst]. exact Hs.
  - rewrite (inflate_p_entry ivar_ref ans s zc fl Hc).
    assert (E0 : Q15 (w_s (wentry (sent s) (icall_of_zcall zc)))).
    { unfold Q15, wentry, LOAD, sent. cbn [w_s wset_r]. destruct (is_mode s =? TYPE); cb15; exact Hs. }
    pose proof (inf_loop_15 fl _ E0) as X.
    destruct (inf_loop ivar_ref fl _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
    + destruct (leave_keeps ans fl s' c' r') as [_ K2]. rewrite K2. exact X.
    + exact X.
Qed.

(** [C] at any windowBits: the size a call asks for is 2^wbits (as mul32 (shl32 1 _) 1) of the state the call ends in,
    whatever the grant (the leave keeps wbits) *)
Theorem ask_n_wbits : forall ans s zc fl n, snd (inflate_p ivar_ref None s zc fl) = Some n ->
  n = mul32 (shl32 1 (is_wbits (fst (fst (inflate_p ivar_ref ans s zc fl))))) 1.
Proof.
  intros ans s zc fl n H. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p in H. rewrite Hc in H. discriminate H.
  - rewrite (inflate_p_entry ivar_ref None s zc fl Hc) in H. rewrite (inflate_p_entry ivar_ref ans s zc fl Hc).
    destruct (inf_loop ivar_ref fl _) as [[|rc] [s' c' r']]; cbn [snd] in H; [| discriminate H].
    rewrite (leave_ask_size fl (mkW s' c' r') n H). cbn [w_s].
    destruct (leave_keeps ans fl s' c' r') as [_ K2]. rewrite K2. reflexivity.
Qed.

(* LIA_LEAK firewall, as InflateWbFrame *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
