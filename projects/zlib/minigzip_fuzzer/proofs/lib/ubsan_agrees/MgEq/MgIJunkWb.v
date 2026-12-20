(** * MgEq.MgIJunkWb — one inflate call keeps wbits >= 8, at any variant (       , 2026-11-03; for MgEq/MgIJunk's
      WB8_P / WB8_D, note ijunk-i4-price-2258)

    pc-inflate's spec/zmodel/InflateWbFrame proves [inflate_p_wb] (wbits <= 15, wrap kept) at a variant with the header
    check first ([iv_16]).  Here the same walk at the predicate [WB8 s := 8 <= wbits s], with no [iv_16] premise: HEAD
    writes wbits only with the zlib header's window size (BITS(4) + 8) or the gzip header's 15, so 8 <= wbits holds
    after every step at either variant.  The [kp] rules are InflateWbFrame's (generic in the predicate); the arm walk
    [kp8_t] is its [kp_t] with [WB8] and without the [iv_16] cut.
    - [inflate_p_wb8], [inflate_den_wb8] (IRealS's denied window: the same loop, then lv_preI and mode MEM).
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate HarnessFacts InflatePHead InflateCall InflateWbFrame.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
Local Open Scope Z_scope.

Definition WB8 (s : inflate_state) : Prop := 8 <= is_wbits s.

Lemma kp8_crc_input : forall n, kp WB8 (crc_input n). Proof. intros n [s c r] H. exact H. Qed.

Lemma kp8_fast : kp WB8 (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply kp_amodify. intros w Hb. unfold WB8 in *.
  change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
  destruct (fast_keeps (RESTORE w)) as [K1 _]. rewrite K1. destruct w as [s c r]. exact Hb.
Qed.

(** A BITS read gives a non-negative value (HEAD's window size BITS(4) + 8 is then >= 8). *)
Lemma kp_bits_bind : forall (P : inflate_state -> Prop) {B} n (k : Z -> AM B),
  (forall v, 0 <= v -> kp P (k v)) -> kp P (abind (BITS n) k).
Proof.
  intros P B n k H w Hw. unfold abind, BITS, gr. cbv beta iota.
  apply H; [| exact Hw]. unfold BITSv, wrap32. apply Z.land_nonneg. left.
  apply Z.land_nonneg. right. lia.
Qed.

Ltac wb8_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold WB8 in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  cbw; first [exact Hs | (bool_facts; lia) | (match goal with |- ?G => idtac "WB8US" G end; fail)].

Section Arms8.
  Variable iv : ivariant.
  Variable flush : Z.

  Ltac kp8_t := first [assumption | kp8_t0]
  with kp8_t0 :=
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kp8_t
    | |- kp _ (abind aget _) => apply kp_aget; intros ?; kp8_t
    | |- kp _ (abind (BITS _) _) => apply kp_bits_bind; let v := fresh "v" in let Hv := fresh "Hv" in intros v Hv; kp8_t
    | |- kp _ (abind _ _) => apply kp_bind; [kp8_t| intros ?; kp8_t]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; intros ?; kp8_t
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp8_t
    | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp8_t
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (areturn _) => apply kp_return
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp _ (us _) => apply kp_us; wb8_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp _ (crc_input _) => apply kp8_crc_input
    | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp8_fast
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | wb8_goal Hw]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp8_t
    | |- kp _ _ => progress cbv zeta; kp8_t
    end
  with wb8_goal Hw := unfold WB8 in Hw |- *; cbw; first [exact Hw | (bool_facts; lia)].

  Lemma kp8_lenlens_while1 : forall k, kp WB8 (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp8_t. Qed.
  Lemma kp8_lenlens_while2 : forall k, kp WB8 (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp8_t. Qed.
  Lemma kp8_codelens_body : kp WB8 codelens_body.
  Proof. unfold codelens_body. kp8_t. Qed.
  Lemma kp8_codelens_while : forall k, kp WB8 (codelens_while k).
  Proof. pose proof kp8_codelens_body. induction k as [|k IH]; cbn [codelens_while]; kp8_t. Qed.

  Lemma kp8_dispatch : kp WB8 (dispatch iv flush).
  Proof.
    pose proof (kp8_lenlens_while1 19) as W1. pose proof (kp8_lenlens_while2 19) as W2.
    pose proof (kp8_codelens_while 321) as W3.
    unfold dispatch. apply kp_gs_id; intros s. cbv zeta.
    repeat (apply kp_ifd; intros _).
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp8_t.
  Qed.
End Arms8.

Lemma inf_loop_wb8 : forall iv flush w, WB8 (w_s w) -> WB8 (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => WB8 (w_s w)) (fun p => WB8 (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp8_dispatch iv flush a Ha) as X.
  destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
Qed.

Theorem inflate_p_wb8 : forall iv ans s zc flush, 8 <= is_wbits s ->
  8 <= is_wbits (fst (fst (inflate_p iv ans s zc flush))).
Proof.
  intros iv ans s zc flush Hb. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst]. exact Hb.
  - rewrite (inflate_p_entry iv ans s zc flush Hc).
    assert (E0 : WB8 (w_s (wentry (sent s) (icall_of_zcall zc)))).
    { unfold WB8, sent. cbn [w_s wentry]. unfold wentry, LOAD. cbn [w_s wset_r wset_s].
      destruct (is_mode s =? TYPE); exact Hb. }
    pose proof (inf_loop_wb8 iv flush _ E0) as X.
    destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
    + destruct (leave_keeps ans flush s' c' r') as [_ K2]. rewrite K2. exact X.
    + exact X.
Qed.

Theorem inflate_den_wb8 : forall iv s zc flush, 8 <= is_wbits s -> 8 <= is_wbits (fst (inflate_den iv s zc flush)).
Proof.
  intros iv s zc flush Hb. unfold inflate_den. destruct (inflateStateCheck s); [exact Hb|]. cbv zeta.
  match goal with |- context [inf_loop iv flush ?w0] => assert (E0 : WB8 (w_s w0)) end.
  { unfold WB8, LOAD. cbn [w_s wset_r wset_s]. destruct (is_mode s =? TYPE); exact Hb. }
  pose proof (inf_loop_wb8 iv flush _ E0) as X.
  destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
  - unfold lv_preI. cbv zeta. cbn [w_s RESTORE].
    match goal with |- context [if ?b then _ else _] => destruct b end; cbn; exact X.
  - exact X.
Qed.
