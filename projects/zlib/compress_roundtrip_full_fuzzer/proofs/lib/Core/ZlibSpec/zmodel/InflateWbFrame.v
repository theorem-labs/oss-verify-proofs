(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* pc-inflate            (the carrier's ARM 20, car_inflate): at a variant with the header check first (iv_16), one
   inflate call keeps wbits <= 15 and never writes wrap. Only HEAD writes wbits: the zlib header's window size after its
   15 check, the gzip header's 15; no arm writes wrap. Proved as a state invariant of every step (kp, the pattern of
   InflatePHead's hob), then of the loop and of the leave. *)
From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog
  ubsan_halts.ZlibSpec.zmodel.ZIface ubsan_halts.ZlibSpec.zmodel.InflateState ubsan_halts.ZlibSpec.zmodel.InflateFast
  ubsan_halts.ZlibSpec.zmodel.InflateArms ubsan_halts.ZlibSpec.zmodel.Inflate ubsan_halts.ZlibSpec.zmodel.HarnessFacts
  Core.ZlibSpec.zmodel.InflatePHead Core.ZlibSpec.zmodel.InflateCall.
Local Open Scope Z_scope.

Definition rkp {A} (P : inflate_state -> Prop) (r : ares A) : Prop :=
  match r with ARun _ w => P (w_s w) | ALeave w => P (w_s w) | ARet _ w => P (w_s w) end.
(** an action that keeps the state predicate P *)
Definition kp {A} (P : inflate_state -> Prop) (m : AM A) : Prop := forall w, P (w_s w) -> rkp P (m w).

Section Kp.
  Variable P : inflate_state -> Prop.

  Lemma kp_ret : forall {A} (a : A), kp P (aret a). Proof. intros A a w H. exact H. Qed.
  Lemma kp_leave : forall {A}, kp P (@aleave A). Proof. intros A w H. exact H. Qed.
  Lemma kp_return : forall {A} rc, kp P (@areturn A rc). Proof. intros A rc w H. exact H. Qed.
  Lemma kp_bind : forall {A B} (m : AM A) (k : A -> AM B), kp P m -> (forall a, kp P (k a)) -> kp P (abind m k).
  Proof.
    intros A B m k Hm Hk w H. unfold abind. pose proof (Hm w H) as X.
    destruct (m w) as [a w'|w'|rc w']; cbn [rkp] in X |- *; [apply Hk; exact X| exact X| exact X].
  Qed.
  Lemma kp_ifd : forall {A} (b : bool) (m1 m2 : AM A), (b = true -> kp P m1) -> (b = false -> kp P m2) ->
    kp P (if b then m1 else m2).
  Proof. intros A [|] m1 m2 H1 H2; [apply H1| apply H2]; reflexivity. Qed.
  Lemma kp_gs : forall {A} (f : inflate_state -> A), kp P (gs f). Proof. intros A f w H. exact H. Qed.
  Lemma kp_gs_id : forall {B} (k : inflate_state -> AM B), (forall s, kp P (k s)) -> kp P (abind (gs (fun s => s)) k).
  Proof. intros B k Hk w H. unfold abind, gs. apply Hk. exact H. Qed.
  Lemma kp_gr : forall {A} (f : iregs -> A), kp P (gr f). Proof. intros A f w H. exact H. Qed.
  Lemma kp_ur : forall f, kp P (ur f). Proof. intros f [s c r] H. exact H. Qed.
  Lemma kp_uc : forall f, kp P (uc f). Proof. intros f [s c r] H. exact H. Qed.
  Lemma kp_us : forall f, (forall s, P s -> P (f s)) -> kp P (us f).
  Proof. intros f Hf [s c r] H. exact (Hf s H). Qed.
  Lemma kp_aget : forall {B} (k : iw -> AM B), (forall w, kp P (k w)) -> kp P (abind aget k).
  Proof. intros B k Hk w H. unfold abind, aget. apply Hk. exact H. Qed.
  Lemma kp_amodify : forall f, (forall w, P (w_s w) -> P (w_s (f w))) -> kp P (amodify f).
  Proof. intros f Hf w H. exact (Hf w H). Qed.
  Lemma kp_PULLBYTE : kp P PULLBYTE.
  Proof. intros [s c r] H. unfold PULLBYTE. cbn [w_r w_c]. destruct (ir_have r =? 0); exact H. Qed.
  Lemma kp_NEEDBITS_k : forall k n, kp P (NEEDBITS_k k n).
  Proof.
    induction k as [|k IH]; intros n; cbn [NEEDBITS_k]; [apply kp_ret|].
    apply kp_bind; [apply kp_gr| intros b; apply kp_ifd; intros _; [apply kp_bind; [apply kp_PULLBYTE| intros _; apply IH]| apply kp_ret]].
  Qed.
  Lemma kp_DECODE_k : forall k p idx need, kp P (DECODE_k k p idx need).
  Proof.
    induction k as [|k IH]; intros p idx need; cbn [DECODE_k].
    - apply kp_bind; [apply kp_gr| intros hd; apply kp_gs].
    - apply kp_bind; [apply kp_gr| intros hd]. apply kp_bind; [apply kp_gr| intros b].
      apply kp_bind; [apply kp_gs| intros here].
      apply kp_ifd; intros _; [apply kp_ret| apply kp_bind; [apply kp_PULLBYTE| intros _; apply IH]].
  Qed.
End Kp.

(** the predicate: wbits <= 15 and wrap fixed *)
Section Wb.
  Variable W : Z.
  Definition WBS (s : inflate_state) : Prop := is_wbits s <= 15 /\ is_wrap s = W.

  Lemma kp_crc_input : forall n, kp WBS (crc_input n). Proof. intros n [s c r] H. exact H. Qed.

  Lemma fast_keeps : forall w, is_wbits (w_s (inflate_fast w)) = is_wbits (w_s w) /\ is_wrap (w_s (inflate_fast w)) = is_wrap (w_s w).
  Proof.
    intros [s c r]. unfold inflate_fast. cbv zeta. cbn [w_s w_c w_r].
    destruct (iterZ _ _ _ _) as [f [[mode [msg|]]|]]; split; reflexivity.
  Qed.
  Lemma kp_fast : kp WBS (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
  Proof.
    apply kp_amodify. intros w [Hb Hw]. unfold WBS.
    change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
    destruct (fast_keeps (RESTORE w)) as [K1 K2]. rewrite K1, K2.
    destruct w as [s c r]. split; [exact Hb| exact Hw].
  Qed.
End Wb.

Ltac bool_facts := repeat match goal with
  | H : (_ || _) = false |- _ => apply Bool.orb_false_iff in H as [? ?]
  | H : (_ && _) = true |- _ => apply Bool.andb_true_iff in H as [? ?]
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : negb _ = true |- _ => apply Bool.negb_true_iff in H
  | H : negb _ = false |- _ => apply Bool.negb_false_iff in H
  end.

Ltac cbw := cbn [is_wbits is_wrap iset_mode iset_last iset_wrap iset_havedict iset_flags iset_dmax iset_check iset_total
  iset_head iset_wbits iset_wsize iset_whave iset_wnext iset_window iset_window_blk iset_hold iset_bits iset_length
  iset_offset iset_extra iset_lencode iset_distcode iset_lenbits iset_distbits iset_ncode iset_nlen iset_ndist iset_have
  iset_next iset_lens iset_work iset_codes iset_sane iset_back iset_was iset_self_blk].

(* an `us f` step: f writes neither wrap nor (beyond HEAD's checked value) wbits *)
Ltac wb_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold WBS in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  cbw; destruct Hs as [Hb Hw]; split; first [exact Hb | exact Hw | (bool_facts; lia)].

Section Arms.
  Variable iv : ivariant.
  Variable flush : Z.
  Hypothesis H16 : iv_16 iv = true.
  Variable W : Z.

  Ltac kp_t := first [assumption | kp_t0]
  with kp_t0 :=
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp_gs_id; intros ?; kp_t
    | |- kp _ (abind aget _) => apply kp_aget; intros ?; kp_t
    | |- kp _ (abind _ _) => apply kp_bind; [kp_t| intros ?; kp_t]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E;
                                       first [rewrite H16 in E; discriminate E | kp_t]
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp_t
    | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp_t
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (areturn _) => apply kp_return
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp _ (us _) => apply kp_us; wb_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp _ (crc_input _) => apply kp_crc_input
    | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp_fast
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | wb_us_goal Hw]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp_t
    | |- kp _ _ => progress cbv zeta; kp_t
    end
  with wb_us_goal Hw := unfold WBS in Hw |- *; cbw; destruct Hw as [Hb Hw']; split; first [exact Hb | exact Hw'].

  Lemma kp_lenlens_while1 : forall k, kp (WBS W) (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp_t. Qed.
  Lemma kp_lenlens_while2 : forall k, kp (WBS W) (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp_t. Qed.
  Lemma kp_codelens_body : kp (WBS W) codelens_body.
  Proof. unfold codelens_body. kp_t. Qed.
  Lemma kp_codelens_while : forall k, kp (WBS W) (codelens_while k).
  Proof. pose proof kp_codelens_body. induction k as [|k IH]; cbn [codelens_while]; kp_t. Qed.

  Lemma kp_dispatch : kp (WBS W) (dispatch iv flush).
  Proof using iv flush H16 W.
    pose proof (kp_lenlens_while1 19) as W1. pose proof (kp_lenlens_while2 19) as W2.
    pose proof (kp_codelens_while 321) as W3.
    unfold dispatch. apply kp_gs_id; intros s. cbv zeta.
    repeat (apply kp_ifd; intros _).
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp_t.
  Qed.
End Arms.


(** ** the loop, the leave, the call *)
Lemma iterK_nat_inv : forall {A B} (P : A -> Prop) (Q : B -> Prop) n (f : A -> A + B) a,
  (forall a, P a -> match f a with inl x => P x | inr b => Q b end) -> P a ->
  match iterK_nat n f a with inl x => P x | inr b => Q b end.
Proof.
  intros A B P Q n. induction n as [|n IH]; intros f a H Ha; cbn [iterK_nat]; [exact Ha|].
  pose proof (H a Ha) as X. destruct (f a); [apply IH; assumption| exact X].
Qed.
Lemma iterZ_inv : forall {A B} (P : A -> Prop) (Q : B -> Prop) n (f : A -> A + B) (d : A -> B) a,
  (forall a, P a -> match f a with inl x => P x | inr b => Q b end) -> (forall a, P a -> Q (d a)) -> P a ->
  Q (iterZ n f d a).
Proof.
  intros A B P Q n f d a H Hd Ha. rewrite iterZ_nat.
  pose proof (iterK_nat_inv P Q (Z.to_nat n) f a H Ha) as X.
  destruct (iterK_nat _ f a); [apply Hd; exact X| exact X].
Qed.

Section Call.
  Variable iv : ivariant.
  Hypothesis H16 : iv_16 iv = true.

  Lemma inf_loop_wb : forall flush W w, WBS W (w_s w) -> WBS W (w_s (snd (inf_loop iv flush w))).
  Proof.
    intros flush W w Hw. unfold inf_loop.
    apply (iterZ_inv (fun w => WBS W (w_s w)) (fun p => WBS W (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
    intros a Ha. pose proof (kp_dispatch iv flush H16 W a Ha) as X.
    destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
  Qed.

  Theorem inflate_p_wb : forall ans s zc flush, is_wbits s <= 15 ->
    is_wbits (fst (fst (inflate_p iv ans s zc flush))) <= 15 /\ is_wrap (fst (fst (inflate_p iv ans s zc flush))) = is_wrap s.
  Proof using iv H16.
    intros ans s zc flush Hb. destruct (inflateStateCheck s) eqn:Hc.
    - unfold inflate_p. rewrite Hc. cbn [fst]. split; [exact Hb| reflexivity].
    - rewrite (inflate_p_entry iv ans s zc flush Hc).
      assert (E0 : WBS (is_wrap s) (w_s (wentry (sent s) (icall_of_zcall zc)))).
      { unfold WBS, sent. cbn [w_s wentry]. unfold wentry, LOAD. cbn [w_s wset_r wset_s].
        destruct (is_mode s =? TYPE); split; first [exact Hb| reflexivity]. }
      pose proof (inf_loop_wb flush (is_wrap s) _ E0) as X.
      destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
      + destruct (leave_keeps ans flush s' c' r') as [K1 K2]. destruct X as [Xb Xw].
        split; [rewrite K2; exact Xb| rewrite K1; exact Xw].
      + exact X.
  Qed.
End Call.
(* LIA_LEAK firewall (              ): InflateInvKit, loaded above, sets zify's division flag to false; every loader
   of this file gets back the value the arms run with *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
