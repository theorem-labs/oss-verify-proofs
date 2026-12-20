(** * MgLB.LBWb — one inflate call keeps 8 <= wbits <= 15 at any variant, and asks for at most a 32 KiB window
      (       , 2026-11-03; H_NOMEM P2, note p2-price-2321)

    The window minigzip's real inflate allocates is [1 << wbits] bytes ([inf_leave_p]'s ask).  gzio's live budget
    bounds it by wbits <= 15, which spec/zmodel/InflateWbFrame keeps only at the header-check-first variant ([iv_16]):
    at [ivar_ref] the zlib header stores its window size (up to 23) before the check.  That store runs only while
    wbits is 0, so from 8 <= wbits <= 15 it is dead at both variants.  This is InflateWbFrame's [kp] walk at
    [WB815 s := 8 <= wbits s <= 15], with one sharper rule: reading the state ([gs (fun s => s)]) gives the
    continuation [WB815 s], so a guard [is_wbits s =? 0] is refuted on the spot.
    - [inflate_p_wb815] / [inflate_den_wb815]: the bound kept by a call;
    - [inflate_p_ask815]: a window ask is at most 32768.
    No Axiom, no Admitted. NEW. *)

From Stdlib Require Import ZArith Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate HarnessFacts InflatePHead InflateCall InflateWbFrame InflateWinLenSR.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzI Require Import IRealS.
Local Open Scope Z_scope.

Definition WB815 (s : inflate_state) : Prop := 8 <= is_wbits s <= 15.

Lemma kp815_gs_id : forall {B} (k : inflate_state -> AM B), (forall s, WB815 s -> kp WB815 (k s)) ->
  kp WB815 (abind (gs (fun s => s)) k).
Proof. intros B k Hk w H. unfold abind, gs. exact (Hk (w_s w) H w H). Qed.

Lemma kp815_bits_bind : forall {B} n (k : Z -> AM B), (forall v, 0 <= v -> kp WB815 (k v)) -> kp WB815 (abind (BITS n) k).
Proof.
  intros B n k H w Hw. unfold abind, BITS, gr. cbv beta iota.
  apply H; [| exact Hw]. unfold BITSv, wrap32. apply Z.land_nonneg. left. apply Z.land_nonneg. right. lia.
Qed.

Lemma kp815_crc_input : forall n, kp WB815 (crc_input n). Proof. intros n [s c r] H. exact H. Qed.

Lemma kp815_fast : kp WB815 (amodify (fun w => LOAD (inflate_fast (RESTORE w)))).
Proof.
  apply kp_amodify. intros w Hb. unfold WB815 in *.
  change (w_s (LOAD (inflate_fast (RESTORE w)))) with (w_s (inflate_fast (RESTORE w))).
  destruct (fast_keeps (RESTORE w)) as [K1 _]. rewrite K1. destruct w as [s c r]. exact Hb.
Qed.

Ltac bool815 := repeat match goal with
  | H : (_ || _) = false |- _ => apply Bool.orb_false_iff in H as [? ?]
  | H : (_ || _) = true |- _ => apply Bool.orb_true_iff in H as [?|?]
  | H : (_ && _) = true |- _ => apply Bool.andb_true_iff in H as [? ?]
  | H : (_ <? _) = false |- _ => apply Z.ltb_ge in H
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  | H : negb _ = true |- _ => apply Bool.negb_true_iff in H
  | H : negb _ = false |- _ => apply Bool.negb_false_iff in H
  end.

Ltac wb815_us := let s := fresh "s" in let Hs := fresh "Hs" in intros s Hs; unfold WB815 in Hs |- *; cbv beta;
  repeat match goal with |- context [match ?e with pair _ _ => _ end] => destruct e end;
  cbw; first [exact Hs | lia | (bool815; lia) | (match goal with |- ?G => idtac "WB815US" G end; fail)].

Section Arms815.
  Variable iv : ivariant.
  Variable flush : Z.

  Ltac kp815_t := first [assumption | kp815_t0]
  with kp815_t0 :=
    lazymatch goal with
    | |- kp _ (abind (gs (fun s => s)) _) => apply kp815_gs_id; let s := fresh "s" in let Hs := fresh "Hs" in
                                              intros s Hs; unfold WB815 in Hs; kp815_t
    | |- kp _ (abind aget _) => apply kp_aget; intros ?; kp815_t
    | |- kp _ (abind (BITS _) _) => apply kp815_bits_bind; let v := fresh "v" in let Hv := fresh "Hv" in intros v Hv; kp815_t
    | |- kp _ (abind _ _) => apply kp_bind; [kp815_t| intros ?; kp815_t]
    | |- kp _ (if _ then _ else _) => apply kp_ifd; let E := fresh "E" in intros E;
                                       first [ (exfalso; bool815; lia) | kp815_t ]
    | |- kp _ (match ?e with pair _ _ => _ end) => destruct e; kp815_t
    | |- kp _ (match ?e with Some _ => _ | None => _ end) => destruct e; kp815_t
    | |- kp _ (aret _) => apply kp_ret
    | |- kp _ aleave => apply kp_leave
    | |- kp _ (areturn _) => apply kp_return
    | |- kp _ (gr _) => apply kp_gr
    | |- kp _ (ur _) => apply kp_ur
    | |- kp _ (uc _) => apply kp_uc
    | |- kp _ (gs _) => apply kp_gs
    | |- kp _ (us _) => apply kp_us; wb815_us
    | |- kp _ PULLBYTE => apply kp_PULLBYTE
    | |- kp _ (NEEDBITS_k _ _) => apply kp_NEEDBITS_k
    | |- kp _ (DECODE_k _ _ _ _) => apply kp_DECODE_k
    | |- kp _ (crc_input _) => apply kp815_crc_input
    | |- kp _ (amodify (fun w => LOAD (inflate_fast (RESTORE w)))) => apply kp815_fast
    | |- kp _ (amodify RESTORE) => apply kp_amodify; intros [? ? ?] ?; assumption
    | |- kp _ (fun w => _) => let w := fresh "w" in let Hw := fresh "Hw" in intros w Hw; destruct w; cbv beta;
                              cbn [w_s w_c w_r] in Hw |- *;
                              repeat match goal with |- context [match ?e with pair _ _ => _ end] =>
                                       lazymatch e with pair _ _ => fail | _ => destruct e end end;
                              cbn [rkp w_s wset_s wset_c wset_r]; first [exact Hw | wb815_goal Hw]
    | |- kp _ _ => progress unfold NEEDBITS, HOLD, BITS, DROPBITS, INITBITS, BYTEBITS, set_mode, set_msg, go_bad,
                    set_adler_check, CRC2, CRC4, DECODE1, DECODE2, aux, set_back, add_back, set_lens, lens_repeat; kp815_t
    | |- kp _ _ => progress cbv zeta; kp815_t
    end
  with wb815_goal Hw := unfold WB815 in Hw |- *; cbw; first [exact Hw | lia | (bool815; lia)].

  Lemma kp815_lenlens_while1 : forall k, kp WB815 (lenlens_while1 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while1]; kp815_t. Qed.
  Lemma kp815_lenlens_while2 : forall k, kp WB815 (lenlens_while2 k).
  Proof. induction k as [|k IH]; cbn [lenlens_while2]; kp815_t. Qed.
  Lemma kp815_codelens_body : kp WB815 codelens_body.
  Proof. unfold codelens_body. kp815_t. Qed.
  Lemma kp815_codelens_while : forall k, kp WB815 (codelens_while k).
  Proof. pose proof kp815_codelens_body. induction k as [|k IH]; cbn [codelens_while]; kp815_t. Qed.

  Lemma kp815_dispatch : kp WB815 (dispatch iv flush).
  Proof.
    pose proof (kp815_lenlens_while1 19) as W1. pose proof (kp815_lenlens_while2 19) as W2.
    pose proof (kp815_codelens_while 321) as W3.
    unfold dispatch. apply kp815_gs_id; intros s Hs. cbv zeta.
    repeat (apply kp_ifd; intros _).
    all: unfold arm_HEAD, arm_FLAGS, arm_TIME, arm_OS, arm_EXLEN, arm_EXTRA, arm_NAME, arm_COMMENT, arm_HCRC, name_like,
           arm_DICTID, arm_DICT, arm_TYPE, arm_TYPEDO, arm_STORED, arm_COPY_, arm_COPY, arm_TABLE, arm_LENLENS, arm_CODELENS,
           arm_LEN_, arm_LEN, arm_LENEXT, arm_DIST, arm_DISTEXT, arm_MATCH, arm_LIT, arm_CHECK, arm_LENGTH, arm_DONE,
           arm_BAD, arm_MEM, arm_SYNC.
    all: kp815_t.
  Qed.
End Arms815.

Lemma inf_loop_wb815 : forall iv flush w, WB815 (w_s w) -> WB815 (w_s (snd (inf_loop iv flush w))).
Proof.
  intros iv flush w Hw. unfold inf_loop.
  apply (iterZ_inv (fun w => WB815 (w_s w)) (fun p => WB815 (w_s (snd p)))); [| intros a Ha; exact Ha| exact Hw].
  intros a Ha. pose proof (kp815_dispatch iv flush a Ha) as X.
  destruct (dispatch iv flush a) as [u a'|a'|rc a']; exact X.
Qed.

Lemma entry_wb815 : forall s zc, WB815 s -> WB815 (w_s (wentry (sent s) (icall_of_zcall zc))).
Proof.
  intros s zc Hb. unfold WB815, sent in *. cbn [w_s wentry]. unfold wentry, LOAD. cbn [w_s wset_r wset_s].
  destruct (is_mode s =? TYPE); exact Hb.
Qed.

Theorem inflate_p_wb815 : forall iv ans s zc flush, WB815 s -> WB815 (fst (fst (inflate_p iv ans s zc flush))).
Proof.
  intros iv ans s zc flush Hb. destruct (inflateStateCheck s) eqn:Hc.
  - unfold inflate_p. rewrite Hc. cbn [fst]. exact Hb.
  - rewrite (inflate_p_entry iv ans s zc flush Hc).
    pose proof (inf_loop_wb815 iv flush _ (entry_wb815 s zc Hb)) as X.
    destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
    + destruct (leave_keeps ans flush s' c' r') as [_ K2]. unfold WB815 in *. rewrite K2. exact X.
    + exact X.
Qed.

(** The window ask: [1 << wbits] at the leave, so at most 32768. *)
Theorem inflate_p_ask815 : forall iv ans s zc flush n, WB815 s -> snd (inflate_p iv ans s zc flush) = Some n ->
  0 <= n <= 32768.
Proof.
  intros iv ans s zc flush n Hb E. destruct (inflateStateCheck s) eqn:Hc.
  { unfold inflate_p in E. rewrite Hc in E. discriminate E. }
  rewrite (inflate_p_entry iv ans s zc flush Hc) in E.
  pose proof (inf_loop_wb815 iv flush _ (entry_wb815 s zc Hb)) as X.
  destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X, E; [| discriminate E].
  unfold inf_leave_p in E. cbv zeta in E.
  destruct (leave_need flush (w_s (RESTORE (mkW s' c' r'))) (w_c (RESTORE (mkW s' c' r'))) (w_r (RESTORE (mkW s' c' r'))));
    [| discriminate E].
  destruct (is_window_blk (w_s (RESTORE (mkW s' c' r')))); [discriminate E|].
  destruct ans as [[b g]|]; injection E as <-; rewrite mul32_shl32;
    change (is_wbits (w_s (RESTORE (mkW s' c' r')))) with (is_wbits s'); unfold WB815 in X;
    unfold shl32, wrap32; rewrite Z.shiftl_1_l;
    assert (P : 2 ^ is_wbits s' <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia);
    assert (P0 : 0 < 2 ^ is_wbits s') by (apply Z.pow_pos_nonneg; lia);
    change 4294967295 with (Z.ones 32); rewrite Z.land_ones by lia; rewrite Z.mod_small by lia; lia.
Qed.

Theorem inflate_den_wb815 : forall iv s zc flush, WB815 s -> WB815 (fst (inflate_den iv s zc flush)).
Proof.
  intros iv s zc flush Hb. unfold inflate_den. destruct (inflateStateCheck s); [exact Hb|]. cbv zeta.
  match goal with |- context [inf_loop iv flush ?w0] => assert (E0 : WB815 (w_s w0)) end.
  { unfold WB815, LOAD in *. cbn [w_s wset_r wset_s]. destruct (is_mode s =? TYPE); exact Hb. }
  pose proof (inf_loop_wb815 iv flush _ E0) as X.
  destruct (inf_loop iv flush _) as [[|rc] [s' c' r']]; cbn [snd w_s] in X |- *.
  - unfold lv_preI. cbv zeta. cbn [w_s RESTORE].
    match goal with |- context [if ?b then _ else _] => destruct b end; cbn; exact X.
  - exact X.
Qed.
