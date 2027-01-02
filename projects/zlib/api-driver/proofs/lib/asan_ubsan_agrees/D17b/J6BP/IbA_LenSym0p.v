(*         (ZIB_P,           ): the P twin of           's                 (model only, by           ). the model side of LEN's slow symbol. DECODE_k one trip at a time; back_lsym_am
   split at its two decodes; lift when in() has nothing left; one back_step at LEN on the slow path, cut after the
   symbol (len_k: what LEN does with it). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbLib6p IbPull6p IbMono6p.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(** ** DECODE_k, one trip at a time *)
Lemma decode_k_zero : forall p index need w,
  DECODE_k 0 p index need w = ARun (code_at (w_s w) p (index (ir_hold (w_r w)))) w.
Proof. reflexivity. Qed.

Lemma decode_k_hit : forall k p index need w,
  need (code_at (w_s w) p (index (ir_hold (w_r w)))) <= ir_bits (w_r w) ->
  DECODE_k (S k) p index need w = ARun (code_at (w_s w) p (index (ir_hold (w_r w)))) w.
Proof.
  intros k p index need w H. cbn [DECODE_k]. cbv beta iota delta [abind HOLD gr gs aret].
  destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w))))) (ir_bits (w_r w))) as [L|L];
    [reflexivity | lia].
Qed.

Lemma decode_k_pull : forall k p index need w,
  ir_bits (w_r w) < need (code_at (w_s w) p (index (ir_hold (w_r w)))) -> ir_have (w_r w) <> 0 ->
  DECODE_k (S k) p index need w = DECODE_k k p index need (pull1 w).
Proof.
  intros k p index need w H Hh. cbn [DECODE_k]. cbv beta iota delta [abind HOLD gr gs aret].
  destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w))))) (ir_bits (w_r w))) as [L|L]; [lia|].
  rewrite (pullbyte_pull1 w Hh). reflexivity.
Qed.

Lemma decode_k_leave : forall k p index need w,
  ir_bits (w_r w) < need (code_at (w_s w) p (index (ir_hold (w_r w)))) -> ir_have (w_r w) = 0 ->
  DECODE_k (S k) p index need w = ALeave w.
Proof.
  intros k p index need w H Hh. cbn [DECODE_k]. cbv beta iota delta [abind HOLD gr gs aret].
  destruct (Z.leb_spec (need (code_at (w_s w) p (index (ir_hold (w_r w))))) (ir_bits (w_r w))) as [L|L]; [lia|].
  unfold PULLBYTE. rewrite Hh. reflexivity.
Qed.

(** ** back_lsym_am, split at its decodes *)
(* DROPBITS(n)'s run, and state->length = v *)
Definition lsym_drop (n : Z) (w : iw) : iw :=
  wset_r w (irset_bits (irset_hold (w_r w) (Z.shiftr (ir_hold (w_r w)) n)) (wrap32 (ir_bits (w_r w) - n))).
Definition lsym_len (v : Z) (w : iw) : iw := wset_s w (iset_length (w_s w) v).
(* here.op names a second-level table *)
Definition lsym_islink (h : Z) : bool := negb (code_op h =? 0) && (Z.land (code_op h) 240 =? 0).

Lemma lsym_leave1 : forall w w1,
  DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w = ALeave w1 -> back_lsym_am w = ALeave w1.
Proof.
  intros w w1 E1. unfold back_lsym_am, abind at 1, gs at 1. cbv beta iota.
  unfold abind at 1. rewrite E1. reflexivity.
Qed.

Lemma lsym_term : forall w h1 w1,
  DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w = ARun h1 w1 -> lsym_islink h1 = false ->
  back_lsym_am w = ARun h1 (lsym_len (code_val h1) (lsym_drop (code_bits h1) w1)).
Proof.
  intros w h1 w1 E1 L. unfold back_lsym_am, abind at 1, gs at 1. cbv beta iota.
  unfold abind at 1. rewrite E1. cbv beta iota. unfold lsym_islink in L. rewrite L.
  reflexivity.
Qed.

Lemma lsym_leave2 : forall w h1 w1 w2,
  DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w = ARun h1 w1 -> lsym_islink h1 = true ->
  DECODE2 (is_lencode (w_s w)) h1 w1 = ALeave w2 -> back_lsym_am w = ALeave w2.
Proof.
  intros w h1 w1 w2 E1 L E2. unfold back_lsym_am, abind at 1, gs at 1. cbv beta iota.
  unfold abind at 1. rewrite E1. cbv beta iota. unfold lsym_islink in L. rewrite L.
  unfold abind at 2. unfold abind at 1. rewrite E2. reflexivity.
Qed.

Lemma lsym_link : forall w h1 w1 h2 w2,
  DECODE1 (is_lencode (w_s w)) (is_lenbits (w_s w)) w = ARun h1 w1 -> lsym_islink h1 = true ->
  DECODE2 (is_lencode (w_s w)) h1 w1 = ARun h2 w2 ->
  back_lsym_am w = ARun h2 (lsym_len (code_val h2) (lsym_drop (code_bits h2) (lsym_drop (code_bits h1) w2))).
Proof.
  intros w h1 w1 h2 w2 E1 L E2. unfold back_lsym_am, abind at 1, gs at 1. cbv beta iota.
  unfold abind at 1. rewrite E1. cbv beta iota. unfold lsym_islink in L. rewrite L.
  unfold abind at 2. unfold abind at 1. rewrite E2. reflexivity.
Qed.

(** ** lift when in() has nothing left: a run, or the leave with Z_BUF_ERROR *)
Lemma lift_ex_leave : forall {A} (a : AM A) (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst) w1,
  snd (ZArmsGen.ib_in (b_i b)) = [] -> a (b_w b) = ALeave w1 ->
  lift ZArmsGen.ib_in a b = BOut A (mkB (set_ret (null_in w1) Z_BUF_ERROR) (b_i b) (b_o b)).
Proof.
  intros A a b w1 Hn E. rewrite (lift_null a b w1 E Hn). rewrite (ib_in_fst_nil _ Hn). reflexivity.
Qed.

(** ** one back_step at LEN on the slow path: the symbol (lift back_lsym_am), then len_k *)
Definition len_k (here : Z) : @BM ZArmsGen.ib_inst ZArmsGen.ib_outst unit :=
  let op := code_op here in
  if op =? 0 then
    bseq (ROOM ZArmsGen.ib_out) (bbind (bgets (fun w => is_length (w_s w))) (fun v => bmod (fun w => put_byte w v)))
  else if negb (Z.land op 32 =? 0) then bmod (fun w => wset_s w (iset_mode (w_s w) TYPE))
  else if negb (Z.land op 64 =? 0) then lift ZArmsGen.ib_in (go_bad MSG_invalid_literal_length_code)
  else
    bbind (lift ZArmsGen.ib_in (back_dist_am op)) (fun ok =>
    if ok then
      let trip := bseq (ROOM ZArmsGen.ib_out) (bmod match_copy_trip) in
      bseq trip (bwhile 259 (fun w => negb (is_length (w_s w) =? 0)) trip)
    else bret tt).

Lemma back_step_len_slow : forall (b : @bst ZArmsGen.ib_inst ZArmsGen.ib_outst),
  is_mode (w_s (b_w b)) = LEN -> (ir_have (w_r (b_w b)) < 6 \/ ir_left (w_r (b_w b)) < 258) ->
  back_step ZArmsGen.ib_in ZArmsGen.ib_out b =
  match lift ZArmsGen.ib_in back_lsym_am b with
  | BOk _ here b1 => match len_k here b1 with BOk _ _ b2 => BOk bool true b2 | BOut _ b2 => BOut bool b2 end
  | BOut _ b1 => BOut bool b1
  end.
Proof.
  intros b Hm Hs. unfold back_step, bbind at 1, bgets at 1. rewrite Hm. cbv beta iota.
  change (LEN =? TYPE) with false. change (LEN =? STORED) with false. change (LEN =? TABLE) with false.
  change (LEN =? LEN) with true. cbv iota.
  unfold bseq, bbind at 1, back_LEN, bbind at 1, bgets at 1. cbv beta iota.
  replace ((6 <=? ir_have (w_r (b_w b))) && (258 <=? ir_left (w_r (b_w b)))) with false
    by (symmetry; apply andb_false_iff; destruct Hs as [H|H]; [left | right]; apply Z.leb_gt; lia).
  unfold bbind at 1. destruct (lift ZArmsGen.ib_in back_lsym_am b) as [here b1 | b1]; [|reflexivity].
  reflexivity.
Qed.
