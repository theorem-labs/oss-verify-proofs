(*        (          ; NEW): ZdPrimeKit2A, deflatePrime's model-level items, in a text that imports no walk and
   no image, so the ASan lift of deflatePrime (ZdPrimeA3 / A4) does not wait behind U's walk (DU/Zd/ZdPrimeRawU, red at
   zlib 1.4, which DU/Zd/ZdPrimeU imports):
   - copied word for word out of DU/Zd/ZdPrimeU (                     ): dp_put, dp_mid, dp_step, dp_loop_S,
     flush_cases, flush_inv, flush_insert, lor16, dp_put_range, gz_flush, dp_second, shiftr_int;
   - written here, the outcomes of the 1.4 row Api14.deflatePrime14_m (1.4 moves the pending bytes to the buffer's
     start first, Api14.pend_to_start, and its room check is pending_buf_size - pending < (bi_valid + bits) >> 3):
     pts_keep, dpm14_bad, dpm14_bits, dpm14_room, dpm14_ok. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Deflate DeflateApi2 Trees TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require BitsModel Api14.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdEnvA.   (* the lift cone's load-time Ltac environment *)
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* ---- from DU/Zd/ZdPrimeU ---- *)

Definition dp_put (s : deflate_state) (bits : Z) : Z :=
  if bits <? Buf_size - ds_bi_valid s then bits else Buf_size - ds_bi_valid s.

Definition dp_mid (s : deflate_state) (bits value : Z) : deflate_state :=
  set_bi_valid
    (set_bi_buf s (Z.lor (ds_bi_buf s) (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 (dp_put s bits) - 1)) (ds_bi_valid s)))))
    (ds_bi_valid s + dp_put s bits).

Definition dp_step (s : deflate_state) (bits value : Z) : deflate_state := tr_flush_bits (dp_mid s bits value).

Lemma dp_loop_S : forall f s bits value,
  deflatePrime_loop (S f) s bits value
  = if bits - dp_put s bits =? 0 then dp_step s bits value
    else deflatePrime_loop f (dp_step s bits value) (bits - dp_put s bits) (Z.shiftr value (dp_put s bits)).
Proof. reflexivity. Qed.

(** _tr_flush_bits (bi_flush) by its three cases *)
Lemma flush_cases : forall s,
  (ds_bi_valid s = 16 /\ tr_flush_bits s = set_bi_valid (set_bi_buf (put_short s (ds_bi_buf s)) 0) 0)
  \/ (8 <= ds_bi_valid s < 16
      /\ tr_flush_bits s = set_bi_valid (set_bi_buf (put_byte s (ds_bi_buf s)) (Z.shiftr (ds_bi_buf s) 8)) (ds_bi_valid s - 8))
  \/ (ds_bi_valid s < 8 /\ tr_flush_bits s = s)
  \/ (16 < ds_bi_valid s).
Proof.
  intros s. unfold tr_flush_bits, bi_flush.
  destruct (Z.eqb_spec (ds_bi_valid s) 16) as [E|E]; [left; split; [exact E | reflexivity]|].
  destruct (Z.leb_spec 8 (ds_bi_valid s)) as [L|L].
  - destruct (Z_lt_ge_dec (ds_bi_valid s) 16) as [H|H]; [right; left; split; [lia | reflexivity]|].
    right; right; right. lia.
  - right; right; left. split; [lia | reflexivity].
Qed.

(** what _tr_flush_bits keeps and moves (bi_valid in [0, 16], bi_buf a u16): pending grows by at most 2, bi_buf / bi_valid
    stay in range (a full buffer empties), the pending buffer keeps its length and its bytes *)
Lemma flush_inv : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_bi_buf s < 2^16 ->
  let d := tr_flush_bits s in
  ds_status d = ds_status s /\ ds_wrap d = ds_wrap s /\ ds_level d = ds_level s /\ ds_pending_out d = ds_pending_out s
  /\ ds_strstart d = ds_strstart s /\ ds_lookahead d = ds_lookahead s /\ ds_window_size d = ds_window_size s
  /\ ds_high_water d = ds_high_water s /\ ds_pending_buf_size d = ds_pending_buf_size s
  /\ ds_w_bits d = ds_w_bits s /\ ds_hash_bits d = ds_hash_bits s /\ ds_w_size d = ds_w_size s /\ ds_w_mask d = ds_w_mask s
  /\ ds_hash_size d = ds_hash_size s /\ ds_hash_mask d = ds_hash_mask s /\ ds_hash_shift d = ds_hash_shift s
  /\ ds_lit_bufsize d = ds_lit_bufsize s /\ ds_window d = ds_window s /\ ds_prev d = ds_prev s /\ ds_head d = ds_head s
  /\ arr_len (ds_pending_buf d) = arr_len (ds_pending_buf s) /\ ds_gzhead d = ds_gzhead s
  /\ ds_self_blk d = ds_self_blk s /\ ds_window_blk d = ds_window_blk s /\ ds_prev_blk d = ds_prev_blk s
  /\ ds_head_blk d = ds_head_blk s /\ ds_pending_buf_blk d = ds_pending_buf_blk s
  /\ ds_pending s <= ds_pending d <= ds_pending s + 2
  /\ 0 <= ds_bi_valid d <= 16 /\ (ds_bi_valid s = 16 -> ds_bi_valid d = 0) /\ 0 <= ds_bi_buf d < 2^16
  /\ ((forall i, 0 <= i < arr_len (ds_pending_buf s) -> 0 <= arr_get (ds_pending_buf s) i < 256) ->
      forall i, 0 <= i < arr_len (ds_pending_buf d) -> 0 <= arr_get (ds_pending_buf d) i < 256).
Proof.
  intros s BV BB. cbv zeta.
  assert (W8 : forall c, 0 <= wrap8 c < 256) by (intros c; rewrite BitsModel.wrap8_mod'; apply Z.mod_pos_bound; lia).
  assert (PB : forall (a : arr) k c, (forall i, 0 <= i < arr_len a -> 0 <= arr_get a i < 256) ->
                 forall i, 0 <= i < arr_len (arr_set a k (wrap8 c)) -> 0 <= arr_get (arr_set a k (wrap8 c)) i < 256).
  { intros a k c H i Hi. rewrite arr_len_set in Hi. rewrite arr_get_set.
    destruct ((k =? i) && arr_inb a k)%bool; [apply W8 | apply H; exact Hi]. }
  destruct (flush_cases s) as [(E & ->)|[(E & ->)|[(E & ->)|E]]]; [| | |lia].
  - unfold put_short, put_byte. cbn -[arr_set arr_get arr_len wrap8 wrap16 Z.shiftr Z.land].
    repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia; try (rewrite !arr_len_set; reflexivity).
    intros H. apply PB. apply PB. exact H.
  - unfold put_byte. cbn -[arr_set arr_get arr_len wrap8 wrap16 Z.shiftr Z.land].
    repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia; try (rewrite !arr_len_set; reflexivity).
    + rewrite Z.shiftr_div_pow2 by lia. apply Z.div_pos; lia.
    + rewrite Z.shiftr_div_pow2 by lia. apply (Z.le_lt_trans _ (ds_bi_buf s / 2^0)).
      * apply Z.div_le_compat_l; [lia | split; [lia | apply Z.pow_le_mono_r; lia]].
      * rewrite Z.pow_0_r, Z.div_1_r. lia.
    + intros H. apply PB. exact H.
  - repeat match goal with |- _ /\ _ => split end; try reflexivity; try lia.
    intros H. exact H.
Qed.

(** r14b: _tr_flush_bits keeps insert *)
Lemma flush_insert : forall s, ds_insert (tr_flush_bits s) = ds_insert s.
Proof.
  intros s. unfold tr_flush_bits, bi_flush.
  destruct (ds_bi_valid s =? 16); [reflexivity|]. destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.

Lemma lor16 : forall a b, 0 <= a < 2^16 -> 0 <= b < 2^16 -> 0 <= Z.lor a b < 2^16.
Proof.
  intros a b Ha Hb. split; [apply Z.lor_nonneg; lia|].
  assert (E : Z.shiftr (Z.lor a b) 16 = 0).
  { rewrite Z.shiftr_lor, !Z.shiftr_div_pow2 by lia. rewrite (Z.div_small a), (Z.div_small b) by lia. reflexivity. }
  rewrite Z.shiftr_div_pow2 in E by lia.
  pose proof (Z.mod_pos_bound (Z.lor a b) (2^16) ltac:(lia)). pose proof (Z.div_mod (Z.lor a b) (2^16) ltac:(lia)). lia.
Qed.

Lemma dp_put_range : forall s bits, 0 <= ds_bi_valid s <= 16 -> 0 <= bits ->
  0 <= dp_put s bits <= Buf_size - ds_bi_valid s /\ dp_put s bits <= bits.
Proof. intros s bits H1 H2. unfold dp_put, Buf_size. destruct (Z.ltb_spec bits (16 - ds_bi_valid s)); lia. Qed.

Lemma gz_flush : forall s gh, tr_flush_bits (set_gzhead s gh) = set_gzhead (tr_flush_bits s) gh.
Proof.
  intros s gh. unfold tr_flush_bits, bi_flush. cbn [ds_bi_valid set_gzhead].
  destruct (ds_bi_valid s =? 16); [reflexivity|]. destruct (8 <=? ds_bi_valid s); reflexivity.
Qed.

(** a first trip that leaves bits filled bi_buf, which the flush emptied: the second trip takes the rest *)
Lemma dp_second : forall X bits value, 0 <= ds_bi_valid X <= 16 -> 0 <= bits <= 16 -> bits - dp_put X bits <> 0 ->
  ds_bi_valid X + dp_put X bits = 16
  /\ (ds_bi_valid (dp_step X bits value) = 0 ->
      0 < bits - dp_put X bits <= 16 /\ (bits - dp_put X bits) - dp_put (dp_step X bits value) (bits - dp_put X bits) = 0).
Proof.
  intros X bits value BV BR NZ.
  assert (PE : dp_put X bits = 16 - ds_bi_valid X /\ 16 - ds_bi_valid X <= bits).
  { revert NZ. unfold dp_put, Buf_size. destruct (Z.ltb_spec bits (16 - ds_bi_valid X)); lia. }
  destruct PE as (PE & PL). rewrite PE in *. split; [lia|]. intros E.
  unfold dp_put. rewrite E. unfold Buf_size.
  destruct (Z.ltb_spec (bits - (16 - ds_bi_valid X)) (16 - 0)); lia.
Qed.

Lemma shiftr_int : forall v k, -2^31 <= v < 2^31 -> 0 <= k -> -2^31 <= Z.shiftr v k < 2^31.
Proof.
  intros v k Hv Hk. rewrite Z.shiftr_div_pow2 by lia.
  assert (D : 1 <= 2^k) by (apply (Z.pow_le_mono_r 2 0 k); lia).
  set (d := 2^k) in *. Z.div_mod_to_equations. nia.
Qed.


                                    

(** what Api14.pend_to_start keeps: every scalar the room check and the bit loop read *)
Lemma pts_keep : forall s,
  ds_status (Api14.pend_to_start s) = ds_status s /\ ds_pending (Api14.pend_to_start s) = ds_pending s
  /\ ds_pending_buf_size (Api14.pend_to_start s) = ds_pending_buf_size s
  /\ ds_bi_valid (Api14.pend_to_start s) = ds_bi_valid s /\ ds_bi_buf (Api14.pend_to_start s) = ds_bi_buf s
  /\ arr_len (ds_pending_buf (Api14.pend_to_start s)) = arr_len (ds_pending_buf s).
Proof.
  intros s. unfold Api14.pend_to_start. destruct (negb (ds_pending_out s =? 0)).
  - cbn [ds_status ds_pending ds_pending_buf_size ds_bi_valid ds_bi_buf ds_pending_buf set_pending_out set_pending_buf].
    repeat split. apply arr_len_upd.
  - repeat split.
Qed.

Lemma dpm14_bad : forall ds bits value, deflateStateCheck ds = true ->
  Api14.deflatePrime14_m ds bits value = (ds, Z_STREAM_ERROR).
Proof. intros ds bits value C. unfold Api14.deflatePrime14_m. rewrite C. reflexivity. Qed.

Lemma dpm14_bits : forall ds bits value, deflateStateCheck ds = false -> (bits < 0 \/ 16 < bits) ->
  Api14.deflatePrime14_m ds bits value = (ds, Z_BUF_ERROR).
Proof.
  intros ds bits value C B. unfold Api14.deflatePrime14_m. rewrite C. cbv beta iota.
  replace ((bits <? 0) || (16 <? bits))%bool with true; [reflexivity|].
  destruct B as [B|B]; [rewrite (proj2 (Z.ltb_lt _ _) B) | rewrite (proj2 (Z.ltb_lt _ _) B), orb_true_r]; reflexivity.
Qed.

Lemma dpm14_room : forall ds bits value, deflateStateCheck ds = false -> 0 <= bits <= 16 ->
  ds_pending_buf_size ds - ds_pending ds < Z.shiftr (ds_bi_valid ds + bits) 3 ->
  Api14.deflatePrime14_m ds bits value = (Api14.pend_to_start ds, Z_BUF_ERROR).
Proof.
  intros ds bits value C B R. unfold Api14.deflatePrime14_m. rewrite C. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_ge bits 0) ltac:(lia)), (proj2 (Z.ltb_ge 16 bits) ltac:(lia)). cbn [orb].
  destruct (pts_keep ds) as (_ & E1 & E2 & E3 & _). rewrite E1, E2, E3.
  rewrite (proj2 (Z.ltb_lt _ _) R). reflexivity.
Qed.

Lemma dpm14_ok : forall ds bits value, deflateStateCheck ds = false -> 0 <= bits <= 16 ->
  Z.shiftr (ds_bi_valid ds + bits) 3 <= ds_pending_buf_size ds - ds_pending ds ->
  Api14.deflatePrime14_m ds bits value = (deflatePrime_loop 20 (Api14.pend_to_start ds) bits value, Z_OK).
Proof.
  intros ds bits value C B R. unfold Api14.deflatePrime14_m. rewrite C. cbv beta iota zeta.
  rewrite (proj2 (Z.ltb_ge bits 0) ltac:(lia)), (proj2 (Z.ltb_ge 16 bits) ltac:(lia)). cbn [orb].
  destruct (pts_keep ds) as (_ & E1 & E2 & E3 & _). rewrite E1, E2, E3.
  rewrite (proj2 (Z.ltb_ge _ _) R). reflexivity.
Qed.
