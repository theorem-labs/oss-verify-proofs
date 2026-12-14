(** * J2M1.M1L0Dec — level 0's stored blocks: what the writer emits, and what the strict decoder reads back
      (pc-inflate,           )

    - [tr_stored_emit]: at an aligned writer (valid 0, buf 0), [tr_stored_block dat len last] appends exactly
      [st_enc last dat] to the queue and leaves the writer aligned.
    - [st_dec_blk]: Gap7Strict's block decoder reads [st_enc last dat] from a byte boundary (G3Stored's stored arm).
    - [st_body_strict]: the non-final blocks then a final one decode, strictly, to their bytes in order. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib
  Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.ZBitsOut plain_halts.Spec.PngModel.BwStream plain_halts.Spec.PngModel.Trees plain_halts.Spec.PngModel.Deflate plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.StoredRt.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.ZReproL0 plain_halts.G3Stored plain_halts.Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.J2M1.M1Session ubsan_agrees.J2M1.M1L0Session.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** ** 1. The header bytes *)

Lemma u8_rng : forall v, 0 <= u8 v < 256.
Proof. intros v. unfold u8. apply Z.mod_pos_bound. lia. Qed.

Lemma u8_small : forall v, 0 <= v < 256 -> u8 v = v.
Proof. intros v H. unfold u8. apply Z.mod_small. exact H. Qed.

Lemma stored_len_bytes : forall len, 0 <= len < 65536 ->
  [u8 len; u8 (Z.shiftr (u16 len) 8); u8 (u16 (- len - 1)); u8 (Z.shiftr (u16 (u16 (- len - 1))) 8)]
  = [u8 len; u8 (Z.shiftr len 8); u8 (Z.lnot len); u8 (Z.shiftr (u32 (Z.lnot len)) 8)].
Proof.
  intros len H. rewrite Z.lnot_eq_pred_opp.
  assert (A1 : u8 (Z.shiftr (u16 len) 8) = u8 (Z.shiftr len 8)).
  { unfold u16. rewrite (Z.mod_small len 65536) by lia. reflexivity. }
  assert (A2 : u8 (u16 (- len - 1)) = u8 (- len - 1)).
  { unfold u8, u16. Z.div_mod_to_equations. lia. }
  assert (A3 : u8 (Z.shiftr (u16 (u16 (- len - 1))) 8) = u8 (Z.shiftr (u32 (- len - 1)) 8)).
  { unfold u8, u16, u32. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 8) with 256.
    Z.div_mod_to_equations. lia. }
  rewrite A1, A2, A3. reflexivity.
Qed.

(** ** 2. The emission at an aligned writer *)

Lemma tr_stored_emit : forall dat last s,
  bw_valid (ts_bw s) = 0 -> bw_buf (ts_bw s) = 0 -> (last = 0 \/ last = 1) -> st_blk_ok dat ->
  bw_out (ts_bw (tr_stored_block dat (zlen dat) last s)) = bw_out (ts_bw s) ++ st_enc last dat
  /\ bw_valid (ts_bw (tr_stored_block dat (zlen dat) last s)) = 0
  /\ bw_buf (ts_bw (tr_stored_block dat (zlen dat) last s)) = 0.
Proof.
  intros dat last s Hv Hb Hl [Hn Hby].
  assert (Hz : 0 <= zlen dat) by (unfold zlen; lia).
  assert (Hl' : u16 (Z.lor 0 (Z.shiftl (u16 (Z.shiftl STORED_BLOCK 1 + last)) 0)) = last).
  { unfold STORED_BLOCK. rewrite Z.shiftl_0_r, Z.lor_0_l. change (Z.shiftl 0 1) with 0. rewrite Z.add_0_l.
    unfold u16. rewrite !Z.mod_small by lia. reflexivity. }
  unfold tr_stored_block, set_bw. cbn [ts_bw].
  unfold bw_put_short, bw_windup, bw_send_bits, bw_put_byte. cbv zeta. rewrite Hv, Hb.
  cbn [bw_out bw_buf bw_valid].
  repeat match goal with |- context [Z.ltb ?a ?b] =>
    let v := eval vm_compute in (Z.ltb a b) in change (Z.ltb a b) with v end.
  cbv iota. cbn [bw_out bw_buf bw_valid].
  rewrite Hl'.
  split; [|split; reflexivity].
  unfold st_enc, ZReproL0.zr_stored_hdr. rewrite (G3Stored.map_u8_id dat Hby).
  rewrite <- !app_assoc. f_equal. cbn [app].
  rewrite (u8_small last) by lia. f_equal.
  pose proof (stored_len_bytes (zlen dat) ltac:(lia)) as E. injection E as E2 E3 E4.
  rewrite E2, E3, E4. reflexivity.
Qed.

(** ** 3. One block back through the strict decoder *)

Lemma bw_stream_aligned : forall b, bw_valid b = 0 -> bw_stream b = bytes_bits (bw_out b).
Proof. intros b H. unfold bw_stream. rewrite H. cbn. apply app_nil_r. Qed.

(** [s] is any tree state (only its existence is used: the writer is reset to empty). *)
Lemma st_dec_blk : forall (s : TSt) last dat tail acc, (last = 0 \/ last = 1) -> st_blk_ok dat ->
  (length tail mod 8 = 0)%nat ->
  Gap7Strict.dec_blk_strict (bytes_bits (st_enc last dat) ++ tail) acc = Some (Z.eqb last 1, acc ++ dat, tail).
Proof.
  intros s last dat tail acc Hl Hok Ht.
  set (s0 := set_bw bw_init s).
  assert (Hz : 0 <= zlen dat) by (unfold zlen; lia).
  destruct (G3Stored.tr_stored_block_dec_blk dat (zlen dat) last s0 bw_wf_init Hl eq_refl
              ltac:(destruct Hok; lia) (proj2 Hok))
    as (delta & Hs & _ & _ & _ & _ & Hdec).
  destruct (tr_stored_emit dat last s0 eq_refl eq_refl Hl Hok) as (Eo & Ev & _).
  rewrite (bw_stream_aligned _ Ev), Eo in Hs.
  change (bw_stream (ts_bw s0)) with (bw_stream bw_init) in Hs. rewrite bw_stream_init in Hs.
  change (bw_out (ts_bw s0)) with (@nil Z) in Hs. cbn [app] in Hs.
  rewrite Hs. exact (Hdec tail acc Ht).
Qed.

(** ** 4. The blocks in order *)

Lemma st_body_cons : forall b bs, st_body (b :: bs) = st_enc 0 b ++ st_body bs.
Proof. intros b bs. reflexivity. Qed.

Lemma st_enc_length : forall last dat, (length (st_enc last dat) = 5 + length dat)%nat.
Proof. intros last dat. unfold st_enc, ZReproL0.zr_stored_hdr. rewrite length_app. reflexivity. Qed.

Lemma st_body_length : forall blks, (length blks <= length (st_body blks))%nat.
Proof.
  induction blks as [|b bs IH]; [cbn; lia|].
  rewrite st_body_cons, length_app, st_enc_length. cbn [length]. lia.
Qed.

Lemma bytes_bits_mod8 : forall bs, (length (bytes_bits bs) mod 8 = 0)%nat.
Proof. intros bs. rewrite bytes_bits_length. rewrite Nat.mul_comm. apply Nat.Div0.mod_mul. Qed.

Lemma st_chain : forall (s : TSt) blks fin acc f, Forall st_blk_ok (blks ++ [fin]) -> (length blks < f)%nat ->
  Gap7Strict.dec_stream_strict_fuel f (bytes_bits (st_body blks ++ st_enc 1 fin)) acc
  = Some (acc ++ concat blks ++ fin, []).
Proof.
  intros s blks. induction blks as [|b bs IH]; intros fin acc f Hok Hf.
  - destruct f as [|f]; [cbn in Hf; lia|].
    cbn [Gap7Strict.dec_stream_strict_fuel app concat].
    change (st_body []) with (@nil Z). cbn [app].
    rewrite <- (app_nil_r (bytes_bits (st_enc 1 fin))).
    rewrite (st_dec_blk s 1 fin [] acc (or_intror eq_refl) (Forall_inv Hok) eq_refl).
    reflexivity.
  - destruct f as [|f]; [cbn in Hf; lia|].
    rewrite st_body_cons, <- app_assoc, bytes_bits_app.
    cbn [Gap7Strict.dec_stream_strict_fuel].
    rewrite (st_dec_blk s 0 b _ acc (or_introl eq_refl) (Forall_inv Hok) (bytes_bits_mod8 _)).
    change (Z.eqb 0 1) with false. cbv iota.
    rewrite (IH fin (acc ++ b) f (Forall_inv_tail Hok) ltac:(cbn in Hf; lia)).
    cbn [concat]. rewrite <- !app_assoc. reflexivity.
Qed.

Theorem st_body_strict : forall (s : TSt) blks fin, Forall st_blk_ok (blks ++ [fin]) ->
  m1_body_strict (st_body blks ++ st_enc 1 fin) (concat blks ++ fin).
Proof.
  intros s blks fin Hok. exists []. split; [|cbn; lia].
  unfold Gap7Strict.dec_stream_from_strict.
  rewrite (st_chain s blks fin [] _ Hok).
  - reflexivity.
  - rewrite bytes_bits_length, length_app. pose proof (st_body_length blks). lia.
Qed.

(** The stream's bytes are bytes. *)
Lemma st_enc_bytes : forall last dat, (last = 0 \/ last = 1) -> st_blk_ok dat ->
  Forall (fun b => 0 <= b < 256) (st_enc last dat).
Proof.
  intros last dat Hl [_ Hby]. unfold st_enc, ZReproL0.zr_stored_hdr. apply Forall_app. split; [|exact Hby].
  repeat apply Forall_cons; try apply Forall_nil; try apply u8_rng.
  destruct Hl as [-> | ->]; lia.
Qed.

Lemma st_body_bytes : forall blks, Forall st_blk_ok blks -> Forall (fun b => 0 <= b < 256) (st_body blks).
Proof.
  induction blks as [|b bs IH]; intros H; [constructor|].
  rewrite st_body_cons. apply Forall_app. split; [exact (st_enc_bytes 0 b (or_introl eq_refl) (Forall_inv H))|].
  exact (IH (Forall_inv_tail H)).
Qed.
