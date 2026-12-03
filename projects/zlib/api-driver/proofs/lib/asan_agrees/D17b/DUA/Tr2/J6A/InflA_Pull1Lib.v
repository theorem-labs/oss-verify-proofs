(*            (shared C5               , rules               ):                                  ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    two IMAGE-FREE lemmas of J6BA/IbA_Tab9a (       ,           ), word for word, so that J6A's
   InflA_ClR1a / InflA_LlR1a need not Require IbA_Tab9a, whose order-loop walks (IbA_Tab3a / Tab4a) wait for their 1.4
   re-walk (            's). Nothing here reads the image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState Inftrees InflateFast InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbMem6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_Tab0a.   (* rev 2: pull1 is IbMem6a's (s5's find) *)
Import ListNotations.
Local Open Scope Z_scope.

Lemma bits3_mod : forall h, 0 <= h -> wrap16 (BITSv h 3) = h mod 2 ^ 3.
Proof.
  intros h Hh. unfold BITSv. change (zmask 3) with (Z.ones 3). rewrite tb_land_wrap32_ones by lia.
  unfold wrap16. change 65535 with (Z.ones 16). rewrite Z.land_ones by lia.
  apply Z.mod_small. pose proof (Z.mod_pos_bound h (2 ^ 3) ltac:(lia)). lia.
Qed.

(** one PULLBYTE's values (bits <= 56, so hold + byte << bits stays below 2^64) *)
Lemma pull1_vals : forall w, 0 <= ir_bits (w_r w) <= 56 -> 0 <= ir_hold (w_r w) < 2 ^ ir_bits (w_r w) ->
  0 <= arr_get (ic_input (w_c w)) (ir_next (w_r w)) < 256 -> 0 < ir_have (w_r w) < 2 ^ 31 ->
  ir_hold (w_r (pull1 w)) = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w)
  /\ ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8 /\ ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1
  /\ 0 <= ir_hold (w_r (pull1 w)) < 2 ^ ir_bits (w_r (pull1 w)).
Proof.
  intros w Hb Hh Hby Hv.
  assert (P0 : 0 < 2 ^ ir_bits (w_r w)) by (apply Z.pow_pos_nonneg; lia).
  assert (P56 : 2 ^ ir_bits (w_r w) <= 2 ^ 56) by (apply Z.pow_le_mono_r; lia).
  assert (Ph : ir_hold (w_r (pull1 w))
               = ir_hold (w_r w) + arr_get (ic_input (w_c w)) (ir_next (w_r w)) * 2 ^ ir_bits (w_r w)).
  { unfold pull1. cbn [w_r wset_r ir_hold]. unfold shl64. rewrite Z.shiftl_mul_pow2 by lia.
    rewrite (wrap64_id (_ * _)) by nia. apply wrap64_id. nia. }
  assert (Pb : ir_bits (w_r (pull1 w)) = ir_bits (w_r w) + 8)
    by (unfold pull1; cbn [w_r wset_r ir_bits]; apply wrap32_id; lia).
  assert (Pv : ir_have (w_r (pull1 w)) = ir_have (w_r w) - 1)
    by (unfold pull1; cbn [w_r wset_r ir_have]; apply wrap32_id; lia).
  split; [exact Ph|]. split; [exact Pb|]. split; [exact Pv|].
  rewrite Ph, Pb. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256. nia.
Qed.
