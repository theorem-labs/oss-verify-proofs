From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits
  DeflateDeqLz2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqDictU1 ZdDeqDictU2 ZdDeqDictU3 ZdDeqDictU4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeqDictU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma sds_twinA : forall ds1 ds2 S p, DEQs ds1 ds2 -> ZdRepA.dsizesA ds2 -> ZdRepA.dsk_invA ds2 S p ->
  ds_lookahead ds1 = 0 -> SDS (ds_w_size ds1) (ds_hash_size ds1) ds1.
Proof.
  intros ds1 ds2 S p DQ SZ IV L0.
  pose proof DQ as (DR & _ & _ & _ & _ & DC & _).
  destruct SZ as (Wb & Hb & Ws & Wm & Hs & Hm & _ & _ & Wsz & Wl & Pl & Hl & _ & _).
  destruct IV as (_ & _ & _ & _ & _ & _ & Ss & La & Sl
                  & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
                  & Hw & Ins2).
  assert (P9 : 2 ^ 9 <= 2 ^ ds_w_bits ds2 <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (P8 : 2 ^ 8 <= 2 ^ ds_hash_bits ds2) by (apply Z.pow_le_mono_r; lia).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct DR as (_ & _ & _ & (Lw & Lp & Lh & _) & _).
  assert (E1 : ds_w_size ds1 = 2 ^ ds_w_bits ds2) by congruence.
  assert (E2 : ds_hash_size ds1 = 2 ^ ds_hash_bits ds2) by congruence.
  constructor.
  - constructor; try reflexivity; try congruence.
    + exists (ds_w_bits ds2). split; [lia | exact E1].
    + lia.
  - lia.
  - congruence.
  - congruence.
  - lia.
  - lia.
  - assert (ds_strstart ds2 <= ds_window_size ds2) by exact Sl. lia.
  - assert (0 <= ds_insert ds2 <= ds_strstart ds2) by exact Ins2. lia.
  - assert (0 <= ds_high_water ds2 <= ds_window_size ds2) by exact Hw. lia.
  - exact DC.
Qed.

Theorem deq_setdict_okA : forall ds1 ds2 zc dict S p,
  (forall x, In x dict -> 0 <= x < 256) ->
  ZdRepA.dsizesA ds2 -> ZdRepA.dsk_invA ds2 S p -> DEQs ds1 ds2 ->
  snd (deflateSetDictionary_m ds1 zc dict) = snd (deflateSetDictionary_m ds2 zc dict)
  /\ DEQs (fst (deflateSetDictionary_m ds1 zc dict)) (fst (deflateSetDictionary_m ds2 zc dict)).
Proof.
  intros ds1 ds2 zc dict S p DB SZ IV DQ.
  exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdDeqDictU.deq_setdict_core ds1 ds2 zc dict _ _ DQ (sds_twinA ds1 ds2 S p DQ SZ IV) DB).
Qed.
