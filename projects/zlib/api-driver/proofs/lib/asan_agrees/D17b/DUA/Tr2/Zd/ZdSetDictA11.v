(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdSetDictA11.v by           's relabel_a1 + repath_a1 (base md5         ); no hand edit; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
(*              (ASan deflate): DEQ_deflateSetDictionary in the A representation's terms.        's
   ZdDeqDictU.deq_setdict_core with ds1's shape (SDS) read from the twin's dsizesA / dsk_invA: U's sds_twin with the
   model conjuncts at their dsk_invA positions (7 strstart >= 0, 8 lookahead, 9 strstart <= window_size,
   32 high_water, 33 insert). Image-free. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore DeflateDeqBits DeflateDeqLz2 TreeModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Zd Require Import ZdDeqDictU1 ZdDeqDictU2 ZdDeqDictU3 ZdDeqDictU4.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdDeqDictU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA.
Import ListNotations.
Local Open Scope Z_scope.

(** ds1's shape from the twin's dsizesA / dsk_invA, moved through DREL; the cell ranges from DEQs *)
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
  exact (ZdDeqDictU.deq_setdict_core ds1 ds2 zc dict _ _ DQ (sds_twinA ds1 ds2 S p DQ SZ IV) DB).
Qed.
