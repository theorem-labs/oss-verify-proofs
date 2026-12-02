(*         (Part D unit E, cell E17,           ): the DEQ congruence rows of the small deflate calls that read or write
   only scalars DREL keeps equal (ledger DEQ_deflateSmall, DEQ_deflateGetDictionary), stated exactly as             's
   ZdLiftU takes them as Section hypotheses (DEQ_PEND, DEQ_BOUND, DEQ_GETDICT, DEQ_TUNE, DEQ_SETHEADER):
   - deflatePending / deflateBound read core scalars only: equal results;
   - deflateGetDictionary reads the window below strstart + lookahead, which the call's guard puts below high_water
     (ZdDeqU r3: a premise, no longer in DEQs), where DREL makes the twins' windows agree: equal results;
   - deflateTune / deflateSetHeader set core scalars only: equal codes, and the new states are twins again. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface GzHeader DeflateState Trees DeflateLz Deflate DeflateInvHash DeflateSetters DeflateApi2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqLz DeflateDeqCore.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require Import ZdDeqU ZdDeqBaseU.
#[local] Opaque arr_fill arr_blit arr_upd arr_slice arr_init arr_of_list.
Import ListNotations.
Local Open Scope Z_scope.

(** ** the DREL parts *)

Lemma tune_rel : forall hb s1 s2 g l n c, DRELh hb s1 s2 ->
  snd (deflateTune_m s1 g l n c) = snd (deflateTune_m s2 g l n c)
  /\ DRELh hb (fst (deflateTune_m s1 g l n c)) (fst (deflateTune_m s2 g l n c))
  /\ sfs (fst (deflateTune_m s1 g l n c)) = sfs s1 /\ ds_prev (fst (deflateTune_m s2 g l n c)) = ds_prev s2.
Proof.
  intros hb s1 s2 g l n c DR. unfold deflateTune_m. rewrite (deflateStateCheck_rel _ _ _ DR).
  destruct (deflateStateCheck s1); cbv zeta; cbn [fst snd].
  - split; [reflexivity|]. split; [exact DR | split; reflexivity].
  - split; [reflexivity|]. split; [| split; reflexivity].
    apply set_max_chain_length_relh, set_nice_match_relh, set_max_lazy_match_relh, set_good_match_relh. exact DR.
Qed.

Lemma sethdr_rel : forall hb s1 s2 hid, DRELh hb s1 s2 ->
  snd (deflateSetHeader_m s1 hid) = snd (deflateSetHeader_m s2 hid)
  /\ DRELh hb (fst (deflateSetHeader_m s1 hid)) (fst (deflateSetHeader_m s2 hid))
  /\ sfs (fst (deflateSetHeader_m s1 hid)) = sfs s1 /\ ds_prev (fst (deflateSetHeader_m s2 hid)) = ds_prev s2.
Proof.
  intros hb s1 s2 hid DR. unfold deflateSetHeader_m. rewrite (deflateStateCheck_rel _ _ _ DR).
  assert (Wr : ds_wrap s2 = ds_wrap s1) by (pose proof (proj1 DR) as C; unfold dcoreq in C; congruence).
  rewrite Wr. destruct (deflateStateCheck s1 || negb (ds_wrap s1 =? 2)); cbn [fst snd].
  - split; [reflexivity|]. split; [exact DR | split; reflexivity].
  - split; [reflexivity|]. split; [apply set_gzhead_relh; exact DR | split; reflexivity].
Qed.

(** ** the rows *)

Theorem deq_pend_ok : forall ds1 ds2, DEQs ds1 ds2 -> deflatePending_m ds1 = deflatePending_m ds2.
Proof.
  intros ds1 ds2 (DR & _). unfold deflatePending_m. rewrite (deflateStateCheck_rel _ _ _ DR).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  destruct (deflateStateCheck ds1); [reflexivity|]. congruence.
Qed.

(* zlib 1.4 (                 ): the same row fact for DeflateApi2.deflatePending14_m (ZdLiftU / ZdLiftP's DEQ_PEND
   names the 1.4 row now; deq_pend_ok stays for its other citers) *)
Theorem deq_pend14_ok : forall ds1 ds2, DEQs ds1 ds2 -> deflatePending14_m ds1 = deflatePending14_m ds2.
Proof.
  intros ds1 ds2 (DR & _). unfold deflatePending14_m. rewrite (deflateStateCheck_rel _ _ _ DR).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  replace (ds_pending ds1) with (ds_pending ds2) by congruence.
  replace (ds_bi_valid ds1) with (ds_bi_valid ds2) by congruence.
  reflexivity.
Qed.

Theorem deq_bound_ok : forall gzh ds1 ds2 slen, DEQs ds1 ds2 -> deflateBound_gm gzh ds1 slen = deflateBound_gm gzh ds2 slen.
Proof.
  intros gzh ds1 ds2 slen (DR & _). unfold deflateBound_gm. rewrite (deflateStateCheck_rel _ _ _ DR).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  replace (ds_wrap ds2) with (ds_wrap ds1) by congruence.
  replace (ds_gzhead ds2) with (ds_gzhead ds1) by congruence.
  replace (ds_strstart ds2) with (ds_strstart ds1) by congruence.
  replace (ds_w_bits ds2) with (ds_w_bits ds1) by congruence.
  replace (ds_hash_bits ds2) with (ds_hash_bits ds1) by congruence.
  replace (ds_level ds2) with (ds_level ds1) by congruence.
  reflexivity.
Qed.

Theorem deq_getdict_ok : forall ds1 ds2, ds_strstart ds1 + ds_lookahead ds1 <= ds_high_water ds1 -> DEQs ds1 ds2 ->
  deflateGetDictionary_m ds1 = deflateGetDictionary_m ds2.
Proof.
  intros ds1 ds2 HW (DR & _). unfold deflateGetDictionary_m. rewrite (deflateStateCheck_rel _ _ _ DR).
  pose proof (proj1 DR) as C. unfold dcoreq in C. injection C; intros.
  replace (ds_strstart ds2) with (ds_strstart ds1) by congruence.
  replace (ds_lookahead ds2) with (ds_lookahead ds1) by congruence.
  replace (ds_w_size ds2) with (ds_w_size ds1) by congruence.
  destruct (deflateStateCheck ds1); [reflexivity|].
  cbv zeta. f_equal. destruct DR as (_ & _ & _ & _ & _ & W & _).
  symmetry. apply (agree_slice _ _ _ _ _ _ W); lia.
Qed.

(** r16 (GZE in DEQs): a call that keeps status and gzindex keeps the twins' gzindex agreement *)
Local Ltac gze_keep_by DQ :=
  let GZ := fresh "GZ" in pose proof DQ as (_ & _ & _ & _ & _ & _ & _ & GZ);
  apply (deq_gze_keep _ _ _ _ GZ); cbv [deflateTune_m deflateSetHeader_m];
  repeat match goal with |- context [if ?c then _ else _] => destruct c end; reflexivity.

Theorem deq_tune_ok : forall ds1 ds2 good lazy nice chain, DEQs ds1 ds2 ->
  snd (deflateTune_m ds1 good lazy nice chain) = snd (deflateTune_m ds2 good lazy nice chain)
  /\ DEQs (fst (deflateTune_m ds1 good lazy nice chain)) (fst (deflateTune_m ds2 good lazy nice chain)).
Proof.
  intros ds1 ds2 good lazy nice chain DQ. destruct (tune_rel 0 ds1 ds2 good lazy nice chain (proj1 DQ)) as (R & DR & E & P).
  split; [exact R | apply (DEQs_by _ _ _ _ DQ DR E P); gze_keep_by DQ].
Qed.

Theorem deq_setheader_ok : forall ds1 ds2 hid, DEQs ds1 ds2 ->
  snd (deflateSetHeader_m ds1 hid) = snd (deflateSetHeader_m ds2 hid)
  /\ DEQs (fst (deflateSetHeader_m ds1 hid)) (fst (deflateSetHeader_m ds2 hid)).
Proof.
  intros ds1 ds2 hid DQ. destruct (sethdr_rel 0 ds1 ds2 hid (proj1 DQ)) as (R & DR & E & P).
  split; [exact R | apply (DEQs_by _ _ _ _ DQ DR E P); gze_keep_by DQ].
Qed.
