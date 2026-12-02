(*              (Part D, the deflate top, the early-return split,           ): ZdLib2DU's DFACTS (at SAFEU) for a call
   that takes one of deflate()'s three early returns (         ;        's DeflEarly6u): flush = Z_TREES, FINISH_STATE
   with flush <> Z_FINISH, or no room for output. The run is        's (SAFEE = DWF /\ dearly at the run state); the
   model returns the state with the call's stream (and the error message unless flush > Z_BLOCK), so every result fact
   is the input's, from srep_def's own facts. No RDI premise, any gzhead; the twin is srep_def's ds' itself. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateGz DeflateDeq
  RefDeflateRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef RefDeflatePost DeflateDeqCore
  RefDeflateEnd1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require DeflSlow6_1_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require DeflEarly6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdRepU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflPostU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflTopU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdLib2DU.
Local Open Scope Z_scope.

Lemma set_strm_twice : forall s a b, set_strm (set_strm s a) b = set_strm s b.
Proof. intros s a b. destruct s; reflexivity. Qed.

Ltac scbn := cbn [ds_status ds_pending ds_pending_out ds_wrap ds_level ds_bi_valid ds_bi_buf ds_strstart ds_lookahead
  ds_window_size ds_high_water ds_insert ds_pending_buf_size ds_w_bits ds_hash_bits ds_strategy ds_last_flush
  ds_nice_match ds_match_available ds_matches ds_block_start ds_sym_next ds_lit_bufsize ds_gzhead ds_gzindex ds_window
  ds_pending_buf ds_prev ds_head ds_w_size ds_hash_size ds_w_mask ds_hash_mask ds_hash_shift ds_strm set_strm
  set_gzhead].

(** the early model step: the state with the call's stream, and the error's message unless flush > Z_BLOCK *)
Definition erc (st f : Z) : Z :=
  if Z_BLOCK <? f then Z_STREAM_ERROR
  else if (st =? FINISH_STATE) && negb (f =? Z_FINISH) then Z_STREAM_ERROR else Z_BUF_ERROR.
Definition est (c : cstrm) (st f : Z) : cstrm :=
  if Z_BLOCK <? f then c else cset_msg c (MSG_ERR (erc st f)).

Lemma early_step : forall gzh s c f, DeflEarly6u.dearly (set_strm s c) f ->
  deflate_core_g gzh (set_strm s c) f = (set_strm s (est c (ds_status s) f), erc (ds_status s) f).
Proof.
  intros gzh s c f E. rewrite (DeflEarly6u.early_core_g gzh _ f E).
  unfold est, erc.
  replace (ds_status (set_strm s c)) with (ds_status s) by (destruct s; reflexivity).
  destruct (Z_BLOCK <? f); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)); unfold Deflate.err_return;
    rewrite set_strm_twice; replace (ds_strm (set_strm s c)) with c by (destruct s; reflexivity); reflexivity.
Qed.

Lemma DEQs_set_strm : forall s1 s2 c, ZdDeqU.DEQs s1 s2 -> ZdDeqU.DEQs (set_strm s1 c) (set_strm s2 c).
Proof.
  intros s1 s2 c (DR & HZ & R).
  split; [exact (DeflateDeqCore.set_strm_relh 0 s1 s2 c DR)|].
  (* s2b            (the flip): DEQs' second conjunct is ZdHzNewU.HZ14; set_strm writes none of its fields *)
  split; [exact (ZdHzNewU.HZ14_by s1 s2 _ _ HZ eq_refl eq_refl)|].
  unfold ZdDeqU.dcells in *. scbn. exact R.
Qed.

(** DWF from the sizes deflateInit2_ sets *)
Lemma DWF_of_sizes : forall s, ZdRepU.dsizesU s -> 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 -> DeflSlow6_1_free.DWF s.
Proof.
  intros s (Wb & Hb & Ws & _ & Hs & _ & _ & Lb & _ & LW & LP & LH & LB & _) AO.
  assert (A : 2 ^ 9 <= 2 ^ ds_w_bits s <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (B : 2 ^ 8 <= 2 ^ ds_hash_bits s <= 2 ^ 16) by (split; apply Z.pow_le_mono_r; lia).
  assert (C : 2 ^ 7 <= 2 ^ (ds_hash_bits s - 1) <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  cbn in A, B, C.
  constructor; [exact LW | exact LP | exact LH | lia | lia | lia | lia | exact AO].
Qed.

Lemma core_status : forall s1 s2, dcoreq s2 = dcoreq s1 -> ds_status s2 = ds_status s1.
Proof.
  (*           (G09 speed,     ): ds_status is the innermost of dcoreq's 45 left-nested components: 44 projections reach it,
     in place of `injection` (45 equations, 2.2 s u) *)
  intros s1 s2 E. do 44 apply (f_equal fst) in E. exact E.
Qed.

(*           (G09 speed,     ): one component of dcoreq's left-nested 45-tuple out of [K : dcoreq a = dcoreq b], as an
   equality H of that field (component k >= 2 is snd after 45 - k fst), in place of `injection` (45 equations each time) *)
Local Ltac dcq_fsts H n := lazymatch n with O => idtac | S ?k => apply (f_equal fst) in H; dcq_fsts H k end.
Local Ltac dcq_snd K n H :=
  pose proof K as H; dcq_fsts H n; apply (f_equal snd) in H; cbn [dcoreq fst snd] in H.

Theorem dfacts_early : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  ZdRepU.srep_def m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> ZdRepU.srep_at m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds ->
  (Z_BLOCK < flush \/ (ds_status ds = FINISH_STATE /\ flush <> Z_FINISH) \/ out_cap = 0) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ ZdRepU.srep_at m L HA pv z ds'' S p gh
    /\ ZdDeflTopU.dfacts ZdLib2DU.SAFEU gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD EC.
  exists ds'. split; [exact DQ|]. split; [exact SA|].
  destruct SR as (ds0 & _ & _ & R4 & LG & SY & _).   (* r17: srep_def's dsk_rdi, LAST *)
  pose proof SA as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & RG & SZ & BY & _ & _ & _ & _ & _ & _ & _ & IV).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  pose proof (core_status ds ds' (ZdTwinU.DEQs_core ds ds' DQ)) as Est.
  pose proof DQ as (DR & _ & _).
  pose proof DR as (_ & _ & _ & _ & _ & WIN & PB & SB & _).
  set (c := cstrm_of_call (mkZCall inb out_cap z)).
  assert (Ec : cs_next_in c = 0 /\ cs_avail_in c = zlength inb /\ arr_len (cs_input c) = zlength inb
               /\ cs_avail_out c = out_cap /\ cs_out_rev c = []).
  { unfold c, cstrm_of_call. cbn. rewrite arr_len_of_list. repeat split; reflexivity. }
  destruct Ec as (Eni & Eai & Eil & Eao & Eor).
  assert (DE : forall s, ds_status s = ds_status ds -> DeflEarly6u.dearly (set_strm s c) flush).
  { intros s Es. unfold DeflEarly6u.dearly. scbn. rewrite Es, Eni, Eai, Eil, Eao.
    pose proof (proj1 (RefDeflateEnd1.deflateStateCheck_ok ds) (proj1 LG)) as SO.
    unfold RefDeflateEnd1.dstatus_ok in SO. unfold DeflEarly6u.dstat_any.
    pose proof (Zle_0_nat (length inb)) as L0. unfold zlength in *.
    split; [exact SO|]. split; [lia|]. split; [reflexivity|]. split; [lia|].
    unfold Z_NO_FLUSH, Z_TREES, Z_BLOCK, Z_FINISH in *.
    destruct (Z_lt_le_dec 5 flush) as [L5|L5]; [left; lia|right].
    destruct (Z.eq_dec (ds_status ds) FINISH_STATE) as [EF|NF].
    - destruct (Z.eq_dec flush 4) as [F4|F4].
      + right. split; [lia|]. split; [right; exact F4|].
        destruct EC as [X|[(_ & X)|O0]]; [lia | exfalso; exact (X F4) | exact O0].
      + left. split; [lia|]. split; [exact EF | exact F4].
    - right. split; [lia|]. split; [left; exact NF|].
      destruct EC as [X|[(X & _)|O0]]; [lia | exfalso; exact (NF X) | exact O0]. }
  unfold ZdDeflTopU.dfacts, deflate_gm. cbv zeta. fold c.
  rewrite (early_step gzh ds c flush (DE ds eq_refl)), (early_step gzh ds' c flush (DE ds' Est)), Est.
  cbv beta iota. cbn [fst snd].
  set (E := est c (ds_status ds) flush). set (rc := erc (ds_status ds) flush).
  split.
  { (* SAFEU at the twin's run state: an early return *)
    unfold ZdLib2DU.SAFEU. right. unfold DeflEarly6u.SAFEE. split.
    - apply DWF_of_sizes; [unfold ZdRepU.dsizesU in *; scbn; exact SZ | scbn; rewrite Eao; lia].
    - apply DE. scbn. exact Est. }
  split; [scbn; reflexivity|].
  split; [exact (DEQs_set_strm ds ds' E DQ)|].
  split.
  { (* zpost_ok of the twin's result *)
    scbn. unfold RefDeflatePost.zpost_ok.
    assert (EE : cs_next_in E = cs_next_in c /\ cs_avail_in E = cs_avail_in c /\ cs_avail_out E = cs_avail_out c
                 /\ cs_out_rev E = cs_out_rev c /\ cs_total_in E = cs_total_in c /\ cs_total_out E = cs_total_out c
                 /\ cs_adler E = cs_adler c /\ cs_data_type E = cs_data_type c).
    { unfold E, est. destruct (Z_BLOCK <? flush); [repeat split; reflexivity|]. unfold cset_msg.
      repeat split; reflexivity. }
    destruct EE as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8). rewrite E1, E2, E3, E4, E5, E6, E7, E8, Eni, Eai, Eao, Eor.
    assert (Ct : cs_total_in c = zs_total_in z /\ cs_total_out c = zs_total_out z /\ cs_adler c = zs_adler z
                 /\ cs_data_type c = zs_data_type z) by (unfold c, cstrm_of_call; cbn; repeat split; reflexivity).
    destruct Ct as (Ct1 & Ct2 & Ct3 & Ct4). rewrite Ct1, Ct2, Ct3, Ct4.
    cbn [zc_strm zc_input zc_avail_out].
    assert (L0 : 0 <= zlength inb) by (unfold zlength; lia).
    assert (Z0 : zlength (@nil Z) = 0) by reflexivity. rewrite Z0.
    assert (W : wrap64 (zs_total_out z + 0) = zs_total_out z) by (rewrite Z.add_0_r; apply wrap64_id; lia).
    assert (RC : - 2 ^ 31 <= rc < 2 ^ 31)
      by (unfold rc, erc; destruct (Z_BLOCK <? flush); [| destruct (_ && _)]; unfold Z_STREAM_ERROR, Z_BUF_ERROR; lia).
    split; [lia|]. split; [lia|]. split; [exact (eq_sym W)|]. split; [lia|]. split; [constructor | exact RC]. }
  split; [unfold ZdRepU.dsk_ranges in *; scbn; exact RG|].
  split.
  { scbn. intros i Hi. rewrite <- (WIN i Hi). apply (proj1 BY).
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SZ)))))))))) as LW.
    unfold ZdRepU.dsk_inv in IV. destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
      & _ & _ & _ & HW & _).
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SZ))))))))) as WSZ.
    (*           (G09 speed,     ): ds_high_water is component 39 of dcoreq's 45 left-nested ones: snd after 6 fst, in
       place of `injection` (2.06 s u cold at cz24) *)
    assert (Eh : ds_high_water ds' = ds_high_water ds)
      by (pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K; do 6 apply (f_equal fst) in K; apply (f_equal snd) in K;
          first [exact K | exact (eq_sym K)]).
    lia. }
  pose proof SZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LBl & PBS).
  split.
  { scbn. intros i Hi. rewrite <- (PB i Hi). apply (proj2 BY).
    unfold ZdRepU.dsk_inv in IV. destruct IV as (_ & _ & _ & _ & PO & POP & _).
    (*           (G09 speed,     ): the four components lia reads, in place of `injection` (2.63 s u at load 164) *)
    pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K.
    dcq_snd K 43%nat Ebs. dcq_snd K 42%nat Epo. dcq_snd K 41%nat Epd. dcq_snd K 15%nat Elb. clear K. lia. }
  split.
  { scbn. intros i Hi. rewrite <- (SB i Hi). apply (proj2 BY).
    unfold ZdRepU.dsk_sym in SY.
    pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K.
    dcq_snd K 43%nat Ebs. dcq_snd K 15%nat Elb. dcq_snd K 14%nat Esn. dcq_snd K 13%nat Ese. dcq_snd K 41%nat Epd.
    clear K. lia. }
  split.
  { unfold ZdDeflPostU.dinv_m. scbn. unfold ZdRepU.dsk_inv in IV.
    destruct IV as (W1 & L1 & B1 & B2 & P1 & P2 & S1 & S2 & S3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H1 & I1).
    repeat split; lia. }
  split; [unfold ZdRepU.dsk_ranges4 in *; scbn; exact R4|].
  split; [unfold ZdRepU.dsk_legal, Deflate.deflateStateCheck in *; scbn; exact LG|].
  split; [unfold ZdRepU.dsk_sym in *; scbn; exact SY|].
  unfold DeflateHdrpDef.HDRP in *. scbn. exact HD.
Qed.
