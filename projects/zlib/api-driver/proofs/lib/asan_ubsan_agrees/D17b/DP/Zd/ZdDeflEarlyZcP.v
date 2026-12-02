(*              (Part D, C1,           ): the zc twin (HK_ZC = f_zcalloc, f_zcfree, header 0) of                     , written by                   for C1 (deflate_stmtU at srep_def_h HK_ZC). NEW. The original header follows. *)
(*              (Part D, ZD2_P, the early-return split,           ): ZdLib2DP's DFACTS (at SAFEP) for a call that takes
   one of deflate()'s three early returns (       's DeflEarly6p): flush = Z_TREES, FINISH_STATE with flush <> Z_FINISH,
   or no room for output. The P twin of                                  the run is        's (SAFEE = DWF /\ dearly at
   the run state); the model returns the state with the call's stream (and the error message unless flush > Z_BLOCK),
   so every result fact is the input's, from srep_def's own facts. No RDI premise, any gzhead; the twin is srep_def's
   ds' itself. The model-level helpers (erc, est, DEQs_set_strm, core_status) are ZdDeflEarlyU's. NEW. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface GzHeader DeflateState DeflateGz DeflateDeq
  RefDeflateRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Deflate DeflateHdrpDef RefDeflatePost DeflateDeqCore
  RefDeflateEnd1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require DeflSlow6_1p DeflEarly6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdTwinU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdDeflEarlyU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP ZdDeflPostP ZdDeflTopP ZdLib2DP.
Local Open Scope Z_scope.

Ltac scbn := cbn [ds_status ds_pending ds_pending_out ds_wrap ds_level ds_bi_valid ds_bi_buf ds_strstart ds_lookahead
  ds_window_size ds_high_water ds_insert ds_pending_buf_size ds_w_bits ds_hash_bits ds_strategy ds_last_flush
  ds_nice_match ds_match_available ds_matches ds_block_start ds_sym_next ds_lit_bufsize ds_gzhead ds_gzindex ds_window
  ds_pending_buf ds_prev ds_head ds_w_size ds_hash_size ds_w_mask ds_hash_mask ds_hash_shift ds_strm set_strm
  set_gzhead].

(** the early model step on P's dearly: the state with the call's stream, and the error's message unless
    flush > Z_BLOCK *)
(*     speed (             , PROOF-ONLY): read one field equation out of a tuple equation (dcoreq's 45 fields) by
   f_equal fst / snd, not by `injection` (1.4-2.1 s per use on this tuple) *)
Local Ltac r30_pget H :=
  lazymatch goal with
  | |- ?l = ?r =>
    lazymatch type of H with
    | l = r => exact H
    | r = l => exact (eq_sym H)
    | (_, l) = (_, r) => exact (f_equal snd H)
    | (_, r) = (_, l) => exact (eq_sym (f_equal snd H))
    | (_, _) = (_, _) =>
        let H' := fresh "R30P" in
        pose proof (f_equal fst H) as H'; cbn [fst] in H'; clear H; r30_pget H'
    end
  end.
(* ... and all field equations at once (what `injection H; intros` gives), for a following lia *)
Local Ltac r30_psplit H :=
  lazymatch type of H with
  | (_, _) = (_, _) =>
      let A := fresh "R30A" in let B := fresh "R30B" in
      pose proof (f_equal fst H) as A; pose proof (f_equal snd H) as B; cbn [fst snd] in A, B; clear H; r30_psplit A
  | _ => idtac
  end.

Lemma early_stepP : forall gzh s c f, DeflEarly6p.dearly (set_strm s c) f ->
  deflate_core_g gzh (set_strm s c) f
  = (set_strm s (ZdDeflEarlyU.est c (ds_status s) f), ZdDeflEarlyU.erc (ds_status s) f).
Proof.
  intros gzh s c f E. rewrite (DeflEarly6p.early_core_g gzh _ f E).
  unfold ZdDeflEarlyU.est, ZdDeflEarlyU.erc.
  replace (ds_status (set_strm s c)) with (ds_status s) by (destruct s; reflexivity).
  destruct (Z_BLOCK <? f); [reflexivity|].
  destruct ((ds_status s =? FINISH_STATE) && negb (f =? Z_FINISH)); unfold Deflate.err_return;
    rewrite ZdDeflEarlyU.set_strm_twice; replace (ds_strm (set_strm s c)) with c by (destruct s; reflexivity);
    reflexivity.
Qed.

(** P's DWF from the sizes deflateInit2_ sets *)
Lemma DWF_of_sizesP : forall s, ZdRepP.dsizesP s -> 0 <= cs_avail_out (ds_strm s) < 2 ^ 32 -> DeflSlow6_1p.DWF s.
Proof.
  intros s (Wb & Hb & Ws & _ & Hs & _ & _ & Lb & _ & LW & LP & LH & LB & _) AO.
  assert (A : 2 ^ 9 <= 2 ^ ds_w_bits s <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  assert (B : 2 ^ 8 <= 2 ^ ds_hash_bits s <= 2 ^ 16) by (split; apply Z.pow_le_mono_r; lia).
  assert (C : 2 ^ 7 <= 2 ^ (ds_hash_bits s - 1) <= 2 ^ 15) by (split; apply Z.pow_le_mono_r; lia).
  cbn in A, B, C.
  constructor; [exact LW | exact LP | exact LH | lia | lia | lia | lia | exact AO].
Qed.

Theorem dfacts_earlyP : forall (m : word -> option byte) L HA pv (z : zstrm) ds ds' S p gh (gzh : gz_header)
    (inb : list Z) out_cap flush,
  (ZdRepP.srep_def_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds -> ZdDeqU.DEQs ds ds' -> (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds' S p gh ->
  Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2^31 -> 0 <= out_cap < 2^31 -> Z_NO_FLUSH <= flush <= Z_TREES ->
  DeflateHdrpDef.HDRP gzh ds ->
  (Z_BLOCK < flush \/ (ds_status ds = FINISH_STATE /\ flush <> Z_FINISH) \/ out_cap = 0) ->
  exists ds'' : deflate_state, ZdDeqU.DEQs ds ds'' /\ (ZdRepP.srep_at_hz AddrP.f_zcalloc AddrP.f_zcfree 0) m L HA pv z ds'' S p gh
    /\ ZdDeflTopP.dfacts ZdLib2DP.SAFEP gzh ds ds'' gh (mkZCall inb out_cap z) flush.
Proof.
  intros m L HA pv z ds ds' S p gh gzh inb out_cap flush SR DQ SA BYR IL OC FL HD EC.
  exists ds'. split; [exact DQ|]. split; [exact SA|].
  destruct SR as (ds0 & _ & _ & R4 & LG & SY & _).   (* r17: srep_def's dsk_rdi, LAST *)
  pose proof SA as (ZS & _ & _ & _ & _ & _ & _ & _ & _ & RG & SZ & BY & _ & _ & _ & _ & _ & _ & _ & IV).
  destruct ZS as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & TI & TO & ADR & DT & _).
  pose proof (ZdDeflEarlyU.core_status ds ds' (ZdTwinU.DEQs_core ds ds' DQ)) as Est.
  pose proof DQ as (DR & _ & _).
  pose proof DR as (_ & _ & _ & _ & _ & WIN & PB & SB & _).
  set (c := cstrm_of_call (mkZCall inb out_cap z)).
  assert (Ec : cs_next_in c = 0 /\ cs_avail_in c = zlength inb /\ arr_len (cs_input c) = zlength inb
               /\ cs_avail_out c = out_cap /\ cs_out_rev c = []).
  { unfold c, cstrm_of_call. cbn. rewrite arr_len_of_list. repeat split; reflexivity. }
  destruct Ec as (Eni & Eai & Eil & Eao & Eor).
  assert (DE : forall s, ds_status s = ds_status ds -> DeflEarly6p.dearly (set_strm s c) flush).
  { intros s Es. unfold DeflEarly6p.dearly. scbn. rewrite Es, Eni, Eai, Eil, Eao.
    pose proof (proj1 (RefDeflateEnd1.deflateStateCheck_ok ds) (proj1 LG)) as SO.
    unfold RefDeflateEnd1.dstatus_ok in SO. unfold DeflEarly6p.dstat_any.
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
  unfold ZdDeflTopP.dfacts, deflate_gm. cbv zeta. fold c.
  rewrite (early_stepP gzh ds c flush (DE ds eq_refl)), (early_stepP gzh ds' c flush (DE ds' Est)), Est.
  cbv beta iota. cbn [fst snd].
  set (E := ZdDeflEarlyU.est c (ds_status ds) flush). set (rc := ZdDeflEarlyU.erc (ds_status ds) flush).
  split.
  { (* SAFEP at the twin's run state: an early return *)
    unfold ZdLib2DP.SAFEP. right. unfold DeflEarly6p.SAFEE. split.
    - apply DWF_of_sizesP; [unfold ZdRepP.dsizesP in *; scbn; exact SZ | scbn; rewrite Eao; lia].
    - apply DE. scbn. exact Est. }
  split; [scbn; reflexivity|].
  split; [exact (ZdDeflEarlyU.DEQs_set_strm ds ds' E DQ)|].
  split.
  { (* zpost_ok of the twin's result *)
    scbn. unfold RefDeflatePost.zpost_ok.
    assert (EE : cs_next_in E = cs_next_in c /\ cs_avail_in E = cs_avail_in c /\ cs_avail_out E = cs_avail_out c
                 /\ cs_out_rev E = cs_out_rev c /\ cs_total_in E = cs_total_in c /\ cs_total_out E = cs_total_out c
                 /\ cs_adler E = cs_adler c /\ cs_data_type E = cs_data_type c).
    { unfold E, ZdDeflEarlyU.est. destruct (Z_BLOCK <? flush); [repeat split; reflexivity|]. unfold cset_msg.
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
      by (unfold rc, ZdDeflEarlyU.erc; destruct (Z_BLOCK <? flush); [| destruct (_ && _)];
          unfold Z_STREAM_ERROR, Z_BUF_ERROR; lia).
    split; [lia|]. split; [lia|]. split; [exact (eq_sym W)|]. split; [lia|]. split; [constructor | exact RC]. }
  split; [unfold ZdRepP.dsk_ranges in *; scbn; exact RG|].
  split.
  { scbn. intros i Hi. rewrite <- (WIN i Hi). apply (proj1 BY).
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SZ)))))))))) as LW.
    unfold ZdRepP.dsk_inv in IV. destruct IV as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _
      & _ & _ & _ & HW & _).
    pose proof (proj1 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 (proj2 SZ))))))))) as WSZ.
    assert (Eh : ds_high_water ds' = ds_high_water ds)
      by (pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K; unfold dcoreq in K; r30_pget K).
    lia. }
  pose proof SZ as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & LBl & PBS).
  split.
  { scbn. intros i Hi. rewrite <- (PB i Hi). apply (proj2 BY).
    unfold ZdRepP.dsk_inv in IV. destruct IV as (_ & _ & _ & _ & PO & POP & _).
    pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K. unfold dcoreq in K. r30_psplit K. lia. }
  split.
  { scbn. intros i Hi. rewrite <- (SB i Hi). apply (proj2 BY).
    unfold ZdRepP.dsk_sym in SY.
    pose proof (ZdTwinU.DEQs_core ds ds' DQ) as K. unfold dcoreq in K. r30_psplit K. lia. }
  split.
  { unfold ZdDeflPostP.dinv_m. scbn. unfold ZdRepP.dsk_inv in IV.
    destruct IV as (W1 & L1 & B1 & B2 & P1 & P2 & S1 & S2 & S3 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H1 & I1).
    repeat split; lia. }
  split; [unfold ZdRepP.dsk_ranges4 in *; scbn; exact R4|].
  split; [unfold ZdRepP.dsk_legal, Deflate.deflateStateCheck in *; scbn; exact LG|].
  split; [unfold ZdRepP.dsk_sym in *; scbn; exact SY|].
  unfold DeflateHdrpDef.HDRP in *. scbn. exact HD.
Qed.
