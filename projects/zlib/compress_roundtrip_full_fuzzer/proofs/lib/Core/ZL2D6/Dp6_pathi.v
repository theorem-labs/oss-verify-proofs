(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* D6 wrap-any carry (                       ,                ) of rtw/ZL2D3/Dp5_pathi.v md5                                   my carried D3 / D4 modules -> ZL2D6, the patched kit cone -> W5G; wrap premises dropped by hand where marked *)
                                                                                                         
(** * ZL2D6.Dp6_pathi: deflate()'s path [ZL2D6.Dp6_path.defl_pathg5w] from the session invariant at EVERY wrapper
    (row D6): [P2g5w] = ST /\ [ZL2D6.Dp6_pat.PATG6] (raw, zlib and gzip).  Dp5_pathi (below) with: the finish at
    every wrapper ([fin_pathg5w_ok]: gzip trailer from live GzDA/Br_path), the body with status 57 (gzip header) and
    status 42 at wrap 0 (raw's first call, [dc_body_raw6]), and the invariant kept stage by stage
    ([P2g5w_fin6] .. [patg5w_core], Br_path's structure).  The zlib-only text below is Dp5_pathi's header. *)
(** ZL2D3.Dp5_pathi: [Dp4_pathi] at every flush 0..5 (row D4): deflate()'s path [Dp5_path.defl_pathg5w] from the
    session invariant.                         ,                     from Dp4_pathi.v: the flush hypothesis is 0..5;
    the block_done arm is live GzDA/Br_path's (bdone_st through [bdone_facts]: _tr_align, the empty stored block,
    CLEAR_HASH and the reset), with W5P's [fin_path] after it; deflate_slow's block state at any flush is live
    GzDA/Br_cf's [slow_frames_any].  Dp4_pathi's header follows. *)
(** ZL2D3.Dp4_pathi: deflate()'s widened path [Dp4_path.defl_pathg5w] from the session invariant (row D3)

                            (                  the path-invariant widening, image-independent).  W5P's
    [Zg_defl_pathi2] PathProofG2 / Api2 (deflate_core's path at strategy 0..1 from [P2g2] = ST /\ [PATG2]) at
    strategy 0..4: [P2g5w] = ST /\ [Dp4_pat.PATG6], every name renamed (                   ), and the block-function
    lemma [bf_g5w] rewritten after live GzDA/Br_path's [bf_g4] (all five block functions: huff_safe from
    [Hf_safe.huff_safe_intro], rle_safe from [Rl_safe.rle_safe_intro], their posts from [huff_bf_spec] /
    [rle_bf_spec], their config fields and block states from live GzDA/Br_cf).  The flushes stay 0 / 4 / 5 and the
    wrapper zlib (PATG2's wrap 1), as in W5P. *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.DeflateOverlay ubsan_halts.Z.RefDeflSlow6
  ubsan_halts.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflateRel
  ubsan_halts.Z.RefDeflSafeG ubsan_halts.Z.RefDeflSafeT ubsan_halts.Z.RefDeflSafeFB ubsan_halts.Z.RefDeflSafeLF
  ubsan_halts.Z.RefDeflSafeF ubsan_halts.Z.RefDeflSafeL0 ubsan_halts.Z.RefDeflSafeL2 ubsan_halts.Z.RefDeflSafeL3
  ubsan_halts.Z.RefDeflSafeL4 ubsan_halts.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflSafeI1
  ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI3 ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.FillWinModel
  ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.RefDeflStored2 ubsan_halts.Z.RefDeflStored4 ubsan_halts.Z.RefDeflStored5
  ubsan_halts.Z.RefDeflStored6 ubsan_halts.Z.RefDeflStored7.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.RefDeflFastM
  ubsan_halts.Z.RefDeflFast1 ubsan_halts.Z.RefDeflFast2 ubsan_halts.Z.RefDeflFast3 ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.BoundFw
  ubsan_halts.Z.BoundSlow ubsan_halts.Z.BoundPat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.DeflPat2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflProgress. (* D6:
  strategy_gzhdr_st *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5R.P.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_pathi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.W5P.P.Zg_defl_pathi2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.DA_Model Core.GzDA.Br_cf_s5
  Core.GzDA.Br_cf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Hf_safe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Rl_safe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_path. (* D6: D3's, unchanged
  (no kit cone, no wrap use) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_path.
(* D6: the gzip trailer state [put_gztrl] (Import) and the gzip header state (qualified, as live GzDA/Br_path) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.DeflGzTrl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2D6.DeflGzHdr.
(* the block_done arm's [bd_ok] unfolds to [SendModel.BINV] (hand edit after                    ) *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the block_done arm keeps the config fields (live GzDA/Br_path's lemmas, renamed) *)
Lemma bd_st_bdone5w : forall X flush, bd_st X flush = bdone_st X flush.
Proof. intros X flush. reflexivity. Qed.

Lemma CF_tr_align5w : forall s, CF (tr_align s) = CF s.
Proof.
  intros s. unfold tr_align, send_code. cbv zeta.
  rewrite (k_bi_flush CF true true keeps_CF eq_refl), !(k_send_bits CF true true keeps_CF eq_refl). reflexivity.
Qed.

Lemma CF_full_clear5w : forall T s, CF T = CF s ->
  CF (if ds_lookahead (clear_hash T) =? 0 then set_insert (set_block_start (set_strstart (clear_hash T) 0) 0) 0 else clear_hash T) = CF s.
Proof. intros T s E. rewrite clear_hash_eq. destruct (_ =? 0); exact E. Qed.

Lemma CF_bdone_noalign5w : forall s flush, flush <> Z_PARTIAL_FLUSH -> CF (bdone_st s flush) = CF s.
Proof.
  intros s flush NP. unfold bdone_st. replace (flush =? Z_PARTIAL_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact NP).
  destruct (negb (flush =? Z_BLOCK)); [|reflexivity].
  cbv zeta. pose proof (k_tr_stored_block CF true true keeps_CF eq_refl s None 0 0) as E.
  set (T := tr_stored_block s None 0 0) in *. clearbody T.
  destruct (flush =? Z_FULL_FLUSH); [|exact E].
  exact (CF_full_clear5w T s E).
Qed.

Lemma CF_bdone5w : forall s flush, CF (bdone_st s flush) = CF s.
Proof.
  intros s flush. destruct (Z.eq_dec flush Z_PARTIAL_FLUSH) as [E1|NP].
  - rewrite E1. exact (CF_tr_align5w s).
  - exact (CF_bdone_noalign5w s flush NP).
Qed.

(** D6: live GzDA/Br_path's gzip pieces, at rt292's ZL2D6.DeflGzHdr / DeflGzTrl *)
Lemma trailer_st_gz6 : forall X, ds_wrap X = 2 -> trailer_st X = put_gztrl X.
Proof. intros X W. unfold trailer_st. rewrite W. cbv iota zeta. apply gztrl_chain. Qed.

Lemma gzhdr_st_eq6 : forall s, gzhdr_st s = DeflGzHdr.gzhdr_st s.
Proof. intros s. rewrite <- DeflGzHdr.gzhdr_chain_st. reflexivity. Qed.

Lemma fwT_gzhdr6 : forall s, fwT (gzhdr_st s) = fwT s.
Proof. intros s. rewrite gzhdr_st_eq6. reflexivity. Qed.

Lemma dc_hdr_gz6 : forall X flush, ds_status X <> INIT_STATE -> dc_hdr X flush = dc_gz X flush.
Proof.
  intros X flush E1. unfold dc_hdr.
  replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact E1). reflexivity.
Qed.

Lemma dc_gz_gzip6 : forall X flush, ds_status X = GZIP_STATE ->
  dc_gz X flush =
    (let X5 := flush_pending (gzhdr_st X) in
     if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush).
Proof.
  intros X flush E. unfold dc_gz. rewrite E. change (GZIP_STATE =? GZIP_STATE) with true. cbv iota.
  rewrite deflate_gzip_header_eq. cbv zeta. destruct (negb (_ =? 0)); reflexivity.
Qed.

(** D6: a raw stream's first call: dc_body turns INIT_STATE at wrap 0 into BUSY_STATE, then skips both headers *)
Lemma dc_body_raw6 : forall X flush, ds_status X = INIT_STATE -> ds_wrap X = 0 ->
  dc_body X flush = dc_blocks (set_status X BUSY_STATE) flush.
Proof.
  intros X flush E W. unfold dc_body. rewrite E, W.
  replace (INIT_STATE =? FINISH_STATE) with false by reflexivity.
  replace (INIT_STATE =? INIT_STATE) with true by reflexivity.
  change (0 =? 0) with true. cbn [andb]. cbv iota.
  assert (EB : ds_status (set_status X BUSY_STATE) = BUSY_STATE) by reflexivity.
  rewrite (dc_hdr_gz6 _ flush ltac:(rewrite EB; unfold BUSY_STATE, INIT_STATE; lia)).
  unfold dc_gz. rewrite EB. replace (BUSY_STATE =? GZIP_STATE) with false by reflexivity. reflexivity.
Qed.

Section PathProofG5w.
  Variables (inp : list Z) (flush : Z).
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HAO : cs_avail_out c0 < 2^31.
  Hypothesis HIN : cs_input c0 = arr_of_list inp.
  Hypothesis HIL : zlength inp < 2^31.
  Hypothesis HIB : Forall (fun b => 0 <= b < 256) inp.
  Hypothesis HWS : ds_w_size s0 = 32768.
  Hypothesis HHS : ds_hash_size s0 = 32768.
  Hypothesis HLBS : ds_lit_bufsize s0 = 16384.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2g5w (s : deflate_state) : Prop := ST s /\ PATG6 s.

  Lemma Hfl5b5w : 0 <= flush <= 5.
  Proof. unfold Z_BLOCK in HFL. lia. Qed.

  Lemma P2g5w_slf : forall s v, P2g5w s -> - 2 <= v <= 5 -> P2g5w (set_last_flush s v).
  Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG6_slf s v P)]. Qed.
  Lemma P2g5w_err : forall s e, P2g5w s -> P2g5w (fst (err_return s e)).
  Proof. intros s e [H P]. split; [exact (ST_err_return c0 s0 s e H) | exact (PATG6_err s e P)]. Qed.
  Lemma P2g5w_fp : forall s, P2g5w s -> P2g5w (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
  Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG6_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  Lemma P2g5w_facts : forall X, P2g5w X ->
    0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ din_tieg inp X
    /\ ds_hash_size X = 32768 /\ ds_w_bits X = 15 /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_strstart X < 2^31
    /\ ds_w_size X = 32768 /\ ds_lit_bufsize X = 16384.
  Proof.
    intros X [[[[D XX] V] K] P].
    pose proof (sv_ain _ _ V) as A1. pose proof (sv_inlen _ _ V) as A2. pose proof (sv_nin _ _ V) as A3.
    rewrite HIN, arr_len_of_list in A2. unfold zlength in HIL, A2.
    pose proof (sv_out _ _ V) as O1. pose proof (sv_aout _ _ V) as O2. rewrite (c0_out _ HC0w) in O1. unfold zlen in O1. cbn [length Z.of_nat] in O1.
    pose proof (KV_fields _ _ K) as (Kw & Kh & Kl & _). rewrite HWS in Kw. rewrite HHS in Kh. rewrite HLBS in Kl.
    pose proof (df_wsize _ D) as E1. pose proof (df_wbits _ D) as Rw. rewrite Kw in E1.
    assert (WB : ds_w_bits X = 15) by (symmetry; apply pow2_inj_small; [lia | lia | exact E1]).
    pose proof (df_look _ D) as L1. pose proof (df_sl _ D) as L2. pose proof (df_strstart _ D) as L3. rewrite Kw in L2.
    split; [lia|]. split; [lia|]. split; [split; [rewrite (sv_input _ _ V); exact HIN| exact HIB]|].
    split; [exact Kh|]. split; [exact WB|]. split; [lia|]. split; [lia|]. split; [exact Kw| exact Kl].
  Qed.

  (** D6: the finish at every wrapper: Z_STREAM_END at once at wrap <= 0 (raw, or after the trailer), the zlib
      trailer at wrap 1 (Dp5's arm), the gzip trailer at wrap 2 (live GzDA/Br_path's [fin_pathg4_ok] arm) *)
  Lemma fin_pathg5w_ok : forall X, P2g5w X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    fin_path3 flush (dc_fin X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    pose proof (df_wrap _ D) as RW.
    destruct (P2g5w_facts X PP) as (_ & RAO & _ & _ & _ & _ & _ & _ & LBS).
    unfold fin_path3, dc_fin.
    destruct (Z.eq_dec flush Z_FINISH) as [F4|NF4].
    2:{ replace (negb (flush =? Z_FINISH)) with true by (symmetry; destruct (Z.eqb_spec flush Z_FINISH); [contradiction| reflexivity]). cbv iota.
        split; [apply ole_strm; reflexivity|]. split; [exact RW|].
        split; [intros _; reflexivity|]. split; [intros F4; contradiction|]. split; [intros F4; contradiction|]. intros F4; contradiction. }
    rewrite F4. change (negb (Z_FINISH =? Z_FINISH)) with false. cbv iota.
    destruct (Z_le_gt_dec (ds_wrap X) 0) as [WN|WP].
    - (* raw, or after the trailer *)
      replace (ds_wrap X <=? 0) with true by (symmetry; apply Z.leb_le; exact WN). cbv iota.
      split; [apply ole_strm; reflexivity|]. split; [exact RW|]. split; [intros C; contradiction|].
      split; [intros _ _; reflexivity|]. split; [intros _ WQ; lia|]. intros _ W2; lia.
    - replace (ds_wrap X <=? 0) with false by (symmetry; apply Z.leb_gt; lia).
      destruct (trailer_facts c0 X H Hp) as ((H1 & Po1 & P1) & K1 & O1 & St1 & Wr1 & Lk1).
      assert (HS1 : ST (trailer_st X)) by (split; [exact H1| rewrite K1; exact K]).
      destruct (ST_flush_pending c0 s0 HC0 (trailer_st X) HS1) as (HS2 & Hfp & Hor & Hp2 & St2 & Wr2 & Lk2 & Ai2).
      destruct (DC_flush_pending c0 (trailer_st X) HC0w H1) as (_ & _ & O2 & _).
      pose proof HS2 as [[[D2 _] _] _]. pose proof (df_pend _ D2) as Pd2.
      pose proof (sv_adler _ _ V) as RAD.
      destruct (Z.eq_dec (ds_wrap X) 2) as [W|W2].
      + (* gzip *)
        rewrite (trailer_st_gz6 X W) in *. pose proof (sv_tin _ _ V) as RTI.
        rewrite (gzip_trailer_eq X W). cbv zeta.
        split.
        { apply (ole_step _ X (flush_pending (put_gztrl X))); [exact (OUTLE_trans _ _ _ O1 O2) | rewrite fwT_flush_pending; reflexivity|].
          generalize (flush_pending (put_gztrl X)). intros s2. apply ole_strm. cbn [fst]. destruct (0 <? ds_wrap s2); [apply strm_set_wrap| reflexivity]. }
        split; [exact RW|].
        split; [intros C; contradiction|].
        split; [intros _ WQ; lia|].
        split; [intros _ _ WN2; exfalso; exact (WN2 W)|].
        intros _ _. cbv zeta.
        split; [lia|]. split; [lia|]. split; [exact RAD|]. split; [exact RTI|]. split; [exact LBS|]. split; [exact RAO|].
        split; [exact Hfp|].
        split; [rewrite Wr2, Wr1; exact W|]. split; [lia|].
        assert (W2' : 0 < ds_wrap (flush_pending (put_gztrl X))) by (rewrite Wr2, Wr1, W; lia).
        revert W2'. generalize (flush_pending (put_gztrl X)). intros s2 W2'.
        replace (0 <? ds_wrap s2) with true by (symmetry; apply Z.ltb_lt; exact W2').
        rewrite pending_set_wrap.
        split; [apply ole_strm; apply strm_set_wrap|]. split.
        * intros E. rewrite E. reflexivity.
        * intros E. replace (ds_pending s2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
      + (* zlib *)
        rewrite (trailer_st_put_adler X W2) in *.
        rewrite deflate_trailer_eq, (trailer_st_put_adler X W2). cbv zeta.
        split.
        { apply (ole_step _ X (flush_pending (put_adler X))); [exact (OUTLE_trans _ _ _ O1 O2)| rewrite fwT_flush_pending; apply fwT_put_adler|].
          generalize (flush_pending (put_adler X)). intros s2. apply ole_strm. cbn [fst]. destruct (0 <? ds_wrap s2); [apply strm_set_wrap| reflexivity]. }
        split; [exact RW|].
        split; [intros C; contradiction|].
        split; [intros _ WQ; lia|].
        split; [|intros _ W; contradiction].
        intros _ _ _. cbv zeta.
        split; [lia|]. split; [lia|]. split; [exact RAD|]. split; [exact LBS|]. split; [exact RAO|]. split; [exact Hfp|].
        split; [rewrite Wr2; exact Wr1|]. split; [lia|].
        assert (W2' : 0 < ds_wrap (flush_pending (put_adler X))) by (rewrite Wr2, Wr1; lia).
        revert W2'. generalize (flush_pending (put_adler X)). intros s2 W2'.
        replace (0 <? ds_wrap s2) with true by (symmetry; apply Z.ltb_lt; exact W2').
        rewrite pending_set_wrap.
        split; [apply ole_strm; apply strm_set_wrap|]. split.
        * intros E. rewrite E. reflexivity.
        * intros E. replace (ds_pending s2 =? 0) with false by (symmetry; apply Z.eqb_neq; exact E). reflexivity.
  Qed.

  (** the block function, all five (live GzDA/Br_path's [bf_g4] at W5P's flushes 0 / 4 / 5: block_done only at
      Z_BLOCK) *)
  Lemma bf_g5w : forall X, P2g5w X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := run_compress_func X flush in
    BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH)
    /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
    /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush)
    /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush)
    /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> fast_safe X flush)
    /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> slow_safe X flush).
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g5w_facts X PP) as (_ & _ & _ & HSZ & _ & _ & _ & WS & LBS).
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl5b5w]).
    cbv zeta. rewrite run_compress_func_dmode.
    pose proof (dmode_range X) as Hm. pose proof (df_level _ D) as Lv.
    assert (DM : (dmode X = 0 <-> ds_level X = 0)
                 /\ (dmode X = 1 <-> ds_level X <> 0 /\ ds_strategy X = Z_HUFFMAN_ONLY)
                 /\ (dmode X = 2 <-> ds_level X <> 0 /\ ds_strategy X <> Z_HUFFMAN_ONLY /\ ds_strategy X = Z_RLE)
                 /\ (dmode X = 3 <-> ds_level X <> 0 /\ ds_strategy X <> Z_HUFFMAN_ONLY /\ ds_strategy X <> Z_RLE /\ ds_level X <= 3)
                 /\ (dmode X = 4 <-> ds_level X <> 0 /\ ds_strategy X <> Z_HUFFMAN_ONLY /\ ds_strategy X <> Z_RLE /\ 3 < ds_level X)).
    { unfold dmode, Z_HUFFMAN_ONLY, Z_RLE.
      destruct (Z.eqb_spec (ds_level X) 0); [lia|].
      destruct (Z.eqb_spec (ds_strategy X) 2); [lia|].
      destruct (Z.eqb_spec (ds_strategy X) 3); [lia|].
      destruct (Z.leb_spec (ds_level X) 3); lia. }
    destruct DM as (DM0 & DM1 & DM2 & DM3 & DM4).
    destruct (Z.eq_dec (dmode X) 0) as [M|M].
    { rewrite M. destruct (stored_bf_spec c0 X flush PRE M) as [_ POST].
      split; [exact POST|]. split; [apply CF_stored|]. split; [intros BD; exact (sto_bstate X flush BD)|].
      split.
      { intros _. split.
        + apply (SI_st_entry c0 X HC0 X). split; [exact H|]. split; [reflexivity|]. split; [exact M|]. split; [exact Hst0|]. split; [apply OUTLE_refl| exact Hp].
        + rewrite (df_pbs _ D), LBS. reflexivity. }
      apply DM0 in M. split; [intros C; exfalso; lia|]. split; [intros C; exfalso; lia|].
      split; [intros C; exfalso; lia| intros C; exfalso; lia]. }
    destruct (Z.eq_dec (dmode X) 1) as [M1|M1].
    { rewrite M1. destruct (huff_bf_spec FB_CALL_ok c0 X flush PRE M1) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_huff|]. split; [intros BD; exact (huff_bstate _ X flush SAFE BD)|].
      destruct (proj1 DM1 M1) as [L0 SH].
      split; [intros C; contradiction|].
      split; [intros _ _; exact (huff_safe_intro c0 X flush PRE M1 WS HSZ)|].
      split; [intros _ SR; exfalso; unfold Z_HUFFMAN_ONLY, Z_RLE in *; lia|].
      split; [intros _ N; contradiction| intros _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 2) as [M2|M2].
    { rewrite M2. destruct (rle_bf_spec FB_CALL_ok c0 X flush PRE M2) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_rle|]. split; [intros BD; exact (rle_bstate _ X flush SAFE BD)|].
      destruct (proj1 DM2 M2) as (L0 & NH & SR).
      split; [intros C; contradiction|].
      split; [intros _ SH; contradiction|].
      split; [intros _ _; exact (rle_safe_intro c0 X flush PRE M2 WS HSZ)|].
      split; [intros _ _ N; contradiction| intros _ _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 3) as [M3|M3].
    { replace (dmode X) with 3 by exact (eq_sym M3).
      destruct (fast_bf_spec FB_CALL_ok c0 X flush PRE M3) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_fast|]. split; [intros BD; exact (fast_bstate X flush SAFE BD)|].
      destruct (proj1 DM3 M3) as (L0 & NH & NR & L3).
      split; [intros C; contradiction|]. split; [intros _ SH; contradiction|]. split; [intros _ SR; contradiction|].
      split; [intros _ _ _; exact SAFE| intros C; exfalso; lia]. }
    assert (M4 : dmode X = 4) by lia.
    replace (match dmode X with 0 => deflate_stored X flush | 1 => deflate_huff X flush | 2 => deflate_rle X flush
             | 3 => deflate_fast X flush | _ => deflate_slow X flush end) with (deflate_slow X flush) by (rewrite M4; reflexivity).
    destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M4) as [SAFE POST].
    pose proof (slow_frames_any c0 X flush FB_CALL_ok PRE M4) as [ECF BD].
    split; [exact POST|]. split; [exact ECF|]. split; [exact BD|].
    destruct (proj1 DM4 M4) as (L0 & NH & NR & L4).
    split; [intros C; contradiction|]. split; [intros _ SH; contradiction|]. split; [intros _ SR; contradiction|].
    split; [intros C; exfalso; lia| intros _ _ _; exact SAFE].
  Qed.

  Lemma deflate_blocks_unfold5w : forall X,
    deflate_blocks X flush =
      if blk_cond X flush then
        (let '(s, bstate) := run_compress_func X flush in
         let s := if block_state_eqb bstate finish_started || block_state_eqb bstate finish_done then set_status s FINISH_STATE else s in
         if block_state_eqb bstate need_more || block_state_eqb bstate finish_started then
           (if Z.eqb (cs_avail_out (ds_strm s)) 0 then set_last_flush s (-1) else s, Some Z_OK)
         else if block_state_eqb bstate block_done then
           (let s' := bdone_st s flush in
            let s' := flush_pending s' in
            if Z.eqb (cs_avail_out (ds_strm s')) 0 then (set_last_flush s' (-1), Some Z_OK) else (s', None))
         else (s, None))
      else (X, None).
  Proof. intros X. reflexivity. Qed.

  Lemma P2g5w_blocks : forall X, P2g5w X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2g5w (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite deflate_blocks_unfold5w.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{ cbn [fst snd]. split; [exact PP|]. intros _. split; [exact Hp|]. intros Hf.
        unfold blk_cond in Hcond. apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
        - exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
        - destruct (Z.eqb_spec (ds_status X) FINISH_STATE); [assumption | discriminate C3]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    destruct (bf_g5w X PP Hp Hst0) as (POST & ECF & BD & _).
    revert POST ECF BD. generalize (run_compress_func X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG6_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG6 (set_status s1 FINISH_STATE)) by (apply PATG6_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2g5w_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & _).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      pose proof (PATG6_CF _ _ (CF_bdone5w s1 flush) P1) as Pb.
      destruct (P2g5w_fp _ (conj HSb Pb)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2g5w_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]|].
        intros F4. exfalso. exact (NF4 F4).
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2g5w_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
      + split; [exact (conj HS2 PP2) | intros E; discriminate E].
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_intror eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      assert (Pd2 : ds_pending (set_status s1 FINISH_STATE) = ds_pending s1) by reflexivity.
      assert (St2 : ds_status (set_status s1 FINISH_STATE) = FINISH_STATE) by reflexivity.
      revert HS2 P1f Pd2 St2. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2 Pd2 St2.
      cbn [fst snd]. split; [exact (conj HS2 PP2)|]. intros _. split; [rewrite Pd2; exact (Pfd eq_refl) | intros _; exact St2].
  Qed.

  (** deflate_blocks' block_done arm (live GzDA/Br_path's [bd_arm4], at W5P's [fin_path]) *)
  Lemma bd_arm5w : forall s1 (R : deflate_state * Z), P2g5w s1 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    flush <> Z_FINISH ->
    R = (let '(s, r) := if Z.eqb (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0
                        then (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), Some Z_OK)
                        else (flush_pending (bdone_st s1 flush), None) in
         match r with Some rc => (s, rc) | None => dc_fin s flush end) ->
    ole R s1
    /\ (bd_ok s1 flush /\ fp_ok (bd_st s1 flush) /\ ds_lit_bufsize (bd_st s1 flush) = 16384
        /\ ole R (flush_pending (bd_st s1 flush))
        /\ 0 <= cs_avail_out (ds_strm (flush_pending (bd_st s1 flush))) < 2^31
        /\ (cs_avail_out (ds_strm (flush_pending (bd_st s1 flush))) = 0 -> R = (set_last_flush (flush_pending (bd_st s1 flush)) (-1), 0))
        /\ (cs_avail_out (ds_strm (flush_pending (bd_st s1 flush))) <> 0 -> fin_path3 flush R (flush_pending (bd_st s1 flush)))).
  Proof.
    intros s1 R PP1 Hp1 Hma1 NF4 ER. rewrite (bd_st_bdone5w s1 flush).
    assert (E0 : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) = 0 -> R = (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), 0)).
    { intros A. rewrite ER, A. reflexivity. }
    assert (E1 : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) <> 0 -> R = dc_fin (flush_pending (bdone_st s1 flush)) flush).
    { intros A. rewrite ER. replace (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A). reflexivity. }
    clear ER.
    pose proof PP1 as [HS1 P1]. pose proof HS1 as [H1 K1]. pose proof H1 as [[D1 _] _].
    destruct (P2g5w_facts s1 PP1) as (_ & _ & _ & HSZ1 & _ & RLA1 & _ & _ & LBS1).
    destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & B3 & _ & _ & R1 & R2).
    assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2; exact K1]).
    pose proof (PATG6_CF _ _ (CF_bdone5w s1 flush) P1) as Pb.
    destruct (ST_flush_pending c0 s0 HC0 _ HSb) as (_ & Hfp & Hor & _).
    destruct (P2g5w_fp _ (conj HSb Pb)) as [PPf _].
    destruct (P2g5w_facts _ (conj HSb Pb)) as (_ & _ & _ & _ & _ & _ & _ & _ & LBSb).
    destruct (P2g5w_facts _ PPf) as (_ & RAOf & _).
    destruct (DC_flush_pending c0 (bdone_st s1 flush) HC0w B1) as (_ & _ & O2 & _).
    assert (O12 : OUTLE s1 (flush_pending (bdone_st s1 flush))) by exact (OUTLE_trans _ _ _ (OUTLE_strm _ _ B3) O2).
    assert (F12 : fwT (flush_pending (bdone_st s1 flush)) = fwT s1)
      by (rewrite fwT_flush_pending; exact (fwT_of_CF _ _ (CF_bdone5w s1 flush))).
    assert (BDOK : bd_ok s1 flush).
    { pose proof (df_bi _ D1) as Bi. rewrite LBS1 in R1, R2. unfold bd_ok, BINV.
      split; [intros F; split; [lia | specialize (R1 F); lia]|].
      split; [intros F1 F2; split; [lia | specialize (R2 F1 F2); lia]|].
      intros _. split; [exact HSZ1 | exact RLA1]. }
    assert (FP : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) <> 0 ->
                 fin_path3 flush R (flush_pending (bdone_st s1 flush))).
    { intros A. rewrite (E1 A). apply (fin_pathg5w_ok _ PPf); [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction] | intros F; contradiction]. }
    assert (OL3 : ole R (flush_pending (bdone_st s1 flush))).
    { destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [A|A].
      - rewrite (E0 A). apply ole_strm. reflexivity.
      - exact (proj1 (FP A)). }
    split; [exact (ole_step _ s1 _ O12 F12 OL3)|].
    split; [exact BDOK|]. split; [exact Hfp|]. split; [exact LBSb|]. split; [exact OL3|]. split; [exact RAOf|].
    split; [exact E0 | exact FP].
  Qed.

  Lemma blocks_pathg5w_ok : forall X, P2g5w X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    blocks_pathg5w inp flush (dc_blocks X flush) X.
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g5w_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (RST : 0 <= ds_status X < 1000) by (destruct (pg6_st _ P) as [E|[E|[E|E]]]; rewrite E; unfold INIT_STATE, GZIP_STATE, BUSY_STATE, FINISH_STATE; lia).
    pose proof (P2g5w_blocks X PP Hp Hfin) as PB. cbv zeta in PB.
    unfold blocks_pathg5w, dc_blocks.
    rewrite deflate_blocks_unfold5w in PB |- *.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{
        cbn [fst snd] in PB. destruct PB as [_ PB2]. destruct (PB2 eq_refl) as [_ Hf].
        pose proof (fin_pathg5w_ok X PP Hp Hf) as FP.
        split; [exact (proj1 FP)|]. split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
        split; [intros HH; discriminate HH|]. split; [intros _; exact FP| exact (df_wrap _ D)]. } (* 1.4: blocks_pathg5w's appended wrap range (        round B) *)
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_g5w X PP Hp Hst0) as (POST & ECF & BD & SAFE0 & SAFEH & SAFER & SAFEF & SAFE4).
    pose proof (PATG6_level X D P) as LV. pose proof (PATG6_strategy X P) as SG. (* D6: no wrap conjunct *)
    revert POST ECF BD PB. generalize (run_compress_func X flush). intros [s1 bst] POST ECF BD PB.
    cbn [fst snd] in POST, ECF, BD, PB |- *. cbv beta iota zeta in PB |- *.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG6_CF _ _ ECF P) as P1. pose proof (fwT_of_CF _ _ ECF) as FT1.
    destruct (P2g5w_facts s1 (conj HS1 P1)) as (_ & RAO1 & _ & _ & _ & _ & _ & _ & LBS1).
    split.
    {   apply (ole_step _ X s1 O1 FT1).
      destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
      - apply ole_strm. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
        exact (proj1 (bd_arm5w s1 _ (conj HS1 P1) Hp1 Hma1 NF4 eq_refl)).
      - apply ole_strm. rewrite strm_set_status. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
        exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (fin_pathg5w_ok _ PP2 Hp2 Hf2))). }
    split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
    split; [|split; [intros HH; discriminate HH| exact (df_wrap _ D)]]. intros _. (* 1.4: blocks_pathg5w's appended wrap range (        round B) *)
    split; [exact LV|]. split; [exact SG|]. split; [exact TIE|].
    split; [exact WS|]. split; [exact HSZ|]. split; [exact LBS|]. split; [exact RAO|].
    split; [exact SAFE0|]. split; [exact SAFEH|]. split; [exact SAFER|]. split; [exact SAFEF|]. split; [exact SAFE4|].
    destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
    -
      split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
      pose proof (bd_arm5w s1 _ (conj HS1 P1) Hp1 Hma1 NF4 eq_refl) as [OL1 BA].
      split; [exact OL1|]. split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros E; discriminate E|].
      intros _. exact BA.
    -
      rewrite ?strm_set_status. split; [apply ole_strm; destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _ E; rewrite E; reflexivity|].
      split; [intros _ E; replace (cs_avail_out (ds_strm s1) =? 0) with false by (symmetry; apply Z.eqb_neq; exact E); reflexivity|].
      split; [intros E; discriminate E|]. intros E; discriminate E.
    -
      cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
      pose proof (fin_pathg5w_ok _ PP2 Hp2 Hf2) as FP.
      rewrite ?strm_set_status. split; [exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 FP))|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _; exact FP|]. intros E; discriminate E.
  Qed.

  Lemma dc_hdr_skip5w : forall X, ds_status X <> INIT_STATE -> ds_status X <> GZIP_STATE -> dc_hdr X flush = dc_blocks X flush.
  Proof.
    intros X E1 E2. unfold dc_hdr, dc_gz.
    replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact E1).
    replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E2). reflexivity.
  Qed.

  (** D6: deflate()'s body at every wrapper: statuses 666 and 113 as Dp5's; 57 writes the gzip header (live
      GzDA/Br_path's [body_pathg4_ok] arm); 42 at wrap 0 goes to the blocks as BUSY_STATE ([dc_body_raw6]); 42 at
      wrap 1 writes the zlib header (Dp5's arm) *)
  Lemma body_pathg5w_ok : forall X, P2g5w X -> ds_pending X = 0 -> body_pathg5w inp flush (dc_body X flush) X.
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g5w_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (HST : ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) by exact (pg6_st _ P).
    unfold body_pathg5w. rewrite <- (gzhdr_st_eq6 X).
    destruct (Z.eq_dec (ds_status X) 666) as [E6|N6].
    -
      assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false) by (rewrite E6; reflexivity).
      unfold dc_body. rewrite E4.
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN].
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite A0; cbn; rewrite andb_false_r; reflexivity).
        rewrite (dc_hdr_skip5w X ltac:(rewrite E6; discriminate) ltac:(rewrite E6; discriminate)).
        pose proof (blocks_pathg5w_ok X PP Hp (fun _ => A0)) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ C; contradiction|]. split; [intros _ _; exact BP|].
        split; [intros C; rewrite E6 in C; discriminate C|]. split; [intros C; rewrite E6 in C; discriminate C|].
        split; [intros C; rewrite E6 in C; discriminate C|]. intros C; rewrite E6 in C; discriminate C.
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with true
          by (rewrite E6; replace (cs_avail_in (ds_strm X) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN); reflexivity).
        split; [apply (ole_err X Z_BUF_ERROR Z_BUF_ERROR)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros _ _; reflexivity|]. split; [intros _ C; contradiction|].
        split; [intros C; rewrite E6 in C; discriminate C|]. split; [intros C; rewrite E6 in C; discriminate C|].
        split; [intros C; rewrite E6 in C; discriminate C|]. intros C; rewrite E6 in C; discriminate C.
    -
      assert (NF : ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) = false)
        by (replace (ds_status X =? FINISH_STATE) with false by (symmetry; apply Z.eqb_neq; exact N6); reflexivity).
      destruct (Z.eq_dec (ds_status X) 113) as [E1|N1].
      + assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false) by (rewrite E1; reflexivity).
        unfold dc_body. rewrite E4, NF.
        rewrite (dc_hdr_skip5w X ltac:(rewrite E1; discriminate) ltac:(rewrite E1; discriminate)).
        pose proof (blocks_pathg5w_ok X PP Hp (fun C => False_ind _ (N6 C))) as BP.
        split; [exact (proj1 BP)|]. split; [exact HST|]. split; [exact RAI|].
        split; [intros C; contradiction|]. split; [intros C; contradiction|].
        split; [intros _; exact BP|].
        split; [intros C; rewrite E1 in C; discriminate C|]. split; [intros C; rewrite E1 in C; discriminate C|].
        intros C; rewrite E1 in C; discriminate C.
      + destruct (Z.eq_dec (ds_status X) 57) as [E57|N57].
        * (* gzip: status 57 writes the gzip header *)
          assert (E : ds_status X = GZIP_STATE) by exact E57.
          assert (NI : ds_status X <> INIT_STATE) by (rewrite E57; discriminate).
          assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false) by (rewrite E57; reflexivity).
          unfold dc_body. rewrite E4, NF.
          destruct (hdr_gzip c0 s0 HC0 Hs0 D0 X HS Hp E) as (HOK & HSz & Stz & Horz & Aiz & Lkz & Wrz).
          destruct (gzhdr_facts c0 X H Hp E) as ((H1 & _ & _) & K1 & O1 & _).
          destruct (DC_flush_pending c0 (gzhdr_st X) HC0w H1) as (_ & _ & O2 & _).
          assert (Pz : PATG6 (flush_pending (gzhdr_st X))).
          { assert (SGz : ds_strategy (flush_pending (gzhdr_st X)) = ds_strategy X).
            { destruct (CF4_proj _ _ (CF_CF4 _ _ (CF_flush_pending (gzhdr_st X)))) as (_ & E2 & _ & _).
              rewrite E2. apply RefDeflProgress.strategy_gzhdr_st. }
            pose proof (PATG6_live X P ltac:(rewrite E57; discriminate)) as WL.
            constructor.
            - rewrite SGz. exact (pg6_strat _ P).
            - left. rewrite Wrz. exact WL.
            - right; right; left. exact Stz.
            - intros C. rewrite Stz in C. discriminate C.
            - intros C. rewrite Stz in C. discriminate C. }
          destruct HOK as (_ & _ & _ & FPOK & HOK2). cbv zeta in HOK2. destruct HOK2 as (_ & RP5 & _).
          pose proof (df_level _ D) as RLV. pose proof (pg6_strat _ P) as RSG. pose proof (df_gzhead _ D) as RGZ.
          rewrite (dc_hdr_gz6 X flush NI), (dc_gz_gzip6 X flush E). cbv zeta.
          assert (BPK : ds_pending (flush_pending (gzhdr_st X)) = 0 ->
                        blocks_pathg5w inp flush (dc_blocks (flush_pending (gzhdr_st X)) flush) (flush_pending (gzhdr_st X))).
          { intros P0. apply (blocks_pathg5w_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
          assert (FW5 : fwT (flush_pending (gzhdr_st X)) = fwT X) by (rewrite fwT_flush_pending; apply fwT_gzhdr6).
          revert O2 Stz RP5 BPK FW5. generalize (flush_pending (gzhdr_st X)). intros X5 O2 Stz RP5 BPK FW5.
          assert (OL5 : ole (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush) X5).
          { destruct (Z.eqb_spec (ds_pending X5) 0) as [P0|PN]; cbn [negb].
            - exact (proj1 (BPK P0)).
            - apply ole_strm. reflexivity. }
          split; [exact (ole_step _ X X5 (OUTLE_trans _ _ _ O1 O2) FW5 OL5)|].
          split; [exact HST|]. split; [exact RAI|].
          split; [intros C; contradiction|]. split; [intros C; contradiction|]. split; [intros C; contradiction|].
          split; [intros C; exfalso; exact (NI C)|]. split; [intros C; exfalso; exact (NI C)|].
          intros _.
          split; [exact RGZ|]. split; [exact RLV|]. split; [exact RSG|].
          split; [lia|]. split; [lia|]. split; [exact LBS|]. split; [exact RAO|]. split; [exact FPOK|].
          split; [exact Stz|]. split; [exact RP5|]. split; [exact OL5|].
          split.
          -- intros PN. replace (ds_pending X5 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). reflexivity.
          -- intros P0. rewrite P0. cbn [negb Z.eqb]. exact (BPK P0).
        * assert (E42 : ds_status X = 42) by lia.
          assert (E : ds_status X = INIT_STATE) by exact E42.
          destruct (Z.eq_dec (ds_wrap X) 0) as [W0|WN0].
          -- (* raw: INIT_STATE at wrap 0 becomes BUSY_STATE, then the blocks *)
             rewrite (dc_body_raw6 X flush E W0).
             assert (HSb : ST (set_status X BUSY_STATE)).
             { destruct (DC_set_status c0 X BUSY_STATE H ltac:(unfold BUSY_STATE; lia) ltac:(intros WL; lia)
                           ltac:(intros C; unfold BUSY_STATE, FINISH_STATE in C; lia)) as (H2 & K2 & _).
               split; [exact H2 | rewrite K2; exact K]. }
             pose proof (PATG6_busy X P ltac:(rewrite E42; unfold FINISH_STATE; lia)) as Pb.
             assert (BF : ds_status (set_status X BUSY_STATE) <> FINISH_STATE)
               by (change (ds_status (set_status X BUSY_STATE)) with BUSY_STATE; unfold BUSY_STATE, FINISH_STATE; lia).
             pose proof (blocks_pathg5w_ok (set_status X BUSY_STATE) (conj HSb Pb) Hp (fun C => False_ind _ (BF C))) as BP.
             split; [exact (ole_step _ X (set_status X BUSY_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 BP))|].
             split; [exact HST|]. split; [exact RAI|].
             split; [intros C; contradiction|]. split; [intros C; contradiction|]. split; [intros C; contradiction|].
             split; [intros _ _; exact BP|].
             split; [intros _ C; contradiction|].
             intros C; rewrite E42 in C; discriminate C.
          -- (* zlib: Dp5's arm *)
             assert (W1 : ds_wrap X = 1) by (destruct (pg6_init _ P E) as [W|W]; [contradiction| exact W]).
             assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false)
               by (replace (ds_wrap X =? 0) with false by (symmetry; apply Z.eqb_neq; exact WN0); apply andb_false_r).
             unfold dc_body. rewrite E4, NF.
             destruct (hdr_zlib c0 s0 HC0 Hs0 D0 X HS Hp E) as (HOK & HSz & Stz & Horz & Aiz & Lkz & Wrz).
             destruct (zhdr_facts c0 X H Hp E) as ((H1 & _ & _) & K1 & O1 & _).
             destruct (DC_flush_pending c0 (zhdr_st X) HC0w H1) as (_ & _ & O2 & _).
             assert (Pz : PATG6 (flush_pending (zhdr_st X))).
             { apply (PATG6_CF _ _ (CF_flush_pending (zhdr_st X))). destruct (PF_zhdr_pre X) as (t & Et & Pt). rewrite Et.
               apply PATG6_busy; [exact (PATG6_PF _ _ Pt P)|].
               pose proof (PF_fields _ _ Pt) as (_ & _ & (Est & _) & _). rewrite Est, E42. unfold FINISH_STATE. lia. }
             destruct HOK as (_ & _ & _ & FPOK & HOK2). cbv zeta in HOK2. destruct HOK2 as (_ & RP5 & _).
             pose proof (sv_adler _ _ V) as RAD. pose proof (df_level _ D) as RLV. pose proof (PATG6_strategy X P) as RSG.
             unfold dc_hdr. replace (ds_status X =? INIT_STATE) with true by (symmetry; apply Z.eqb_eq; exact E).
             rewrite deflate_zlib_header_eq. cbv zeta.
             assert (BPK : ds_pending (flush_pending (zhdr_st X)) = 0 -> blocks_pathg5w inp flush (dc_blocks (flush_pending (zhdr_st X)) flush) (flush_pending (zhdr_st X))).
             { intros P0. apply (blocks_pathg5w_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
             assert (EGZ : dc_gz (flush_pending (zhdr_st X)) flush = dc_blocks (flush_pending (zhdr_st X)) flush).
             { unfold dc_gz. rewrite Stz. reflexivity. }
             assert (FW5 : fwT (flush_pending (zhdr_st X)) = fwT X) by (rewrite fwT_flush_pending; apply fwT_zhdr_g).
             revert O2 Stz RP5 BPK EGZ FPOK FW5. generalize (flush_pending (zhdr_st X)). intros X5 O2 Stz RP5 BPK EGZ FPOK FW5.
             assert (OL5 : ole (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush) X5).
             { destruct (Z.eqb_spec (ds_pending X5) 0) as [P0|PN]; cbn [negb].
               - exact (proj1 (BPK P0)).
               - apply ole_strm. reflexivity. }
             assert (ER : (let '(s, r) := if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Some Z_OK) else (X5, None) in
                           match r with Some rc => (s, rc) | None => dc_gz s flush end)
                          = (if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush)).
             { destruct (negb (ds_pending X5 =? 0)); [reflexivity| exact EGZ]. }
             rewrite ER.
             split; [exact (ole_step _ X X5 (OUTLE_trans _ _ _ O1 O2) FW5 OL5)|].
             split; [exact HST|]. split; [exact RAI|].
             split; [intros C; contradiction|]. split; [intros C; contradiction|]. split; [intros C; contradiction|].
             split; [intros _ C; contradiction|].
             split; [|intros C; rewrite E42 in C; discriminate C].
             intros _ _.
             split; [exact W1|]. split; [exact WB|]. split; [exact RLV|]. split; [exact RSG|]. split; [exact RSS|].
             split; [lia|]. split; [lia|]. split; [exact LBS|]. split; [exact RAD|]. split; [exact RAO|]. split; [exact FPOK|].
             split; [exact Stz|]. split; [exact RP5|]. split; [exact OL5|].
             split.
             ++ intros PN. replace (ds_pending X5 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). reflexivity.
             ++ intros P0. rewrite P0. cbn [negb Z.eqb]. exact (BPK P0).
  Qed.

  Theorem defl_pathg5w_ok : P2g5w s0 -> defl_pathg5w inp flush (deflate_core s0 flush) s0.
  Proof.
    intros PP. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g5w_facts s0 PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    pose proof Hfl5b5w as Hfl.
    pose proof (sv_nin _ _ V) as N1. pose proof (sv_inlen _ _ V) as N2. rewrite HIN, arr_len_of_list in N2. unfold zlength in N2.
    pose proof (df_lf _ D) as RLF. pose proof (df_pend _ D) as (Pd1 & Pd2 & Pd3). rewrite LBS in Pd3.
    unfold defl_pathg5w. cbv zeta. rewrite deflate_core_eq.
    replace (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)) with false
      by (rewrite (df_status _ D); unfold Z_BLOCK; replace (5 <? flush) with false by (symmetry; apply Z.ltb_ge; lia);
          replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).  (* live GzDA/Br_path's, hand edit *)
    match goal with |- _ /\ ?T => assert (REST : T) end.
    2:{ split; [|exact REST]. destruct REST as (_ & _ & _ & PERR & POK).
        destruct (Z.eq_dec (ds_status s0) 666) as [E6|N6]; [destruct (Z.eq_dec flush 4) as [F4|F4]|].
        2:{ rewrite (PERR (conj E6 F4)). apply ole_err. }
        all: (assert (NE : ~ (ds_status s0 = 666 /\ flush <> 4)) by (intros [C1 C2]; first [exact (C2 F4)| exact (N6 C1)]));
             destruct (POK NE) as (_ & _ & _ & _ & EBUF & PGO);
             (destruct (Z.eq_dec (cs_avail_out (ds_strm s0)) 0) as [A0|AN]; [rewrite (EBUF A0); apply ole_err|]);
             destruct (PGO AN) as [PG1 PG2];
             (destruct (Z.eq_dec (ds_pending s0) 0) as [P0|PN];
              [ destruct (PG2 P0) as [RK1 RK2];
                destruct ((cs_avail_in (ds_strm s0) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)) eqn:ERK;
                [ assert (RK : rank_err s0 flush)
                    by (apply andb_true_iff in ERK as [ERK E3]; apply andb_true_iff in ERK as [E1 E2];
                        split; [apply Z.eqb_eq; exact E1|]; split; [apply Z.leb_le; exact E2|]; intros F; rewrite F in E3; discriminate E3);
                  rewrite (RK1 RK); exact (ole_step _ s0 (set_last_flush s0 flush) (OUTLE_strm _ _ eq_refl) eq_refl (ole_err _ _ _))
                | assert (NRK : ~ rank_err s0 flush)
                    by (intros (R1 & R2 & R3); apply andb_false_iff in ERK; destruct ERK as [ERK|E3];
                        [ apply andb_false_iff in ERK; destruct ERK as [E1|E2]; [apply Z.eqb_neq in E1; contradiction| apply Z.leb_gt in E2; lia]
                        | destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [contradiction| discriminate E3] ]);
                  exact (ole_step _ s0 (set_last_flush s0 flush) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (RK2 NRK))) ]
              | pose proof (PG1 PN) as PG; cbv zeta in PG; destruct PG as (_ & _ & OL2 & _);
                destruct (DC_flush_pending c0 (set_last_flush s0 flush) HC0w (proj1 (proj1 (P2g5w_slf s0 flush PP ltac:(lia))))) as (_ & _ & O2 & _);
                exact (ole_step _ s0 (flush_pending (set_last_flush s0 flush)) (OUTLE_trans _ _ _ (OUTLE_strm _ _ eq_refl) O2)
                         (eq_trans (fwT_flush_pending _) eq_refl) OL2) ]). }
    split; [exact (pg6_st _ P)|]. split; [exact RAI|]. split; [lia|].
    split.
    { intros [E6 F4]. replace ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)) with true; [reflexivity|].
      rewrite E6. destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [exfalso; exact (F4 F)| reflexivity]. }
    intros NE.
    replace ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)) with false.
    2:{ symmetry. apply andb_false_iff. destruct (Z.eqb_spec (ds_status s0) FINISH_STATE) as [E|E]; [right|left; reflexivity].
        destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [reflexivity|]. exfalso. apply NE. split; [exact E| exact F]. }
    split; [exact RAO|]. split; [exact RLF|]. split; [lia|]. split; [exact LBS|].
    split.
    { intros A0. rewrite A0. reflexivity. }
    intros AN. replace (cs_avail_out (ds_strm s0) =? 0) with false by (symmetry; apply Z.eqb_neq; exact AN).
    pose proof (P2g5w_slf s0 flush PP ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    change (cs_avail_in (ds_strm (set_last_flush s0 flush))) with (cs_avail_in (ds_strm s0)).
    split.
    -
      intros PN. replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). cbn [negb].
      destruct (P2g5w_fp _ PP1) as [PPf Hor].
      destruct (ST_flush_pending c0 s0 HC0 _ (proj1 PP1)) as (_ & FPOK & _).
      assert (RST2 : 0 <= ds_status (flush_pending (set_last_flush s0 flush)) < 1000)
        by (destruct (pg6_st _ (proj2 PPf)) as [E|[E|[E|E]]]; rewrite E; unfold INIT_STATE, GZIP_STATE, BUSY_STATE, FINISH_STATE; lia).
      assert (BPK : cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush))) <> 0 ->
                    body_pathg5w inp flush (dc_body (flush_pending (set_last_flush s0 flush)) flush) (flush_pending (set_last_flush s0 flush))).
      { intros A2. apply (body_pathg5w_ok _ PPf). destruct Hor as [X0|X0]; [exact X0| contradiction]. }
      revert RST2 BPK. generalize (flush_pending (set_last_flush s0 flush)). intros s2 RST2 BPK.
      split; [exact FPOK|]. split; [exact RST2|].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s2)) 0) as [A2|A2].
      + split; [apply ole_strm; reflexivity|].
        split; [intros _; reflexivity| intros C; contradiction].
      + split; [exact (proj1 (BPK A2))|]. split; [intros C; contradiction| intros _; exact (BPK A2)].
    -
      intros P0. rewrite P0. cbn [Z.eqb negb].
      destruct ((cs_avail_in (ds_strm s0) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)) eqn:ERK.
      + split; [intros _; reflexivity|]. intros NR. exfalso. apply NR.
        apply andb_true_iff in ERK as [ERK E3]. apply andb_true_iff in ERK as [E1 E2].
        split; [apply Z.eqb_eq; exact E1|]. split; [apply Z.leb_le; exact E2|].
        intros F. rewrite F in E3. discriminate E3.
      + split.
        * intros (R1 & R2 & R3). exfalso.
          apply andb_false_iff in ERK. destruct ERK as [ERK|E3].
          -- apply andb_false_iff in ERK. destruct ERK as [E1|E2]; [apply Z.eqb_neq in E1; contradiction| apply Z.leb_gt in E2; lia].
          -- destruct (Z.eqb_spec flush Z_FINISH) as [F|F]; [contradiction| discriminate E3].
        * intros _. apply (body_pathg5w_ok _ PP1). exact P0.
  Qed.

  (** D6: the invariant kept, stage by stage over Z_defl_path's decomposition (live GzDA/Br_path's [patg4_core]
      structure), at every wrapper *)
  Lemma P2g5w_fin6 : forall X, P2g5w X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    P2g5w (fst (dc_fin X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_fin.
    destruct (negb (flush =? Z_FINISH)) eqn:Ef; [exact PP|].
    assert (Hf : flush = Z_FINISH) by (destruct (Z.eqb_spec flush Z_FINISH); [assumption | discriminate Ef]).
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw]; [exact PP|].
    destruct PP as [HS P].
    pose proof (proj2 (finish_stage c0 s0 HC0 Hs0 D0 X flush HS Hp Hfl5b5w Hfin) Hf Hw) as HT.
    revert HT. rewrite deflate_trailer_eq. cbv zeta.
    assert (Pt : PATG6 (flush_pending (trailer_st X)))
      by (apply (PATG6_CF _ _ (CF_flush_pending (trailer_st X))); exact (PATG6_PF _ _ (PF_trailer X) P)).
    assert (St : ds_status (flush_pending (trailer_st X)) = FINISH_STATE).
    { pose proof (PF_fields _ _ (PF_flush_pending (trailer_st X))) as (_ & _ & (E1 & _) & _).
      pose proof (PF_fields _ _ (PF_trailer X)) as (_ & _ & (E2 & _) & _). rewrite E1, E2. exact (Hfin Hf). }
    assert (Wt : 0 < ds_wrap (flush_pending (trailer_st X))).
    { pose proof (PF_fields _ _ (PF_flush_pending (trailer_st X))) as (_ & (_ & _ & _ & _ & _ & _ & _ & E1) & _).
      pose proof (PF_fields _ _ (PF_trailer X)) as (_ & (_ & _ & _ & _ & _ & _ & _ & E2) & _). rewrite E1, E2. exact Hw. }
    revert Pt St Wt. generalize (flush_pending (trailer_st X)). intros s8 Pt St Wt.
    replace (0 <? ds_wrap s8) with true by (symmetry; apply Z.ltb_lt; exact Wt). cbv iota. cbn [fst]. intros HT.
    split; [exact HT | exact (PATG6_wrapneg s8 Pt St Wt)].
  Qed.

  Lemma P2g5w_dcblocks6 : forall X, P2g5w X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2g5w (fst (dc_blocks X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_blocks.
    destruct (P2g5w_blocks X PP Hp Hfin) as [PP7 Hr7]. cbv zeta in PP7, Hr7.
    destruct (deflate_blocks X flush) as [s7 r7]. cbn [fst snd] in PP7, Hr7.
    destruct r7 as [rc|]; [exact PP7|]. destruct (Hr7 eq_refl) as [Hp7 Hfin7].
    exact (P2g5w_fin6 s7 PP7 Hp7 Hfin7).
  Qed.

  Lemma P2g5w_dcgz6 : forall X, P2g5w X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2g5w (fst (dc_gz X flush)).
  Proof.
    intros X PP Hp Hfin.
    destruct (Z.eq_dec (ds_status X) GZIP_STATE) as [E|E].
    2:{ unfold dc_gz. replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E).
        exact (P2g5w_dcblocks6 X PP Hp Hfin). }
    pose proof PP as [HS P].
    destruct (hdr_gzip c0 s0 HC0 Hs0 D0 X HS Hp E) as (_ & HSz & Stz & _ & _ & _ & Wrz).
    assert (Pz : PATG6 (flush_pending (gzhdr_st X))).
    { assert (SGz : ds_strategy (flush_pending (gzhdr_st X)) = ds_strategy X).
      { destruct (CF4_proj _ _ (CF_CF4 _ _ (CF_flush_pending (gzhdr_st X)))) as (_ & E2 & _ & _).
        rewrite E2. apply RefDeflProgress.strategy_gzhdr_st. }
      pose proof (PATG6_live X P ltac:(rewrite E; discriminate)) as WL.
      constructor.
      - rewrite SGz. exact (pg6_strat _ P).
      - left. rewrite Wrz. exact WL.
      - right; right; left. exact Stz.
      - intros C. rewrite Stz in C. discriminate C.
      - intros C. rewrite Stz in C. discriminate C. }
    rewrite (dc_gz_gzip6 X flush E). cbv zeta.
    destruct (Z.eqb_spec (ds_pending (flush_pending (gzhdr_st X))) 0) as [P0|PN]; cbn [negb fst].
    - apply P2g5w_dcblocks6; [exact (conj HSz Pz) | exact P0 | intros C; rewrite Stz in C; discriminate C].
    - apply P2g5w_slf; [exact (conj HSz Pz) | lia].
  Qed.

  Lemma P2g5w_dchdr6 : forall X, P2g5w X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2g5w (fst (dc_hdr X flush)).
  Proof.
    intros X PP Hp Hfin.
    destruct (Z.eq_dec (ds_status X) INIT_STATE) as [E|E].
    2:{ rewrite (dc_hdr_gz6 X flush E). exact (P2g5w_dcgz6 X PP Hp Hfin). }
    pose proof PP as [HS P].
    destruct (hdr_zlib c0 s0 HC0 Hs0 D0 X HS Hp E) as (_ & HSz & Stz & _).
    assert (Pz : PATG6 (flush_pending (zhdr_st X))).
    { apply (PATG6_CF _ _ (CF_flush_pending (zhdr_st X))). destruct (PF_zhdr_pre X) as (t & Et & Pt). rewrite Et.
      apply PATG6_busy; [exact (PATG6_PF _ _ Pt P)|].
      pose proof (PF_fields _ _ Pt) as (_ & _ & (Est & _) & _). rewrite Est, E. unfold INIT_STATE, FINISH_STATE. lia. }
    unfold dc_hdr. replace (ds_status X =? INIT_STATE) with true by (symmetry; apply Z.eqb_eq; exact E).
    rewrite deflate_zlib_header_eq. cbv zeta.
    destruct (Z.eqb_spec (ds_pending (flush_pending (zhdr_st X))) 0) as [P0|PN]; cbn [negb fst].
    - apply P2g5w_dcgz6; [exact (conj HSz Pz) | exact P0 | intros C; rewrite Stz in C; discriminate C].
    - apply P2g5w_slf; [exact (conj HSz Pz) | lia].
  Qed.

  Lemma P2g5w_dcbody6 : forall X, P2g5w X -> ds_pending X = 0 -> P2g5w (fst (dc_body X flush)).
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K].
    destruct (Z.eq_dec (ds_status X) INIT_STATE) as [E|NI].
    - destruct (Z.eq_dec (ds_wrap X) 0) as [W0|WN0].
      + (* raw: INIT_STATE at wrap 0 becomes BUSY_STATE *)
        rewrite (dc_body_raw6 X flush E W0).
        assert (HSb : ST (set_status X BUSY_STATE)).
        { destruct (DC_set_status c0 X BUSY_STATE H ltac:(unfold BUSY_STATE; lia) ltac:(intros WL; lia)
                      ltac:(intros C; unfold BUSY_STATE, FINISH_STATE in C; lia)) as (H2 & K2 & _).
          split; [exact H2 | rewrite K2; exact K]. }
        pose proof (PATG6_busy X P ltac:(rewrite E; unfold INIT_STATE, FINISH_STATE; lia)) as Pb.
        assert (BF : ds_status (set_status X BUSY_STATE) <> FINISH_STATE)
          by (change (ds_status (set_status X BUSY_STATE)) with BUSY_STATE; unfold BUSY_STATE, FINISH_STATE; lia).
        exact (P2g5w_dcblocks6 (set_status X BUSY_STATE) (conj HSb Pb) Hp (fun C => False_ind _ (BF C))).
      + unfold dc_body.
        replace ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) with false
          by (replace (ds_wrap X =? 0) with false by (symmetry; apply Z.eqb_neq; exact WN0); symmetry; apply andb_false_r).
        replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite E; reflexivity).
        apply P2g5w_dchdr6; [exact PP | exact Hp | intros C; rewrite E in C; discriminate C].
    - unfold dc_body.
      replace ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) with false
        by (replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact NI); reflexivity).
      destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) eqn:Efa; [apply P2g5w_err; exact PP|].
      apply P2g5w_dchdr6; [exact PP | exact Hp|].
      intros E. rewrite E in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0); [assumption | discriminate Efa].
  Qed.

  Theorem patg5w_core : P2g5w s0 -> P2g5w (fst (deflate_core s0 flush)).
  Proof.
    intros PP0. pose proof Hfl5b5w as Hfl. rewrite deflate_core_eq.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)); [exact PP0|].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply P2g5w_err; exact PP0|].
    destruct (cs_avail_out (ds_strm s0) =? 0); [apply P2g5w_err; exact PP0|].
    pose proof (P2g5w_slf s0 flush PP0 ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    destruct (Z.eq_dec (ds_pending s0) 0) as [P0|PN].
    - replace (ds_pending s0 =? 0) with true by (symmetry; apply Z.eqb_eq; exact P0). change (negb true) with false. cbv iota.
      destruct ((cs_avail_in (ds_strm (set_last_flush s0 flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s0))
                && negb (flush =? Z_FINISH)).
      + pose proof (P2g5w_err _ Z_BUF_ERROR PP1) as PE. revert PE.
        destruct (err_return (set_last_flush s0 flush) Z_BUF_ERROR) as [s' rc']. intros PE. exact PE.
      + apply P2g5w_dcbody6; [exact PP1 | exact P0].
    - replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). change (negb false) with true. cbv iota.
      destruct (P2g5w_fp _ PP1) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush)))) 0) as [Ea|Ea]; cbn [fst].
      + apply P2g5w_slf; [exact PPf | lia].
      + apply P2g5w_dcbody6; [exact PPf | destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]].
  Qed.
End PathProofG5w.

Section Api5w.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis P : PATG6 ds.
  Hypothesis HWS : ds_w_size ds = 32768.
  Hypothesis HHS : ds_hash_size ds = 32768.
  Hypothesis HLBS : ds_lit_bufsize ds = 16384.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let c0 := cstrm_of_call zc.
  Let d0 := set_strm ds c0.

  Lemma api5w_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc Hzc). Qed.
  Lemma api5w_DC0 : DC c0 d0. Proof. split; [apply DD_set_strm; exact HDD | subst d0 c0; apply SV_entry; exact Hzc]. Qed.
  Lemma api5w_P2g : P2g5w c0 d0 d0. Proof. split; [split; [exact api5w_DC0| reflexivity]| exact (PATG6_set_strm ds c0 P)]. Qed.

  Theorem defl_pathg5w_intro : defl_pathg5w (zc_input zc) flush (deflate_core d0 flush) d0.
  Proof.
    destruct Hzc as (_ & _ & _ & HB).
    apply (defl_pathg5w_ok (zc_input zc) flush c0 d0 api5w_HC0 eq_refl (proj1 (proj1 api5w_DC0)) HFL).
    - exact HAO. - reflexivity. - exact HIL. - exact HB. - exact HWS. - exact HHS. - exact HLBS. - exact api5w_P2g.
  Qed.

  Theorem deflate_core_P2g5w : PATG6 (fst (deflate_core d0 flush)) /\ RefDeflSafeI4.ST c0 d0 (fst (deflate_core d0 flush)).
  Proof.
    destruct Hzc as (_ & _ & _ & HB).
    destruct (patg5w_core (zc_input zc) flush c0 d0 api5w_HC0 eq_refl (proj1 (proj1 api5w_DC0)) HFL HAO eq_refl HIL HB HWS HHS HLBS api5w_P2g) as [A B].
    split; [exact B| exact A].
  Qed.
End Api5w.
