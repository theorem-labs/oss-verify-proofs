(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * W5BC.G.Zg_defl_pathBrB6: deflate()'s path on the both image [Zg_defl_path4B.defl_pathgB4] from the invariant
    [P2gB6] = ST /\ [ZL2D6.Dp6_pat.PATG6], at every wrapper (raw, zlib, gzip) and every geometry; and DPATHG at B
    (mmap-port           ,           s2;               's witness and route of        /       ).

    [Zg_defl_pathBrB] (        8b1cd9fa) proves the same predicate from [P2g4] = ST /\ GzDA.Br_pat's [PATG4], gzio's
    own stream (wrap 2 only, no INIT_STATE).  Here the pattern is [PATG6], which also admits raw (wrap 0) and zlib
    (wrap 1) streams and INIT_STATE (status 42), so the arms that were vacuous under [PATG4] are proved as
    [ZL2D6.Dp6_pathiG2] proves them at A:
    - [fin_pathB6_ok]: the finish at wrap <= 0, the zlib trailer at wrap 1 and the gzip trailer at wrap 2;
    - [body_pathgB6_ok]: status 42 at wrap 0 (the raw stream's first call becomes BUSY_STATE, [dc_body_rawB6]) and
      status 42 at wrap 1 (the zlib header, [hdr_zlib]); the gzip header at status 57 keeps [PATG6].
    Every other lemma is [Zg_defl_pathBrB]'s with [P2g4] -> [P2gB6] and the [PATG4] lemmas -> [PATG6] ones; [bf_gB6]
    keeps B's UBSan conjuncts word for word (they come from the call invariant ST, not from the pattern).
    [Zg_defl_pathBrB]'s lemmas outside its section are used as they are.

    [defl_pathgB4_intro6] is Dp6_pathiG2's [defl_pathG_intro] at B: a between-call state with the kit's [DD] and
    [PATG6], at its own geometry ([geoR] from [dwf] by [ZG_drepGs.geoR_of_geo]).  [defl_pathgB4_dinvq6G] is DPATHG,
    the Section hypothesis of ZL2W/RtDeflBXJK (bx-r4), from M0J.Dinv6G's [dinvq6G], as A's
    W5AC/G/DAA_DPathG.defl_pathgA4_dinvq6G.  Pure Gallina; no axiom. *)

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
  ubsan_halts.Z.FlushBlockModel ubsan_halts.Z.SendModel ubsan_halts.Z.RefDeflFastM ubsan_halts.Z.RefDeflFast1
  ubsan_halts.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.BoundFw
  ubsan_halts.Z.BoundSlow ubsan_halts.Z.BoundPat ubsan_halts.Z.DeflPat2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflProgress.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.P.Z_defl_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zg_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zg_fast_fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.BOBB.Zg_defl_pathi.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDA.Br_cf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_pathi2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_gztrlB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BC.G.Zg_defl_gzhdrB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.GzDAA.DAA_Model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.DAB_Fe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZG_drepGs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dkitG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZG_dioG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envL.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.ZAr_envG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fwmodelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_slowframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_fastframeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.A.ZAr_modelG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_bdarmB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_path3B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_path4B.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Br_pat Core.GzDA.Br_cf_s5
  Core.GzDA.Br_cf.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.GzDA.Hf_safe Core.GzDA.Rl_safe.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2D6.Hf_safeG Core.ZL2D6.Rl_safeG.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.Zg_br_hrbsB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.G.Zg_hf_feIB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require AsanUbsan.W5BR.G.Zg_rl_safeB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.G.Zg_defl_pathBrB.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.M0J.Dinv6G.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** a raw stream's first call: dc_body turns INIT_STATE at wrap 0 into BUSY_STATE, then skips both headers
    (ZL2D6.Dp6_pathi's [dc_body_raw6] over [Zg_defl_pathBrB.dc_hdr_gz4]) *)
Lemma dc_body_rawB6 : forall X flush, ds_status X = INIT_STATE -> ds_wrap X = 0 ->
  dc_body X flush = dc_blocks (set_status X BUSY_STATE) flush.
Proof.
  intros X flush E W. unfold dc_body. rewrite E, W.
  replace (INIT_STATE =? FINISH_STATE) with false by reflexivity.
  replace (INIT_STATE =? INIT_STATE) with true by reflexivity.
  change (0 =? 0) with true. cbn [andb]. cbv iota.
  assert (EB : ds_status (set_status X BUSY_STATE) = BUSY_STATE) by reflexivity.
  rewrite (dc_hdr_gz4 _ flush ltac:(rewrite EB; unfold BUSY_STATE, INIT_STATE; lia)).
  unfold dc_gz. rewrite EB. replace (BUSY_STATE =? GZIP_STATE) with false by reflexivity. reflexivity.
Qed.

Section PathProofB6.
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
Context {wsG hsG lbG : Z} `{GR : geoR wsG hsG lbG}.
  Hypothesis HWS : ds_w_size s0 = wsG.
  Hypothesis HHS : ds_hash_size s0 = hsG.
  Hypothesis HLBS : ds_lit_bufsize s0 = lbG.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2gB6 (s : deflate_state) : Prop := ST s /\ PATG6 s.

  Lemma P2gB6_slf : forall s v, P2gB6 s -> - 2 <= v <= 5 -> P2gB6 (set_last_flush s v).
Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG6_slf s v P)]. Qed.
  Lemma P2gB6_err : forall s e, P2gB6 s -> P2gB6 (fst (err_return s e)).
Proof. intros s e [H P]. split; [exact (ST_err_return c0 s0 s e H) | exact (PATG6_err s e P)]. Qed.
  Lemma P2gB6_fp : forall s, P2gB6 s -> P2gB6 (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG6_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  Lemma P2gB6_facts : forall X, P2gB6 X ->
    0 <= cs_avail_in (ds_strm X) < 2^31 /\ 0 <= cs_avail_out (ds_strm X) < 2^31 /\ din_tieg inp X
    /\ ds_hash_size X = hsG /\ wsG = 2 ^ ds_w_bits X /\ 0 <= ds_lookahead X < 2^31 /\ 0 <= ds_strstart X < 2^31
    /\ ds_w_size X = wsG /\ ds_lit_bufsize X = lbG.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros X [[[[D XX] V] K] P].
    pose proof (sv_ain _ _ V) as A1. pose proof (sv_inlen _ _ V) as A2. pose proof (sv_nin _ _ V) as A3.
    rewrite HIN, arr_len_of_list in A2. unfold zlength in HIL, A2.
    pose proof (sv_out _ _ V) as O1. pose proof (sv_aout _ _ V) as O2. rewrite (c0_out _ HC0w) in O1. unfold zlen in O1. cbn [length Z.of_nat] in O1.
    pose proof (KV_fields _ _ K) as (Kw & Kh & Kl & _). rewrite HWS in Kw. rewrite HHS in Kh. rewrite HLBS in Kl.
    pose proof (df_wsize _ D) as E1. pose proof (df_wbits _ D) as Rw. rewrite Kw in E1.
    assert (WB : wsG = 2 ^ ds_w_bits X) by exact E1.
    pose proof (df_look _ D) as L1. pose proof (df_sl _ D) as L2. pose proof (df_strstart _ D) as L3. rewrite Kw in L2.
    split; [lia|]. split; [lia|]. split; [split; [rewrite (sv_input _ _ V); exact HIN| exact HIB]|].
    split; [exact Kh|]. split; [exact WB|]. split; [lia|]. split; [lia|]. split; [exact Kw| exact Kl].
  Qed.

  (** the end of deflate() at every wrapper: Z_STREAM_END at once at wrap <= 0 (raw, or after the trailer), the
      zlib trailer at wrap 1, the gzip trailer at wrap 2 (Dp6_pathiG2's [fin_pathGp_ok] on B's names) *)
  Lemma fin_pathB6_ok : forall X, P2gB6 X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    fin_pathB3 flush lbG (dc_fin X flush) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    pose proof (df_wrap _ D) as RW.
    destruct (P2gB6_facts X PP) as (_ & RAO & _ & _ & _ & _ & _ & _ & LBS).
    unfold fin_pathB3, dc_fin.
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
        rewrite (trailer_st_gz X W) in *. pose proof (sv_tin _ _ V) as RTI.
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

  (** the block function: its post, its config fields, its block_done flushes, and the safety premises
      ([Zg_defl_pathBrB.bf_g4], word for word) *)
  Lemma bf_gB6 : forall X, P2gB6 X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := run_compress_func X flush in
    BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH)
    /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 4 * lbG)
    /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush /\ hbs_ok (lz_fuel X) X flush /\ huff_fe X flush)
    /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush /\ rbs_ok (lz_fuel X) X flush /\ rle_fe X flush)
    /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
        fast_safe X flush /\ fbs_ok (lz_fuel X) X flush /\ fast_fe X flush)
    /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE ->
        slow_safe X flush /\ sbs_ok (lz_fuel X) X flush /\ slow_fe X flush).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2gB6_facts X PP) as (_ & _ & _ & HSZ & _ & _ & _ & WS & LBS).
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | unfold Z_BLOCK in HFL; lia]).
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
    (* the trip invariants (FTI / STI) at X itself: the block function's start state *)
    assert (TI0 : forall m, dmode X = m ->
              DC c0 X /\ KV X = KV X /\ ds_pending X = 0 /\ dmode X = m /\ ds_status X <> FINISH_STATE /\ OUTLE X X)
      by (intros m Mm; split; [exact H|]; split; [reflexivity|]; split; [exact Hp|]; split; [exact Mm|];
          split; [exact Hst0| apply OUTLE_refl]).
    destruct (Z.eq_dec (dmode X) 0) as [M|M].
    { rewrite M. destruct (stored_bf_spec c0 X flush PRE M) as [_ POST].
      split; [exact POST|]. split; [apply CF_stored|]. split; [intros BD; exact (sto_bstate X flush BD)|].
      split.
      { intros _. split.
        + apply (SI_st_entry c0 X HC0 X). split; [exact H|]. split; [reflexivity|]. split; [exact M|]. split; [exact Hst0|]. split; [apply OUTLE_refl| exact Hp].
        + rewrite (df_pbs _ D), LBS. lia. }
      apply DM0 in M. split; [intros C; exfalso; lia|]. split; [intros C; exfalso; lia|].
      split; [intros C; exfalso; lia| intros C; exfalso; lia]. }
    destruct (Z.eq_dec (dmode X) 1) as [M1|M1].
    { rewrite M1. destruct (huff_bf_spec FB_CALL_ok c0 X flush PRE M1) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_huff|]. split; [intros BD; exact (huff_bstate _ X flush SAFE BD)|].
      destruct (proj1 DM1 M1) as [L0 SH].
      split; [intros C; contradiction|].
      split; [intros _ _; split; [exact
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.Hf_safeG.huff_safe_introG c0 X flush PRE
        M1)
                                | split; [exact (hbs_ok_intro c0 X flush PRE M1)
                                         | exact (huff_fe_intro c0 X flush PRE M1)]]|].
      split; [intros _ SR; exfalso; unfold Z_HUFFMAN_ONLY, Z_RLE in *; lia|].
      split; [intros _ N; contradiction| intros _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 2) as [M2|M2].
    { rewrite M2. destruct (rle_bf_spec FB_CALL_ok c0 X flush PRE M2) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_rle|]. split; [intros BD; exact (rle_bstate _ X flush SAFE BD)|].
      destruct (proj1 DM2 M2) as (L0 & NH & SR).
      split; [intros C; contradiction|].
      split; [intros _ SH; contradiction|].
      split; [intros _ _; split; [exact
        (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.ZL2D6.Rl_safeG.rle_safe_introG c0 X flush PRE M2)
                                | split; [exact (Zg_rl_safeB.rbs_ok_intro c0 X flush PRE M2)
                                         | exact (Zg_rl_safeB.rle_fe_intro c0 X flush PRE M2)]]|].
      split; [intros _ _ N; contradiction| intros _ _ N; contradiction]. }
    destruct (Z.eq_dec (dmode X) 3) as [M3|M3].
    { replace (dmode X) with 3 by exact (eq_sym M3).
      destruct (fast_bf_spec FB_CALL_ok c0 X flush PRE M3) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_fast|]. split; [intros BD; exact (fast_bstate X flush SAFE BD)|].
      destruct (proj1 DM3 M3) as (L0 & NH & NR & L3).
      split; [intros C; contradiction|]. split; [intros _ SH; contradiction|]. split; [intros _ SR; contradiction|].
      split; [intros _ _ _; split; [exact SAFE| split; [exact (fbs_of_FTI c0 X flush HC0 (lz_fuel X) X (TI0 3 M3))
                                                    | exact (fast_fe_of_FTI c0 X flush HC0 X (TI0 3 M3))]]
             | intros C; exfalso; lia]. }
    assert (M4 : dmode X = 4) by lia.
    replace (match dmode X with 0 => deflate_stored X flush | 1 => deflate_huff X flush | 2 => deflate_rle X flush
             | 3 => deflate_fast X flush | _ => deflate_slow X flush end) with (deflate_slow X flush) by (rewrite M4; reflexivity).
    destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M4) as [SAFE POST].
    pose proof (slow_frames_any c0 X flush FB_CALL_ok PRE M4) as [ECF BD].
    split; [exact POST|]. split; [exact ECF|]. split; [exact BD|].
    destruct (proj1 DM4 M4) as (L0 & NH & NR & L4).
    split; [intros C; contradiction|]. split; [intros _ SH; contradiction|]. split; [intros _ SR; contradiction|].
    split; [intros C; exfalso; lia| intros _ _ _; split; [exact SAFE| split; [exact (sbs_of_STI c0 X flush HC0 (lz_fuel X) X (TI0 4 M4))
                                                                         | exact (slow_fe_of_STI c0 X flush HC0 X (TI0 4 M4))]]].
  Qed.

  Lemma deflate_blocks_unfoldB6 : forall X,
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

  Lemma Hfl5bB6 : 0 <= flush <= 5.
Proof. unfold Z_BLOCK in HFL. lia. Qed.

  (** the invariant through deflate_blocks *)
  Lemma P2gB6_blocks : forall X, P2gB6 X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2gB6 (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite deflate_blocks_unfoldB6.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{ cbn [fst snd]. split; [exact PP|]. intros _. split; [exact Hp|]. intros Hf.
        unfold blk_cond in Hcond. apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
        - exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
        - destruct (Z.eqb_spec (ds_status X) FINISH_STATE); [assumption | discriminate C3]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    destruct (bf_gB6 X PP Hp Hst0) as (POST & ECF & BD & _).
    revert POST ECF BD. generalize (run_compress_func X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG6_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG6 (set_status s1 FINISH_STATE)) by (apply PATG6_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2gB6_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & _).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      pose proof (PATG6_CF _ _ (CF_bdone s1 flush) P1) as Pb.
      destruct (P2gB6_fp _ (conj HSb Pb)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2gB6_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]|].
        intros F4. exfalso. exact (NF4 F4).
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2gB6_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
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

  (** deflate_blocks' block_done arm, for [blocks_pathgB4]: bd_ok, and the result after flush_pending *)
  Lemma bd_armB6 : forall s1 (R : deflate_state * Z), P2gB6 s1 -> ds_pending s1 = 0 -> ds_match_available s1 = 0 ->
    flush <> Z_FINISH ->
    R = (let '(s, r) := if Z.eqb (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0
                        then (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), Some Z_OK)
                        else (flush_pending (bdone_st s1 flush), None) in
         match r with Some rc => (s, rc) | None => dc_fin s flush end) ->
    ole R s1
    /\ (bd_okB hsG lbG s1 flush /\ fp_ok (bdone_st s1 flush) /\ ds_lit_bufsize (bdone_st s1 flush) = lbG
        /\ ole R (flush_pending (bdone_st s1 flush))
        /\ 0 <= cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) < 2^31
        /\ (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) = 0 -> R = (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), 0))
        /\ (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) <> 0 -> fin_pathB3 flush lbG R (flush_pending (bdone_st s1 flush)))).
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros s1 R PP1 Hp1 Hma1 NF4 ER.
    assert (E0 : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) = 0 -> R = (set_last_flush (flush_pending (bdone_st s1 flush)) (-1), 0)).
    { intros A. rewrite ER, A. reflexivity. }
    assert (E1 : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) <> 0 -> R = dc_fin (flush_pending (bdone_st s1 flush)) flush).
    { intros A. rewrite ER. replace (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) =? 0) with false by (symmetry; apply Z.eqb_neq; exact A). reflexivity. }
    clear ER.
    pose proof PP1 as [HS1 P1]. pose proof HS1 as [H1 K1]. pose proof H1 as [[D1 _] _].
    destruct (P2gB6_facts s1 PP1) as (_ & _ & _ & HSZ1 & _ & RLA1 & _ & _ & LBS1).
    destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & B3 & _ & _ & R1 & R2).
    assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2; exact K1]).
    pose proof (PATG6_CF _ _ (CF_bdone s1 flush) P1) as Pb.
    destruct (ST_flush_pending c0 s0 HC0 _ HSb) as (_ & Hfp & Hor & _).
    destruct (P2gB6_fp _ (conj HSb Pb)) as [PPf _].
    destruct (P2gB6_facts _ (conj HSb Pb)) as (_ & _ & _ & _ & _ & _ & _ & _ & LBSb).
    destruct (P2gB6_facts _ PPf) as (_ & RAOf & _).
    destruct (DC_flush_pending c0 (bdone_st s1 flush) HC0w B1) as (_ & _ & O2 & _).
    assert (O12 : OUTLE s1 (flush_pending (bdone_st s1 flush))) by exact (OUTLE_trans _ _ _ (OUTLE_strm _ _ B3) O2).
    assert (F12 : fwT (flush_pending (bdone_st s1 flush)) = fwT s1)
      by (rewrite fwT_flush_pending; exact (fwT_of_CF _ _ (CF_bdone s1 flush))).
    assert (BDOK : bd_okB hsG lbG s1 flush).
    { pose proof (df_bi _ D1) as Bi. rewrite LBS1 in R1, R2. unfold bd_okB, BINV.
      split; [intros F; split; [lia | specialize (R1 F); lia]|].
      split; [intros F1 F2; split; [lia | specialize (R2 F1 F2); lia]|].
      intros _. split; [exact HSZ1 | exact RLA1]. }
    assert (FP : cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush))) <> 0 ->
                 fin_pathB3 flush lbG R (flush_pending (bdone_st s1 flush))).
    { intros A. rewrite (E1 A). apply (fin_pathB6_ok _ PPf); [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction] | intros F; contradiction]. }
    assert (OL3 : ole R (flush_pending (bdone_st s1 flush))).
    { destruct (Z.eq_dec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [A|A].
      - rewrite (E0 A). apply ole_strm. reflexivity.
      - exact (proj1 (FP A)). }
    split; [exact (ole_step _ s1 _ O12 F12 OL3)|].
    split; [exact BDOK|]. split; [exact Hfp|]. split; [exact LBSb|]. split; [exact OL3|]. split; [exact RAOf|].
    split; [exact E0 | exact FP].
  Qed.

  Lemma blocks_pathgB6_ok : forall X, P2gB6 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    blocks_pathgB4 inp flush wsG hsG lbG (dc_blocks X flush) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2gB6_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (RST : 0 <= ds_status X < 1000)
      by (destruct (pg6_st _ P) as [E|[E|[E|E]]]; rewrite E; unfold INIT_STATE, GZIP_STATE, BUSY_STATE, FINISH_STATE; lia).
    pose proof (P2gB6_blocks X PP Hp Hfin) as PB. cbv zeta in PB.
    unfold blocks_pathgB4, dc_blocks.
    rewrite deflate_blocks_unfoldB6 in PB |- *.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{
        cbn [fst snd] in PB. destruct PB as [_ PB2]. destruct (PB2 eq_refl) as [_ Hf].
        pose proof (fin_pathB6_ok X PP Hp Hf) as FP.
        split; [exact (proj1 FP)|]. split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
        split; [intros HH; discriminate HH|]. split; [intros _; exact FP| exact (df_wrap _ D)]. } (* mmap-port 1.4 DEV: blocks_pathgB4's appended wrap range *)
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_gB6 X PP Hp Hst0) as (POST & ECF & BD & SAFE0 & SAFEH & SAFER & SAFEF & SAFE4).
    pose proof (df_level _ D) as LV. pose proof (df_strategy _ D) as SG. unfold Z_FIXED in SG.
    revert POST ECF BD PB. generalize (run_compress_func X flush). intros [s1 bst] POST ECF BD PB.
    cbn [fst snd] in POST, ECF, BD, PB |- *. cbv beta iota zeta in PB |- *.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG6_CF _ _ ECF P) as P1. pose proof (fwT_of_CF _ _ ECF) as FT1.
    destruct (P2gB6_facts s1 (conj HS1 P1)) as (_ & RAO1 & _ & _ & _ & _ & _ & _ & LBS1).
    split.
    { apply (ole_step _ X s1 O1 FT1).
      destruct bst; cbn [block_state_eqb orb] in PB |- *; cbv iota in PB |- *.
      - apply ole_strm. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
        exact (proj1 (bd_armB6 s1 _ (conj HS1 P1) Hp1 Hma1 NF4 eq_refl)).
      - apply ole_strm. rewrite strm_set_status. destruct (cs_avail_out (ds_strm s1) =? 0); reflexivity.
      - cbn [fst snd] in PB. destruct PB as [PP2 PB2]. destruct (PB2 eq_refl) as [Hp2 Hf2].
        exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 (fin_pathB6_ok _ PP2 Hp2 Hf2))). }
    split; [exact RAI|]. split; [exact RLA|]. split; [exact RST|].
    split; [|split; [intros HH; discriminate HH| exact (df_wrap _ D)]]. intros _. (* mmap-port 1.4 DEV: blocks_pathgB4's appended wrap range *)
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
      pose proof (bd_armB6 s1 _ (conj HS1 P1) Hp1 Hma1 NF4 eq_refl) as [OL1 BA].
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
      pose proof (fin_pathB6_ok _ PP2 Hp2 Hf2) as FP.
      rewrite ?strm_set_status. split; [exact (ole_step _ s1 (set_status s1 FINISH_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 FP))|].
      split; [exact RAO1|].
      split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; discriminate E|].
      split; [intros _; exact FP|]. intros E; discriminate E.
  Qed.

  (** the body of deflate() after the pending flush, at every wrapper: statuses 666 and 113; 57 writes the gzip
      header; 42 at wrap 0 goes to the blocks as BUSY_STATE ([dc_body_rawB6]); 42 at wrap 1 writes the zlib header
      (Dp6_pathiG2's [body_pathGp_ok] on B's names) *)
  Lemma body_pathgB6_ok : forall X, P2gB6 X -> ds_pending X = 0 -> body_pathgB4 inp flush wsG hsG lbG (dc_body X flush) X.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2gB6_facts X PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    assert (HST : ds_status X = 42 \/ ds_status X = 57 \/ ds_status X = 113 \/ ds_status X = 666) by exact (pg6_st _ P).
    unfold body_pathgB4. rewrite <- (gzhdr_st_eq X).
    destruct (Z.eq_dec (ds_status X) 666) as [E6|N6].
    -
      assert (E4 : ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) = false) by (rewrite E6; reflexivity).
      unfold dc_body. rewrite E4.
      destruct (Z.eq_dec (cs_avail_in (ds_strm X)) 0) as [A0|AN].
      + replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite A0; cbn; rewrite andb_false_r; reflexivity).
        rewrite (dc_hdr_skip4 X flush ltac:(rewrite E6; discriminate) ltac:(rewrite E6; discriminate)).
        pose proof (blocks_pathgB6_ok X PP Hp (fun _ => A0)) as BP.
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
        rewrite (dc_hdr_skip4 X flush ltac:(rewrite E1; discriminate) ltac:(rewrite E1; discriminate)).
        pose proof (blocks_pathgB6_ok X PP Hp (fun C => False_ind _ (N6 C))) as BP.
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
          rewrite (dc_hdr_gz4 X flush NI), (dc_gz_gzip X flush E). cbv zeta.
          assert (BPK : ds_pending (flush_pending (gzhdr_st X)) = 0 ->
                        blocks_pathgB4 inp flush wsG hsG lbG (dc_blocks (flush_pending (gzhdr_st X)) flush) (flush_pending (gzhdr_st X))).
          { intros P0. apply (blocks_pathgB6_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
          assert (FW5 : fwT (flush_pending (gzhdr_st X)) = fwT X) by (rewrite fwT_flush_pending; apply fwT_gzhdr).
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
             rewrite (dc_body_rawB6 X flush E W0).
             assert (HSb : ST (set_status X BUSY_STATE)).
             { destruct (DC_set_status c0 X BUSY_STATE H ltac:(unfold BUSY_STATE; lia) ltac:(intros WL; lia)
                           ltac:(intros C; unfold BUSY_STATE, FINISH_STATE in C; lia)) as (H2 & K2 & _).
               split; [exact H2 | rewrite K2; exact K]. }
             pose proof (PATG6_busy X P ltac:(rewrite E42; unfold FINISH_STATE; lia)) as Pb.
             assert (BF : ds_status (set_status X BUSY_STATE) <> FINISH_STATE)
               by (change (ds_status (set_status X BUSY_STATE)) with BUSY_STATE; unfold BUSY_STATE, FINISH_STATE; lia).
             pose proof (blocks_pathgB6_ok (set_status X BUSY_STATE) (conj HSb Pb) Hp (fun C => False_ind _ (BF C))) as BP.
             split; [exact (ole_step _ X (set_status X BUSY_STATE) (OUTLE_strm _ _ eq_refl) eq_refl (proj1 BP))|].
             split; [exact HST|]. split; [exact RAI|].
             split; [intros C; contradiction|]. split; [intros C; contradiction|]. split; [intros C; contradiction|].
             split; [intros _ _; exact BP|].
             split; [intros _ C; contradiction|].
             intros C; rewrite E42 in C; discriminate C.
          -- (* zlib: the zlib header at every w_bits 9..15 and strategy 0..4 *)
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
             pose proof (df_wbits _ D) as RWB.
             unfold dc_hdr. replace (ds_status X =? INIT_STATE) with true by (symmetry; apply Z.eqb_eq; exact E).
             rewrite deflate_zlib_header_eq. cbv zeta.
             assert (BPK : ds_pending (flush_pending (zhdr_st X)) = 0 -> blocks_pathgB4 inp flush wsG hsG lbG (dc_blocks (flush_pending (zhdr_st X)) flush) (flush_pending (zhdr_st X))).
             { intros P0. apply (blocks_pathgB6_ok _ (conj HSz Pz) P0). intros C. rewrite Stz in C. discriminate C. }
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
             split; [exact W1|]. split; [exact RWB|]. split; [exact RLV|]. split; [exact RSG|]. split; [exact RSS|].
             split; [lia|]. split; [lia|]. split; [exact LBS|]. split; [exact RAD|]. split; [exact RAO|]. split; [exact FPOK|].
             split; [exact Stz|]. split; [exact RP5|]. split; [exact OL5|].
             split.
             ++ intros PN. replace (ds_pending X5 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). reflexivity.
             ++ intros P0. rewrite P0. cbn [negb Z.eqb]. exact (BPK P0).
  Qed.

  Theorem defl_pathgB6_ok : P2gB6 s0 -> defl_pathgB4 inp flush wsG hsG lbG (deflate_core s0 flush) s0.
Proof. pose proof GR as [GRw GRh GRl GRwa GRha GRla].
    intros PP. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2gB6_facts s0 PP) as (RAI & RAO & TIE & HSZ & WB & RLA & RSS & WS & LBS).
    pose proof Hfl5bB6 as Hfl.
    pose proof (sv_nin _ _ V) as N1. pose proof (sv_inlen _ _ V) as N2. rewrite HIN, arr_len_of_list in N2. unfold zlength in N2.
    pose proof (df_lf _ D) as RLF. pose proof (df_pend _ D) as (Pd1 & Pd2 & Pd3). rewrite LBS in Pd3.
    unfold defl_pathgB4. cbv zeta. rewrite deflate_core_eq.
    replace (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)) with false
      by (rewrite (df_status _ D); unfold Z_BLOCK; replace (5 <? flush) with false by (symmetry; apply Z.ltb_ge; lia);
          replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia); reflexivity).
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
                destruct (DC_flush_pending c0 (set_last_flush s0 flush) HC0w (proj1 (proj1 (P2gB6_slf s0 flush PP ltac:(lia))))) as (_ & _ & O2 & _);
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
    pose proof (P2gB6_slf s0 flush PP ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    change (cs_avail_in (ds_strm (set_last_flush s0 flush))) with (cs_avail_in (ds_strm s0)).
    split.
    -
      intros PN. replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). cbn [negb].
      destruct (P2gB6_fp _ PP1) as [PPf Hor].
      destruct (ST_flush_pending c0 s0 HC0 _ (proj1 PP1)) as (_ & FPOK & _).
      assert (RST2 : 0 <= ds_status (flush_pending (set_last_flush s0 flush)) < 1000)
        by (destruct (pg6_st _ (proj2 PPf)) as [E|[E|[E|E]]]; rewrite E; unfold INIT_STATE, GZIP_STATE, BUSY_STATE, FINISH_STATE; lia).
      assert (BPK : cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush))) <> 0 ->
                    body_pathgB4 inp flush wsG hsG lbG (dc_body (flush_pending (set_last_flush s0 flush)) flush) (flush_pending (set_last_flush s0 flush))).
      { intros A2. apply (body_pathgB6_ok _ PPf). destruct Hor as [X0|X0]; [exact X0| contradiction]. }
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
        * intros _. apply (body_pathgB6_ok _ PP1). exact P0.
  Qed.
End PathProofB6.

(** ** The path at a call: a between-call state [ds] with the kit's [DD] and [PATG6], at its own geometry
    (Dp6_pathiG2's [ApiGp] at B; the section premises discharged as [Zg_defl_dpathB.defl_pathgB4_intro] does) *)
Section ApiB6.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis HP : PATG6 ds.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let c0 := cstrm_of_call zc.
  Let d0 := DeflateState.set_strm ds c0.

  Lemma apiB6_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc Hzc). Qed.
  Lemma apiB6_DC0 : DC c0 d0. Proof. split; [apply DD_set_strm; exact HDD | subst d0 c0; apply SV_entry; exact Hzc]. Qed.
  Lemma apiB6_D0 : dwf d0. Proof. exact (proj1 (proj1 apiB6_DC0)). Qed.
  Lemma apiB6_HIB : Forall (fun b => 0 <= b < 256) (zc_input zc). Proof. exact (proj2 (proj2 (proj2 Hzc))). Qed.
  Lemma apiB6_P2g : P2gB6 c0 d0 d0. Proof. split; [split; [exact apiB6_DC0| reflexivity]| exact (PATG6_set_strm ds c0 HP)]. Qed.

  (** the call state's geometry is a [geoR] one: [geoAG] is dwf's five geometry fields *)
  Lemma apiB6_geo : geoR (ds_w_size d0) (ds_hash_size d0) (ds_lit_bufsize d0).
  Proof.
    pose proof apiB6_D0 as D. apply
      OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Asan.W5AR.A.ZG_drepGs.geoR_of_geo.
    exact (conj (df_wbits _ D) (conj (df_wsize _ D) (conj (df_hbits _ D) (conj (df_hsize _ D) (df_lbs _ D))))).
  Qed.

  Local Ltac apiB6_args H :=
    repeat match type of H with
    | ?A -> _ =>
        let A' := fresh "A" in
        assert (A' : A) by first [ exact apiB6_HC0 | reflexivity | exact apiB6_D0 | exact HFL | exact HAO | exact HIL
                                 | exact apiB6_HIB | exact apiB6_P2g ];
        specialize (H A'); clear A'
    end.

  Theorem defl_pathgB4_intro6 :
    defl_pathgB4 (zc_input zc) flush (ds_w_size ds) (ds_hash_size ds) (ds_lit_bufsize ds) (deflate_core d0 flush) d0.
  Proof.
    pose proof (defl_pathgB6_ok (zc_input zc) flush c0 d0) as H. apiB6_args H.
    specialize (H (ds_w_size d0) (ds_hash_size d0) (ds_lit_bufsize d0) apiB6_geo). apiB6_args H. exact H.
  Qed.
End ApiB6.

(** ** DPATHG at B:                's Section hypothesis (bx-r4, l.118-123), the twin of A's
    W5AC/G/DAA_DPathG.defl_pathgA4_dinvq6G.  [dinvq6G] = (the kit's [DD] /\ [PATG6] /\ the stream in range) /\
    gzio's [QZ]; the call's stream overrides x's. *)
Theorem defl_pathgB4_dinvq6G : forall (x : deflate_state) (zc : ZCall) (flush : Z),
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.Core.M0J.Dinv6G.dinvq6G x -> dcall_wf zc -> 0 <= flush <=
    Z_BLOCK ->
  zlength (zc_input zc) < 2^31 -> zc_avail_out zc < 2^31 ->
  defl_pathgB4 (zc_input zc) flush (ds_w_size x) (ds_hash_size x) (ds_lit_bufsize x)
    (deflate_core (DeflateState.set_strm x (cstrm_of_call zc)) flush) (DeflateState.set_strm x (cstrm_of_call zc)).
Proof.
  intros x zc flush ((HDD & P & _) & _) Hzc HFL HIL HAO.
  exact (defl_pathgB4_intro6 x zc flush HDD Hzc P HFL HIL HAO).
Qed.
