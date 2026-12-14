(** * GzDA.Br_path: the widened path [DA_Stmt.defl_pathg4] from the invariant [P2g4], and the invariant kept

    Submission 5's [PathProofG2] (its P/Zg_defl_pathi2.v) for gzio: [P2g4 s := ST s /\ PATG4 s], with the kit's
    model-level [ST] of a call (RefDeflSafeI4) and gzio's pattern [Br_pat.PATG4].  Beyond submission 5:
    - the gzip trailer at Z_FINISH ([fin_pathg4_ok], [GzW.DeflTop3.fin_path3], [GzW.DeflGzTrl.put_gztrl]);
    - all five block functions ([bf_g4]: huff_safe from [Hf_safe.huff_safe_intro], rle_safe from port-design's
      [Rl_safe.rle_safe_intro]);
    - the block_done arm at flush 1, 2, 3, 5 ([DA_Model.bd_st], the kit's [bdone_facts]);
    - the gzip header ([body_pathg4_ok], the kit's [hdr_gzip]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.ZIface asan_agrees.Z.DeflateState asan_agrees.Z.Trees asan_agrees.Z.DeflateLz asan_agrees.Z.DeflateBlk asan_agrees.Z.Deflate asan_agrees.Z.DeflateSafe asan_agrees.Z.DeflateOverlay asan_agrees.Z.RefDeflSlow6 asan_agrees.Z.RefDeflSafeS.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.RefDeflateRel asan_agrees.Z.RefDeflSafeG asan_agrees.Z.RefDeflSafeT asan_agrees.Z.RefDeflSafeFB asan_agrees.Z.RefDeflSafeLF asan_agrees.Z.RefDeflSafeF asan_agrees.Z.RefDeflSafeL0 asan_agrees.Z.RefDeflSafeL2 asan_agrees.Z.RefDeflSafeL3 asan_agrees.Z.RefDeflSafeL4 asan_agrees.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.RefDeflSafeI1 asan_agrees.Z.RefDeflSafeI2 asan_agrees.Z.RefDeflSafeI3 asan_agrees.Z.RefDeflSafeI4 plain_halts.Z.RefDeflSafeI6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.FillWinModel asan_agrees.Z.FlushBlockModel asan_agrees.Z.SendModel asan_agrees.Z.RefDeflFastM asan_agrees.Z.RefDeflFast1 asan_agrees.Z.RefDeflFast6.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import asan_agrees.Z.BoundFw asan_agrees.Z.BoundSlow plain_halts.Z.BoundPat asan_agrees.Z.DeflPat2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.P Require Import Z_defl_model Z_defl_path Zg_defl_path Zg_defl_path2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.GzDA Require Import DA_Model Hf_safe Rl_safe Br_pat Br_cf_s5 Br_cf.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma PATG4_ws : forall a b, ds_wrap b = ds_wrap a -> ds_status b = ds_status a -> PATG4 a -> PATG4 b.
Proof. intros a b Ew Es [P1 P2]. constructor; rewrite ?Ew, ?Es; assumption. Qed.


Lemma bd_st_bdone : forall X flush, bd_st X flush = bdone_st X flush.
Proof. intros X flush. reflexivity. Qed.

(** the block_done arm keeps the config fields (the kit's keeps framework, as submission 5's [CF_emit1]) *)
Lemma CF_tr_align : forall s, CF (tr_align s) = CF s.
Proof.
  intros s. unfold tr_align, send_code. cbv zeta.
  rewrite (k_bi_flush CF true true keeps_CF eq_refl), !(k_send_bits CF true true keeps_CF eq_refl). reflexivity.
Qed.

Lemma CF_bdone_align : forall s, CF (bdone_st s Z_PARTIAL_FLUSH) = CF s.
Proof. intros s. exact (CF_tr_align s). Qed.

(** the Z_FULL_FLUSH arm by its own lemma: the same [rewrite clear_hash_eq; destruct] inline in
    [CF_bdone_noalign] kept the kernel's Qed past 100 s, and as a lemma it checks at once (Br_t5 bisection,
              ) *)
Lemma CF_full_clear : forall T s, CF T = CF s ->
  CF (if ds_lookahead (clear_hash T) =? 0 then set_insert (set_block_start (set_strstart (clear_hash T) 0) 0) 0 else clear_hash T) = CF s.
Proof. intros T s E. rewrite clear_hash_eq. destruct (_ =? 0); exact E. Qed.

Lemma CF_bdone_noalign : forall s flush, flush <> Z_PARTIAL_FLUSH -> CF (bdone_st s flush) = CF s.
Proof.
  intros s flush NP. unfold bdone_st. replace (flush =? Z_PARTIAL_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact NP).
  destruct (negb (flush =? Z_BLOCK)); [|reflexivity].
  cbv zeta. pose proof (k_tr_stored_block CF true true keeps_CF eq_refl s None 0 0) as E.
  set (T := tr_stored_block s None 0 0) in *. clearbody T.
  destruct (flush =? Z_FULL_FLUSH); [|exact E].
  exact (CF_full_clear T s E).
Qed.

Lemma CF_bdone : forall s flush, CF (bdone_st s flush) = CF s.
Proof.
  intros s flush. destruct (Z.eq_dec flush Z_PARTIAL_FLUSH) as [E1|NP].
  - rewrite E1. exact (CF_bdone_align s).
  - exact (CF_bdone_noalign s flush NP).
Qed.

Lemma PATG4_init : forall s, PATG4 s -> ds_status s <> INIT_STATE.
Proof. intros s P C. destruct (PATG4_st s P) as [E|[E|E]]; rewrite E in C; discriminate C. Qed.

(** the kit's gzip header state ([DeflateSafe.gzhdr_st], a chain of put_byte) is GzW's flat one *)


Lemma dc_hdr_gz4 : forall X flush, ds_status X <> INIT_STATE -> dc_hdr X flush = dc_gz X flush.
Proof.
  intros X flush E1. unfold dc_hdr.
  replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact E1). reflexivity.
Qed.

Lemma dc_hdr_skip4 : forall X flush, ds_status X <> INIT_STATE -> ds_status X <> GZIP_STATE -> dc_hdr X flush = dc_blocks X flush.
Proof.
  intros X flush E1 E2. rewrite (dc_hdr_gz4 X flush E1). unfold dc_gz.
  replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E2). reflexivity.
Qed.

Lemma dc_gz_gzip : forall X flush, ds_status X = GZIP_STATE ->
  dc_gz X flush =
    (let X5 := flush_pending (gzhdr_st X) in
     if negb (ds_pending X5 =? 0) then (set_last_flush X5 (-1), Z_OK) else dc_blocks X5 flush).
Proof.
  intros X flush E. unfold dc_gz. rewrite E. change (GZIP_STATE =? GZIP_STATE) with true. cbv iota.
  rewrite deflate_gzip_header_eq. cbv zeta. destruct (negb (_ =? 0)); reflexivity.
Qed.

Section PathProofG4.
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

  Definition P2g4 (s : deflate_state) : Prop := ST s /\ PATG4 s.

  Lemma P2g4_slf : forall s v, P2g4 s -> - 2 <= v <= 5 -> P2g4 (set_last_flush s v).
  Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG4_slf s v P)]. Qed.
  Lemma P2g4_err : forall s e, P2g4 s -> P2g4 (fst (err_return s e)).
  Proof. intros s e [H P]. split; [exact (ST_err_return c0 s0 s e H) | exact (PATG4_err s e P)]. Qed.
  Lemma P2g4_fp : forall s, P2g4 s -> P2g4 (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
  Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG4_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  Lemma P2g4_facts : forall X, P2g4 X ->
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

  (** the end of deflate(): Z_OK, Z_STREAM_END on a finished gzip stream, or the gzip trailer *)
  
  (** the block function: its post, its config fields, its block_done flushes, and the safety premises *)
  Lemma bf_g4 : forall X, P2g4 X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := run_compress_func X flush in
    BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH)
    /\ (ds_level X = 0 -> st_entry X /\ ds_pending_buf_size X = 65536)
    /\ (1 <= ds_level X -> ds_strategy X = Z_HUFFMAN_ONLY -> huff_safe X flush)
    /\ (1 <= ds_level X -> ds_strategy X = Z_RLE -> rle_safe X flush)
    /\ (1 <= ds_level X <= 3 -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> fast_safe X flush)
    /\ (4 <= ds_level X -> ds_strategy X <> Z_HUFFMAN_ONLY -> ds_strategy X <> Z_RLE -> slow_safe X flush).
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    destruct (P2g4_facts X PP) as (_ & _ & _ & HSZ & _ & _ & _ & WS & LBS).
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

  Lemma deflate_blocks_unfold4 : forall X,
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

  Lemma Hfl5b : 0 <= flush <= 5.
  Proof. unfold Z_BLOCK in HFL. lia. Qed.

  (** the invariant through deflate_blocks *)
  Lemma P2g4_blocks : forall X, P2g4 X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2g4 (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
  Proof.
    intros X PP Hp Hfin. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    rewrite deflate_blocks_unfold4.
    destruct (blk_cond X flush) eqn:Hcond.
    2:{ cbn [fst snd]. split; [exact PP|]. intros _. split; [exact Hp|]. intros Hf.
        unfold blk_cond in Hcond. apply orb_false_iff in Hcond as [Hcond C3]. apply andb_false_iff in C3. destruct C3 as [C3|C3].
        - exfalso. rewrite Hf in C3. cbn in C3. discriminate C3.
        - destruct (Z.eqb_spec (ds_status X) FINISH_STATE); [assumption | discriminate C3]. }
    assert (Hst0 : ds_status X <> FINISH_STATE).
    { intros Ef. unfold blk_cond in Hcond. rewrite (Hfin Ef), (dx_fin _ XX Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    clear Hcond.
    destruct (bf_g4 X PP Hp Hst0) as (POST & ECF & BD & _).
    revert POST ECF BD. generalize (run_compress_func X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG4_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG4 (set_status s1 FINISH_STATE)) by (apply PATG4_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2g4_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & _).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      pose proof (PATG4_CF _ _ (CF_bdone s1 flush) P1) as Pb.
      destruct (P2g4_fp _ (conj HSb Pb)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2g4_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]|].
        intros F4. exfalso. exact (NF4 F4).
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2g4_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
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

  (** deflate_blocks' block_done arm, for [blocks_pathg4]: bd_ok, and the result after flush_pending *)
  
  
  (** the body of deflate() after the pending flush: status 666, 113, or the gzip header (57); 42 is out *)
  
  
  (** the invariant kept, stage by stage over [Z_defl_path]'s decomposition of deflate_core *)
  Lemma P2g4_fin : forall X, P2g4 X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    P2g4 (fst (dc_fin X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_fin.
    destruct (negb (flush =? Z_FINISH)) eqn:Ef; [exact PP|].
    assert (Hf : flush = Z_FINISH) by (destruct (Z.eqb_spec flush Z_FINISH); [assumption | discriminate Ef]).
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw]; [exact PP|].
    destruct PP as [HS P].
    pose proof (proj2 (finish_stage c0 s0 HC0 Hs0 D0 X flush HS Hp Hfl5b Hfin) Hf Hw) as HT.
    revert HT. rewrite deflate_trailer_eq. cbv zeta.
    assert (Pt : PATG4 (flush_pending (trailer_st X)))
      by (apply (PATG4_CF _ _ (CF_flush_pending (trailer_st X))); exact (PATG4_PF _ _ (PF_trailer X) P)).
    assert (St : ds_status (flush_pending (trailer_st X)) = FINISH_STATE).
    { pose proof (PF_fields _ _ (PF_flush_pending (trailer_st X))) as (_ & _ & (E1 & _) & _).
      pose proof (PF_fields _ _ (PF_trailer X)) as (_ & _ & (E2 & _) & _). rewrite E1, E2. exact (Hfin Hf). }
    assert (Wt : ds_wrap (flush_pending (trailer_st X)) = 2).
    { destruct (PATG4_wrap2 _ Pt) as [W|W]; [exact W|].
      pose proof (PF_fields _ _ (PF_flush_pending (trailer_st X))) as (_ & (_ & _ & _ & _ & _ & _ & _ & E1) & _).
      pose proof (PF_fields _ _ (PF_trailer X)) as (_ & (_ & _ & _ & _ & _ & _ & _ & E2) & _). rewrite E1, E2 in W. lia. }
    revert Pt St Wt. generalize (flush_pending (trailer_st X)). intros s8 Pt St Wt.
    rewrite Wt. change (0 <? 2) with true. cbv iota. cbn [fst]. intros HT.
    split; [exact HT | exact (PATG4_wrapneg s8 Pt St Wt)].
  Qed.

  Lemma P2g4_dcblocks : forall X, P2g4 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2g4 (fst (dc_blocks X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_blocks.
    destruct (P2g4_blocks X PP Hp Hfin) as [PP7 Hr7]. cbv zeta in PP7, Hr7.
    destruct (deflate_blocks X flush) as [s7 r7]. cbn [fst snd] in PP7, Hr7.
    destruct r7 as [rc|]; [exact PP7|]. destruct (Hr7 eq_refl) as [Hp7 Hfin7].
    exact (P2g4_fin s7 PP7 Hp7 Hfin7).
  Qed.

  Lemma P2g4_dcgz : forall X, P2g4 X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2g4 (fst (dc_gz X flush)).
  Proof.
    intros X PP Hp Hfin.
    destruct (Z.eq_dec (ds_status X) GZIP_STATE) as [E|E].
    2:{ unfold dc_gz. replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E).
        exact (P2g4_dcblocks X PP Hp Hfin). }
    pose proof PP as [HS P].
    destruct (hdr_gzip c0 s0 HC0 Hs0 D0 X HS Hp E) as (_ & HSz & Stz & _ & _ & _ & Wrz).
    assert (Pz : PATG4 (flush_pending (gzhdr_st X))).
    { constructor; [left; rewrite Wrz; exact (PATG4_wrap_live X P ltac:(rewrite E; discriminate)) | right; left; exact Stz]. }
    rewrite (dc_gz_gzip X flush E). cbv zeta.
    destruct (Z.eqb_spec (ds_pending (flush_pending (gzhdr_st X))) 0) as [P0|PN]; cbn [negb fst].
    - apply P2g4_dcblocks; [exact (conj HSz Pz) | exact P0 | intros C; rewrite Stz in C; discriminate C].
    - apply P2g4_slf; [exact (conj HSz Pz) | lia].
  Qed.

  Lemma P2g4_dcbody : forall X, P2g4 X -> ds_pending X = 0 -> P2g4 (fst (dc_body X flush)).
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof (PATG4_init X P) as NI. unfold dc_body.
    replace ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) with false
      by (replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact NI); reflexivity).
    destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) eqn:Efa; [apply P2g4_err; exact PP|].
    rewrite (dc_hdr_gz4 X flush NI).
    apply P2g4_dcgz; [exact PP | exact Hp|].
    intros E. rewrite E in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0); [assumption | discriminate Efa].
  Qed.

  Theorem patg4_core : P2g4 s0 -> P2g4 (fst (deflate_core s0 flush)).
  Proof.
    intros PP0. pose proof Hfl5b as Hfl. rewrite deflate_core_eq.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)); [exact PP0|].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply P2g4_err; exact PP0|].
    destruct (cs_avail_out (ds_strm s0) =? 0); [apply P2g4_err; exact PP0|].
    pose proof (P2g4_slf s0 flush PP0 ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    destruct (Z.eq_dec (ds_pending s0) 0) as [P0|PN].
    - replace (ds_pending s0 =? 0) with true by (symmetry; apply Z.eqb_eq; exact P0). change (negb true) with false. cbv iota.
      destruct ((cs_avail_in (ds_strm (set_last_flush s0 flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s0))
                && negb (flush =? Z_FINISH)).
      + pose proof (P2g4_err _ Z_BUF_ERROR PP1) as PE. revert PE.
        destruct (err_return (set_last_flush s0 flush) Z_BUF_ERROR) as [s' rc']. intros PE. exact PE.
      + apply P2g4_dcbody; [exact PP1 | exact P0].
    - replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). change (negb false) with true. cbv iota.
      destruct (P2g4_fp _ PP1) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush)))) 0) as [Ea|Ea]; cbn [fst].
      + apply P2g4_slf; [exact PPf | lia].
      + apply P2g4_dcbody; [exact PPf | destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]].
  Qed.
End PathProofG4.

(** the stream fields of a [DOK] state are in range for the next call ([dcall_wf]'s [zstrm_okP]) *)
Lemma DOK_zstrm : forall X, DOK X -> zstrm_okP (zstrm_of_cs (ds_strm X)).
Proof.
  intros X D. split; [exact (ok_tin _ D)|]. split; [exact (ok_tout _ D)|]. split; [exact (ok_adler _ D) | exact (ok_dt _ D)].
Qed.

(** deflate's return code is Z_BUF_ERROR (-5), Z_STREAM_ERROR (-2), Z_OK (0) or Z_STREAM_END (1) *)
Local Ltac rc_leaf := cbn [snd err_return]; try unfold Z_OK; try unfold Z_STREAM_END; try unfold Z_BUF_ERROR;
  try unfold Z_STREAM_ERROR; lia.

Lemma rc_dc_fin : forall X flush, -5 <= snd (dc_fin X flush) <= 1.
Proof.
  intros X flush. unfold dc_fin.
  destruct (negb (flush =? Z_FINISH)); cbv iota; [rc_leaf|].
  destruct (ds_wrap X <=? 0); cbv iota; [rc_leaf|].
  rewrite deflate_trailer_eq. cbv zeta. destruct (negb (_ =? 0)); rc_leaf.
Qed.

Lemma rc_dc_blocks : forall X flush, -5 <= snd (dc_blocks X flush) <= 1.
Proof.
  intros X flush. unfold dc_blocks.
  assert (E : snd (deflate_blocks X flush) = None \/ snd (deflate_blocks X flush) = Some Z_OK).
  { rewrite (deflate_blocks_unfold4 flush X).
    destruct (blk_cond X flush); cbv iota; [|left; reflexivity].
    destruct (run_compress_func X flush) as [s b]. cbv iota zeta.
    destruct b; cbn [block_state_eqb orb]; cbv iota;
      repeat match goal with |- context [if ?c then _ else _] => destruct c; cbv iota end;
      cbn [snd]; first [left; reflexivity | right; reflexivity]. }
  destruct (deflate_blocks X flush) as [s r]. cbn [snd] in E.
  destruct E as [E|E]; subst r; cbv iota; [apply rc_dc_fin | rc_leaf].
Qed.

Lemma rc_dc_gz : forall X flush, -5 <= snd (dc_gz X flush) <= 1.
Proof.
  intros X flush. unfold dc_gz.
  destruct (ds_status X =? GZIP_STATE); cbv iota; [|apply rc_dc_blocks].
  rewrite deflate_gzip_header_eq. cbv zeta. destruct (negb (_ =? 0)); cbv iota; [rc_leaf | apply rc_dc_blocks].
Qed.

Lemma rc_dc_hdr : forall X flush, -5 <= snd (dc_hdr X flush) <= 1.
Proof.
  intros X flush. unfold dc_hdr.
  destruct (ds_status X =? INIT_STATE); cbv iota; [|apply rc_dc_gz].
  rewrite deflate_zlib_header_eq. cbv zeta. destruct (negb (_ =? 0)); cbv iota; [rc_leaf | apply rc_dc_gz].
Qed.

Lemma rc_dc_body : forall X flush, -5 <= snd (dc_body X flush) <= 1.
Proof.
  intros X flush. unfold dc_body.
  destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)); cbv iota; [rc_leaf | apply rc_dc_hdr].
Qed.

Lemma rc_core : forall s flush, -5 <= snd (deflate_core s flush) <= 1.
Proof.
  intros s flush. rewrite deflate_core_eq.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); cbv iota; [rc_leaf|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); cbv iota; [rc_leaf|].
  destruct (cs_avail_out (ds_strm s) =? 0); cbv iota; [rc_leaf|].
  unfold dc_pend. cbv zeta.
  destruct (negb (ds_pending (set_last_flush s flush) =? 0)); cbv iota.
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush))) =? 0); cbv iota; [rc_leaf | apply rc_dc_body].
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s))
              && negb (flush =? Z_FINISH)); cbv iota; [rc_leaf | apply rc_dc_body].
Qed.
