(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2D6.Dp6_pathiG: the session invariant [P2G] = ST /\ [ZL2D6.Dp6_pat.PATG6] kept by one deflate() call at
    EVERY geometry the S5 record [dwf] admits (                       ,           s2: the geometry long pole for dm0
    at every geometry,               's DJunk6 G consumer).

    Live [ZL2D6.Dp6_pathi] (c7d469e2, mine) proves the same invariant ([patg5w_core] / [deflate_core_P2g5w]) under
    three size hypotheses (w_size 32768, hash_size 32768, lit_bufsize 16384) that only its PATH half reads, through
    [P2g5w_facts]: the path predicate [Dp6_path.defl_pathg5w] states the 15 / 8 sizes for the machine walk.  The
    invariant half never needs them: the block functions' posts ([stored_bf_spec] .. [slow_bf_spec], the S5 layer)
    and the stage lemmas ([finish_stage], [hdr_zlib], [hdr_gzip], [bdone_facts]) take none.  So this file is the
    invariant half alone, with the block-function lemma cut to its invariant part ([bf_invG]: the post, the config
    fields and the block state; [bf_g5w]'s per-strategy safety facts are path facts) and no size hypothesis.

    Geometry covered: whatever [dwf] admits (windowBits 9..15, hash_bits 12..16, i.e. memLevel 5..9 at every
    windowBits).  memLevel 1..4 is the same text over mmap-port's D8 family once it lays (the Requires redirected).
    Live Dp6_pathi is unchanged; its outside-section lemmas are reused by Import.  Pure Gallina; no axiom. *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.Z.RefDeflProgress.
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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D3.Dp4_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pat.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.DeflGzTrl.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2D6.DeflGzHdr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.SendModel.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2D6.Dp6_pathi.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section PathInvG.
  Variable flush : Z.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Abbreviation ST := (RefDeflSafeI4.ST c0 s0).

  Definition P2G (s : deflate_state) : Prop := ST s /\ PATG6 s.

  Lemma HflG : 0 <= flush <= 5.
  Proof. unfold Z_BLOCK in HFL. lia. Qed.

  Lemma P2G_slf : forall s v, P2G s -> - 2 <= v <= 5 -> P2G (set_last_flush s v).
  Proof. intros s v [H P] Hv. split; [exact (ST_set_last_flush c0 s0 s v H Hv) | exact (PATG6_slf s v P)]. Qed.
  Lemma P2G_err : forall s e, P2G s -> P2G (fst (err_return s e)).
  Proof. intros s e [H P]. split; [exact (ST_err_return c0 s0 s e H) | exact (PATG6_err s e P)]. Qed.
  Lemma P2G_fp : forall s, P2G s -> P2G (flush_pending s) /\ (ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0).
  Proof.
    intros s [H P]. destruct (ST_flush_pending c0 s0 HC0 s H) as (H' & _ & Hor & _).
    split; [split; [exact H' | exact (PATG6_CF _ _ (CF_flush_pending s) P)] | exact Hor].
  Qed.

  (** [Dp6_pathi.bf_g5w] cut to its invariant part: the block function's post, its config fields and its block state.
      No size is read (the per-strategy safety facts, which read w_size / hash_size, are path facts). *)
  Lemma bf_invG : forall X, P2G X -> ds_pending X = 0 -> ds_status X <> FINISH_STATE ->
    let r := run_compress_func X flush in
    BFPOST c0 X flush r /\ CF (fst r) = CF X /\ (snd r = block_done -> flush <> Z_NO_FLUSH /\ flush <> Z_FINISH).
  Proof.
    intros X PP Hp Hst0. pose proof PP as [HS P]. pose proof HS as [H K]. pose proof H as [[D XX] V].
    assert (PRE : BFPRE c0 X flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact HflG]).
    cbv zeta. rewrite run_compress_func_dmode.
    pose proof (dmode_range X) as Hm.
    destruct (Z.eq_dec (dmode X) 0) as [M|M].
    { rewrite M. destruct (stored_bf_spec c0 X flush PRE M) as [_ POST].
      split; [exact POST|]. split; [apply CF_stored|]. intros BD; exact (sto_bstate X flush BD). }
    destruct (Z.eq_dec (dmode X) 1) as [M1|M1].
    { rewrite M1. destruct (huff_bf_spec FB_CALL_ok c0 X flush PRE M1) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_huff|]. intros BD; exact (huff_bstate _ X flush SAFE BD). }
    destruct (Z.eq_dec (dmode X) 2) as [M2|M2].
    { rewrite M2. destruct (rle_bf_spec FB_CALL_ok c0 X flush PRE M2) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_rle|]. intros BD; exact (rle_bstate _ X flush SAFE BD). }
    destruct (Z.eq_dec (dmode X) 3) as [M3|M3].
    { replace (dmode X) with 3 by exact (eq_sym M3).
      destruct (fast_bf_spec FB_CALL_ok c0 X flush PRE M3) as [SAFE POST].
      split; [exact POST|]. split; [apply CF_fast|]. intros BD; exact (fast_bstate X flush SAFE BD). }
    assert (M4 : dmode X = 4) by lia.
    replace (match dmode X with 0 => deflate_stored X flush | 1 => deflate_huff X flush | 2 => deflate_rle X flush
             | 3 => deflate_fast X flush | _ => deflate_slow X flush end) with (deflate_slow X flush) by (rewrite M4; reflexivity).
    destruct (slow_bf_spec FB_CALL_ok c0 X flush PRE M4) as [SAFE POST].
    pose proof (slow_frames_any c0 X flush FB_CALL_ok PRE M4) as [ECF BD].
    split; [exact POST|]. split; [exact ECF | exact BD].
  Qed.

  Lemma P2G_blocks : forall X, P2G X -> ds_pending X = 0 ->
    (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    let r := deflate_blocks X flush in
    P2G (fst r) /\ (snd r = None -> ds_pending (fst r) = 0 /\ (flush = Z_FINISH -> ds_status (fst r) = FINISH_STATE)).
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
    destruct (bf_invG X PP Hp Hst0) as (POST & ECF & BD).
    revert POST ECF BD. generalize (run_compress_func X flush). intros [s1 bst] POST ECF BD. cbn [fst snd] in POST, ECF, BD. cbv beta iota zeta.
    unfold BFPOST in POST. cbn [fst snd] in POST. destruct POST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    assert (HS1 : ST s1) by (split; [exact H1 | rewrite K1; exact K]).
    pose proof (PATG6_CF _ _ ECF P) as P1.
    assert (Est1 : ds_status s1 = ds_status X) by exact (proj1 (proj2 (proj2 (proj2 (CF_fields _ _ ECF))))).
    assert (P1f : PATG6 (set_status s1 FINISH_STATE)) by (apply PATG6_finish; [exact P1| rewrite Est1; exact Hst0]).
    destruct bst; cbn [block_state_eqb orb]; cbv iota.
    -
      destruct (cs_avail_out (ds_strm s1) =? 0); cbn [fst snd].
      + split; [apply P2G_slf; [exact (conj HS1 P1) | lia] | intros E; discriminate E].
      + split; [exact (conj HS1 P1) | intros E; discriminate E].
    -
      destruct (Pbd eq_refl) as (Hp1 & NF4 & Hma1).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & _).
      assert (HSb : ST (bdone_st s1 flush)) by (split; [exact B1 | rewrite B2, K1; exact K]).
      pose proof (PATG6_CF _ _ (CF_bdone5w s1 flush) P1) as Pb.
      destruct (P2G_fp _ (conj HSb Pb)) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (bdone_st s1 flush)))) 0) as [Ea|Ea]; cbn [fst snd].
      + split; [apply P2G_slf; [exact PPf | lia] | intros E; discriminate E].
      + split; [exact PPf|]. intros _. split; [destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]|].
        intros F4. exfalso. exact (NF4 F4).
    -
      destruct (DC_set_status c0 s1 FINISH_STATE H1 ltac:(unfold FINISH_STATE; lia) ltac:(intros; reflexivity)
                  ltac:(intros _; exact (Pfin (or_introl eq_refl)))) as (H2 & K2 & S2).
      assert (HS2 : ST (set_status s1 FINISH_STATE)) by (split; [exact H2 | rewrite K2, K1; exact K]).
      revert HS2 P1f. generalize (set_status s1 FINISH_STATE). intros s2 HS2 PP2.
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      + split; [apply P2G_slf; [exact (conj HS2 PP2) | lia] | intros E; discriminate E].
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

  Lemma P2G_fin6 : forall X, P2G X -> ds_pending X = 0 -> (flush = Z_FINISH -> ds_status X = FINISH_STATE) ->
    P2G (fst (dc_fin X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_fin.
    destruct (negb (flush =? Z_FINISH)) eqn:Ef; [exact PP|].
    assert (Hf : flush = Z_FINISH) by (destruct (Z.eqb_spec flush Z_FINISH); [assumption | discriminate Ef]).
    destruct (Z.leb_spec (ds_wrap X) 0) as [Hw|Hw]; [exact PP|].
    destruct PP as [HS P].
    pose proof (proj2 (finish_stage c0 s0 HC0 Hs0 D0 X flush HS Hp HflG Hfin) Hf Hw) as HT.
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

  Lemma P2G_dcblocks6 : forall X, P2G X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2G (fst (dc_blocks X flush)).
  Proof.
    intros X PP Hp Hfin. unfold dc_blocks.
    destruct (P2G_blocks X PP Hp Hfin) as [PP7 Hr7]. cbv zeta in PP7, Hr7.
    destruct (deflate_blocks X flush) as [s7 r7]. cbn [fst snd] in PP7, Hr7.
    destruct r7 as [rc|]; [exact PP7|]. destruct (Hr7 eq_refl) as [Hp7 Hfin7].
    exact (P2G_fin6 s7 PP7 Hp7 Hfin7).
  Qed.

  Lemma P2G_dcgz6 : forall X, P2G X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2G (fst (dc_gz X flush)).
  Proof.
    intros X PP Hp Hfin.
    destruct (Z.eq_dec (ds_status X) GZIP_STATE) as [E|E].
    2:{ unfold dc_gz. replace (ds_status X =? GZIP_STATE) with false by (symmetry; apply Z.eqb_neq; exact E).
        exact (P2G_dcblocks6 X PP Hp Hfin). }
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
    - apply P2G_dcblocks6; [exact (conj HSz Pz) | exact P0 | intros C; rewrite Stz in C; discriminate C].
    - apply P2G_slf; [exact (conj HSz Pz) | lia].
  Qed.

  Lemma P2G_dchdr6 : forall X, P2G X -> ds_pending X = 0 -> (ds_status X = FINISH_STATE -> cs_avail_in (ds_strm X) = 0) ->
    P2G (fst (dc_hdr X flush)).
  Proof.
    intros X PP Hp Hfin.
    destruct (Z.eq_dec (ds_status X) INIT_STATE) as [E|E].
    2:{ rewrite (dc_hdr_gz6 X flush E). exact (P2G_dcgz6 X PP Hp Hfin). }
    pose proof PP as [HS P].
    destruct (hdr_zlib c0 s0 HC0 Hs0 D0 X HS Hp E) as (_ & HSz & Stz & _).
    assert (Pz : PATG6 (flush_pending (zhdr_st X))).
    { apply (PATG6_CF _ _ (CF_flush_pending (zhdr_st X))). destruct (PF_zhdr_pre X) as (t & Et & Pt). rewrite Et.
      apply PATG6_busy; [exact (PATG6_PF _ _ Pt P)|].
      pose proof (PF_fields _ _ Pt) as (_ & _ & (Est & _) & _). rewrite Est, E. unfold INIT_STATE, FINISH_STATE. lia. }
    unfold dc_hdr. replace (ds_status X =? INIT_STATE) with true by (symmetry; apply Z.eqb_eq; exact E).
    rewrite deflate_zlib_header_eq. cbv zeta.
    destruct (Z.eqb_spec (ds_pending (flush_pending (zhdr_st X))) 0) as [P0|PN]; cbn [negb fst].
    - apply P2G_dcgz6; [exact (conj HSz Pz) | exact P0 | intros C; rewrite Stz in C; discriminate C].
    - apply P2G_slf; [exact (conj HSz Pz) | lia].
  Qed.

  Lemma P2G_dcbody6 : forall X, P2G X -> ds_pending X = 0 -> P2G (fst (dc_body X flush)).
  Proof.
    intros X PP Hp. pose proof PP as [HS P]. pose proof HS as [H K].
    destruct (Z.eq_dec (ds_status X) INIT_STATE) as [E|NI].
    - destruct (Z.eq_dec (ds_wrap X) 0) as [W0|WN0].
      + rewrite (dc_body_raw6 X flush E W0).
        assert (HSb : ST (set_status X BUSY_STATE)).
        { destruct (DC_set_status c0 X BUSY_STATE H ltac:(unfold BUSY_STATE; lia) ltac:(intros WL; lia)
                      ltac:(intros C; unfold BUSY_STATE, FINISH_STATE in C; lia)) as (H2 & K2 & _).
          split; [exact H2 | rewrite K2; exact K]. }
        pose proof (PATG6_busy X P ltac:(rewrite E; unfold INIT_STATE, FINISH_STATE; lia)) as Pb.
        assert (BF : ds_status (set_status X BUSY_STATE) <> FINISH_STATE)
          by (change (ds_status (set_status X BUSY_STATE)) with BUSY_STATE; unfold BUSY_STATE, FINISH_STATE; lia).
        exact (P2G_dcblocks6 (set_status X BUSY_STATE) (conj HSb Pb) Hp (fun C => False_ind _ (BF C))).
      + unfold dc_body.
        replace ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) with false
          by (replace (ds_wrap X =? 0) with false by (symmetry; apply Z.eqb_neq; exact WN0); symmetry; apply andb_false_r).
        replace ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) with false
          by (rewrite E; reflexivity).
        apply P2G_dchdr6; [exact PP | exact Hp | intros C; rewrite E in C; discriminate C].
    - unfold dc_body.
      replace ((ds_status X =? INIT_STATE) && (ds_wrap X =? 0)) with false
        by (replace (ds_status X =? INIT_STATE) with false by (symmetry; apply Z.eqb_neq; exact NI); reflexivity).
      destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)) eqn:Efa; [apply P2G_err; exact PP|].
      apply P2G_dchdr6; [exact PP | exact Hp|].
      intros E. rewrite E in Efa. cbn in Efa. destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0); [assumption | discriminate Efa].
  Qed.

  Theorem patG_core : P2G s0 -> P2G (fst (deflate_core s0 flush)).
  Proof.
    intros PP0. pose proof HflG as Hfl. rewrite deflate_core_eq.
    destruct (deflateStateCheck s0 || (Z_BLOCK <? flush) || (flush <? 0)); [exact PP0|].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)); [apply P2G_err; exact PP0|].
    destruct (cs_avail_out (ds_strm s0) =? 0); [apply P2G_err; exact PP0|].
    pose proof (P2G_slf s0 flush PP0 ltac:(lia)) as PP1.
    unfold dc_pend. cbv zeta.
    change (ds_pending (set_last_flush s0 flush)) with (ds_pending s0).
    destruct (Z.eq_dec (ds_pending s0) 0) as [P0|PN].
    - replace (ds_pending s0 =? 0) with true by (symmetry; apply Z.eqb_eq; exact P0). change (negb true) with false. cbv iota.
      destruct ((cs_avail_in (ds_strm (set_last_flush s0 flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s0))
                && negb (flush =? Z_FINISH)).
      + pose proof (P2G_err _ Z_BUF_ERROR PP1) as PE. revert PE.
        destruct (err_return (set_last_flush s0 flush) Z_BUF_ERROR) as [s' rc']. intros PE. exact PE.
      + apply P2G_dcbody6; [exact PP1 | exact P0].
    - replace (ds_pending s0 =? 0) with false by (symmetry; apply Z.eqb_neq; exact PN). change (negb false) with true. cbv iota.
      destruct (P2G_fp _ PP1) as [PPf Hor].
      destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending (set_last_flush s0 flush)))) 0) as [Ea|Ea]; cbn [fst].
      + apply P2G_slf; [exact PPf | lia].
      + apply P2G_dcbody6; [exact PPf | destruct Hor as [Z0|Z0]; [exact Z0 | contradiction]].
  Qed.
End PathInvG.

Section ApiG.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HDD : DD ds.
  Hypothesis Hzc : dcall_wf zc.
  Hypothesis P : PATG6 ds.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.

  Let c0 := cstrm_of_call zc.
  Let d0 := set_strm ds c0.

  Lemma apiG_HC0 : C0OK' c0. Proof. exact (C0OK'_of_call zc Hzc). Qed.
  Lemma apiG_DC0 : DC c0 d0. Proof. split; [apply DD_set_strm; exact HDD | subst d0 c0; apply SV_entry; exact Hzc]. Qed.
  Lemma apiG_P2G : P2G c0 d0 d0. Proof. split; [split; [exact apiG_DC0| reflexivity]| exact (PATG6_set_strm ds c0 P)]. Qed.

  (** [Dp6_pathi.deflate_core_P2g5w] without its three size hypotheses: PATG6 and ST kept by one call, at every
      geometry [DD] admits.  Its consumer is               's DJunk6 G. *)
  Theorem deflate_core_P2G : PATG6 (fst (deflate_core d0 flush)) /\ RefDeflSafeI4.ST c0 d0 (fst (deflate_core d0 flush)).
  Proof.
    destruct (patG_core flush c0 d0 apiG_HC0 eq_refl (proj1 (proj1 apiG_DC0)) HFL apiG_P2G) as [A B].
    split; [exact B| exact A].
  Qed.
End ApiG.
