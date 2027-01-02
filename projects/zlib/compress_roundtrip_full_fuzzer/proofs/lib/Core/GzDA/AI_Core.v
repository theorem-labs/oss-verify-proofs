(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * GzDA.AI_Core: deflate() uses all its input when the output has room; the "not finished" facts

    [core_ai] follows [RefDeflSafeI4.core_result]'s walk through deflate_core and carries, beside the kit's [ST],
    the facts [CQ]: Z_OK and Z_STREAM_END come with the output full or the input used up; Z_BUF_ERROR on a stream
    not finished, with room in the output, means no input; FINISH_STATE is new only at Z_FINISH with the input
    used up; Z_STREAM_ERROR only from a finished stream called without Z_FINISH.  The block functions' part is
    [rcf_ai] (from [GzDA.AI_Lz], [AI_Hr], [AI_St]) and [AI_Gen]'s status and finish facts.

    The section [Call] restates them in [GzDA.DA_PathBr]'s call shape (same variables, hypotheses and
    conclusions): [ai_all_in], [ai_buf_error], [ai_live], [ai_fin_all_in], [ai_no_stream_error]. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZProg ubsan_halts.Z.ZIface
  ubsan_halts.Z.DeflateState ubsan_halts.Z.Trees ubsan_halts.Z.DeflateLz ubsan_halts.Z.DeflateBlk
  ubsan_halts.Z.Deflate ubsan_halts.Z.DeflateSafe ubsan_halts.Z.FillWinModel ubsan_halts.Z.FlushBlockModel
  ubsan_halts.Z.RefDeflateRel ubsan_halts.Z.RefDeflSafeI1 ubsan_halts.Z.RefDeflSafeI2 ubsan_halts.Z.RefDeflSafeI3
  ubsan_halts.Z.RefDeflSafeI4 ubsan_halts.Z.RefDeflSafeI6 ubsan_halts.Z.RefDeflSafeL0 ubsan_halts.Z.RefDeflSafeL2
  ubsan_halts.Z.RefDeflSafeL3 ubsan_halts.Z.RefDeflSafeL4 ubsan_halts.Z.RefDeflSafeL5.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.P.Z_defl_path.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.GzDA.Br_pat Core.GzDA.Br_path
  ubsan_halts.GzDA.AI_Gen Core.GzDA.AI_Lz Core.GzDA.AI_Hr Core.GzDA.AI_St.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** ** What the steps around the block functions keep *)

Lemma ss_bdone_st : forall s flush, ds_status (bdone_st s flush) = ds_status s.
Proof.
  intros s flush. unfold bdone_st. destruct (flush =? Z_PARTIAL_FLUSH).
  - unfold tr_align, send_code. cbv zeta.
    rewrite (k_bi_flush ds_status true true keeps_status eq_refl), !(k_send_bits ds_status true true keeps_status eq_refl).
    reflexivity.
  - destruct (negb _); [| reflexivity]. cbv zeta. rewrite <- (ss_tr_stored_block s None 0 0).
    generalize (tr_stored_block s None 0 0). intros T. destruct (_ =? Z_FULL_FLUSH); [| reflexivity].
    unfold clear_hash. dsred. destruct (_ =? 0); dsred; reflexivity.
Qed.

Lemma strm_trailer_st : forall s, ds_strm (trailer_st s) = ds_strm s.
Proof.
  intros s. unfold trailer_st. cbv zeta. destruct (ds_wrap s =? 2); unfold putShortMSB;
    rewrite ?(k_put_byte ds_strm true true keeps_strm eq_refl); reflexivity.
Qed.

Lemma ss_trailer_st : forall s, ds_status (trailer_st s) = ds_status s.
Proof.
  intros s. unfold trailer_st. cbv zeta. destruct (ds_wrap s =? 2); unfold putShortMSB;
    rewrite ?(k_put_byte ds_status true true keeps_status eq_refl); reflexivity.
Qed.

Lemma ai_trailer : forall s, cs_avail_in (ds_strm (fst (deflate_trailer s))) = cs_avail_in (ds_strm s).
Proof.
  intros s. rewrite deflate_trailer_eq. cbv zeta. cbn [fst].
  rewrite <- (strm_trailer_st s), <- (ai_flush_pending (trailer_st s)).
  generalize (flush_pending (trailer_st s)). intros F. destruct (0 <? ds_wrap F); dsred; reflexivity.
Qed.

Lemma ss_trailer : forall s, ds_status (fst (deflate_trailer s)) = ds_status s.
Proof.
  intros s. rewrite deflate_trailer_eq. cbv zeta. cbn [fst].
  rewrite <- (ss_trailer_st s), <- (ss_flush_pending (trailer_st s)).
  generalize (flush_pending (trailer_st s)). intros F. destruct (0 <? ds_wrap F); dsred; reflexivity.
Qed.

Lemma rc_trailer : forall s, snd (deflate_trailer s) = Z_OK \/ snd (deflate_trailer s) = Z_STREAM_END.
Proof. intros s. rewrite deflate_trailer_eq. cbv zeta. cbn [snd]. destruct (negb _); [left | right]; reflexivity. Qed.

(** the facts [core_ai] carries for a call from [s0] on the stream [c0] *)
Definition CQ (c0 : cstrm) (s0 : deflate_state) (flush : Z) (r : deflate_state * Z) : Prop :=
  (snd r = Z_OK \/ snd r = Z_STREAM_END -> cs_avail_out (ds_strm (fst r)) = 0 \/ cs_avail_in (ds_strm (fst r)) = 0)
  /\ (snd r = Z_BUF_ERROR -> ds_status s0 <> FINISH_STATE -> 0 < cs_avail_out c0 -> cs_avail_in c0 = 0)
  /\ (ds_status (fst r) = FINISH_STATE -> ds_status s0 = FINISH_STATE \/ (flush = Z_FINISH /\ cs_avail_in (ds_strm (fst r)) = 0))
  /\ (ds_status s0 <> FINISH_STATE \/ flush = Z_FINISH -> snd r <> Z_STREAM_ERROR).

Section Core.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Hypothesis Hw0 : ds_w_size s0 = 32768.
  Hypothesis Hlb0 : ds_lit_bufsize s0 = 16384.
  Hypothesis Hin0 : arr_len (cs_input c0) < 2 ^ 31.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation ST := (RefDeflSafeI4.ST c0 s0).
  Local Notation Hst := stored_bf_spec.
  Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
  Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
  Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
  Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

  Lemma ST_sizes : forall s, ST s -> ds_w_size s = 32768 /\ ds_lit_bufsize s = 16384 /\ cs_avail_in (ds_strm s) < 2 ^ 31.
  Proof.
    intros s [[[D X] V] K]. destruct (KV_fields _ _ K) as (Ew & _ & El & _).
    pose proof (sv_inlen _ _ V). pose proof (sv_nin _ _ V). lia.
  Qed.

  (** the five block functions *)
  Lemma rcf_ai : forall s flush, ST s -> ds_pending s = 0 -> ds_status s <> FINISH_STATE -> 0 <= flush <= 5 ->
    BAI (run_compress_func s flush).
  Proof.
    intros s flush HS Hp Hst0 Hfl. pose proof HS as [H K]. destruct (ST_sizes s HS) as (Hw & Hlb & Hai).
    rewrite run_compress_func_dmode. pose proof (dmode_range s) as R.
    assert (C : dmode s = 0 \/ dmode s = 1 \/ dmode s = 2 \/ dmode s = 3 \/ dmode s = 4) by lia.
    destruct C as [C|[C|[C|[C|C]]]]; rewrite C.
    - apply (stored_ai c0 s flush HC0); [| exact Hw | exact Hlb | exact Hai].
      split; [exact H|]. split; [reflexivity|]. split; [exact C|]. split; [exact Hst0|]. split; [apply OUTLE_refl | exact Hp].
    - apply (huff_ai c0 s flush HC0).
      split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact C|]. split; [exact Hst0 | apply OUTLE_refl].
    - apply (rle_ai c0 s flush HC0).
      split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact C|]. split; [exact Hst0 | apply OUTLE_refl].
    - apply (fast_ai c0 s flush HC0).
      split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact C|]. split; [exact Hst0 | apply OUTLE_refl].
    - apply (slow_ai c0 s flush HC0).
      split; [exact H|]. split; [reflexivity|]. split; [exact Hp|]. split; [exact C|]. split; [exact Hst0 | apply OUTLE_refl].
  Qed.

  (** deflate_blocks: [RefDeflSafeI4.blocks_stage]'s walk with the all-input and status facts *)
  Lemma blocks_ai : forall s flush, ST s -> ds_pending s = 0 -> 0 <= flush <= 5 ->
    (ds_status s = FINISH_STATE -> cs_avail_in (ds_strm s) = 0) ->
    (forall rc, snd (deflate_blocks s flush) = Some rc ->
       rc = Z_OK /\ (cs_avail_out (ds_strm (fst (deflate_blocks s flush))) = 0 \/ cs_avail_in (ds_strm (fst (deflate_blocks s flush))) = 0))
    /\ (snd (deflate_blocks s flush) = None -> cs_avail_in (ds_strm (fst (deflate_blocks s flush))) = 0)
    /\ (ds_status (fst (deflate_blocks s flush)) = FINISH_STATE ->
        ds_status s = FINISH_STATE \/ (flush = Z_FINISH /\ cs_avail_in (ds_strm (fst (deflate_blocks s flush))) = 0)).
  Proof.
    intros s flush HS Hp Hfl Hfin. pose proof HS as [H K]. pose proof H as [[D X] V].
    unfold deflate_blocks.
    match goal with |- context [if ?c then _ else (s, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. apply orb_false_iff in Hcond as [Hcond C3]. apply orb_false_iff in Hcond as [C1 C2].
        apply negb_false_iff in C1. apply Z.eqb_eq in C1.
        split; [intros rc HH; discriminate HH|]. split; [intros _; exact C1|]. intros E; left; exact E. }
    assert (Hst0 : ds_status s <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 s flush HS Hp Hst0 Hfl) as [_ HPOST].
    pose proof (rcf_ai s flush HS Hp Hst0 Hfl) as AI.
    pose proof (rcf_status s flush) as SS. pose proof (rcf_fin s flush) as FN.
    destruct (run_compress_func s flush) as [s1 bst]. cbv beta iota zeta. cbn [fst snd] in AI, SS, FN.
    unfold BFPOST in HPOST. cbn [fst snd] in HPOST. destruct HPOST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    unfold BAI in AI. cbn [fst snd] in AI. unfold FINQ in FN.
    set (s2 := if block_state_eqb bst finish_started || block_state_eqb bst finish_done then set_status s1 FINISH_STATE else s1) in *.
    assert (E2 : ds_strm s2 = ds_strm s1 /\ (ds_status s2 = FINISH_STATE -> bst = finish_started \/ bst = finish_done)
                 /\ (block_state_eqb bst finish_started || block_state_eqb bst finish_done = false -> s2 = s1)).
    { subst s2. destruct (block_state_eqb bst finish_started || block_state_eqb bst finish_done) eqn:Eb.
      - split; [reflexivity|]. split; [intros _; destruct bst; cbn in Eb; try discriminate Eb; [left | right]; reflexivity|].
        intros HH; discriminate HH.
      - split; [reflexivity|]. split; [intros E; rewrite SS in E; exfalso; exact (Hst0 E) | intros _; reflexivity]. }
    clearbody s2. destruct E2 as (S2 & Fin2 & NFin2).
    destruct (block_state_eqb bst need_more || block_state_eqb bst finish_started) eqn:Enm.
    { assert (Hnm : bst = need_more \/ bst = finish_started) by (destruct bst; cbn in Enm; try discriminate Enm; [left | right]; reflexivity).
      assert (A2 : cs_avail_out (ds_strm s2) = 0 \/ cs_avail_in (ds_strm s2) = 0).
      { rewrite S2. destruct AI as [[_ A]|A]; [left; exact A | right; exact A]. }
      assert (F2 : ds_status s2 = FINISH_STATE -> flush = Z_FINISH /\ cs_avail_in (ds_strm s2) = 0).
      { intros E. pose proof (Fin2 E) as B. split; [exact (FN B)|]. rewrite S2.
        destruct AI as [[Enm' _]|A]; [destruct B as [B|B]; rewrite B in Enm'; discriminate Enm' | exact A]. }
      destruct (cs_avail_out (ds_strm s2) =? 0); cbn [fst snd].
      - split; [intros rc HH; injection HH as <-; split; [reflexivity | dsred; exact A2]|].
        split; [intros HH; discriminate HH|]. dsred. intros E. right. exact (F2 E).
      - split; [intros rc HH; injection HH as <-; split; [reflexivity | exact A2]|].
        split; [intros HH; discriminate HH|]. intros E. right. exact (F2 E). }
    destruct (block_state_eqb bst block_done) eqn:Ebd.
    - assert (Eb : bst = block_done) by (destruct bst; cbn in Ebd; try discriminate Ebd; reflexivity). subst bst.
      destruct (Pbd eq_refl) as (Hp1 & Hnf & Hma1). cbn in NFin2. rewrite (NFin2 eq_refl) in *.
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & B2 & B3 & _).
      assert (A1 : cs_avail_in (ds_strm s1) = 0) by (destruct AI as [[E _]|A]; [discriminate E | exact A]).
      match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
      assert (Af : cs_avail_in (ds_strm (flush_pending (bdone_st s1 flush))) = 0) by (rewrite ai_flush_pending, B3; exact A1).
      assert (Sf : ds_status (flush_pending (bdone_st s1 flush)) = ds_status s) by (rewrite ss_flush_pending, ss_bdone_st; exact SS).
      set (F := flush_pending (bdone_st s1 flush)) in *. clearbody F.
      destruct (cs_avail_out (ds_strm F) =? 0); cbn [fst snd].
      + split; [intros rc HH; injection HH as <-; split; [reflexivity | right; dsred; exact Af]|].
        split; [intros HH; discriminate HH|]. dsred. intros E. rewrite Sf in E. exfalso. exact (Hst0 E).
      + split; [intros rc HH; discriminate HH|]. split; [intros _; exact Af|].
        intros E. rewrite Sf in E. exfalso. exact (Hst0 E).
    - assert (Eb : bst = finish_done) by (destruct bst; cbn in Enm, Ebd; try discriminate Enm; try discriminate Ebd; reflexivity).
      subst bst. cbn [fst snd].
      assert (A1 : cs_avail_in (ds_strm s1) = 0) by (destruct AI as [[E _]|A]; [discriminate E | exact A]).
      split; [intros rc HH; discriminate HH|]. split; [intros _; rewrite S2; exact A1|].
      intros _. right. split; [exact (FN (or_intror eq_refl)) | rewrite S2; exact A1].
  Qed.

  (** deflate_core: [RefDeflSafeI4.core_result]'s walk with [CQ] *)
  Theorem core_ai : forall flush, ST s0 -> 0 <= flush <= 5 -> CQ c0 s0 flush (deflate_core s0 flush).
  Proof.
    intros flush HS0 Hfl. pose proof HS0 as [H K]. pose proof H as [[D X] V].
    unfold deflate_core. rewrite (df_status _ D).
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; unfold Z_BLOCK; lia).
    replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)) eqn:Esf.
    { unfold CQ. rewrite err_return_fst. cbn [snd err_return]. dsred.
      split; [intros [E|E]; discriminate E|]. split; [intros E; discriminate E|]. split; [intros E; left; exact E|].
      intros Hpre. apply andb_prop in Esf as [E1 E2]. apply Z.eqb_eq in E1. apply negb_true_iff, Z.eqb_neq in E2.
      exfalso. destruct Hpre as [A|A]; [exact (A E1) | exact (E2 A)]. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s0)) 0) as [Hao|Hao].
    { unfold CQ. rewrite err_return_fst. cbn [snd err_return]. dsred.
      split; [intros [E|E]; discriminate E|]. split; [intros _ _ A; rewrite <- Hs0 in A; lia|].
      split; [intros E; left; exact E | intros _ E; discriminate E]. }
    cbv zeta.
    pose proof (ST_set_last_flush c0 s0 s0 flush HS0 ltac:(lia)) as HS1.
    assert (E1 : ds_strm (set_last_flush s0 flush) = c0 /\ ds_status (set_last_flush s0 flush) = ds_status s0
                 /\ ds_pending (set_last_flush s0 flush) = ds_pending s0)
      by (dsred; split; [exact Hs0 | split; reflexivity]).
    set (s1 := set_last_flush s0 flush) in *. clearbody s1. destruct E1 as (Es1 & Ss1 & Ps1).
    match goal with |- CQ _ _ _ (let '(s, r) := ?head in _) => destruct head as [s2 r2] eqn:Ehead end.
    assert (H2 : ST s2 /\ (r2 = None -> ds_pending s2 = 0) /\ ds_status s2 = ds_status s0
                 /\ cs_avail_in (ds_strm s2) = cs_avail_in c0
                 /\ (forall rc, r2 = Some rc -> (rc = Z_OK /\ cs_avail_out (ds_strm s2) = 0) \/ (rc = Z_BUF_ERROR /\ cs_avail_in c0 = 0))).
    { destruct (negb (ds_pending s1 =? 0)) eqn:Ep.
      - destruct (ST_flush_pending c0 s0 HC0 s1 HS1) as (HSf & _ & Hor & _ & Stf & _ & _ & Aif).
        destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; inversion Ehead; try subst s2; try subst r2.
        + split; [apply ST_set_last_flush; [exact HSf | lia]|]. split; [intros HH; discriminate HH|].
          dsred. split; [rewrite Stf; exact Ss1|]. split; [rewrite Aif, Es1; reflexivity|].
          intros rc HH. injection HH as <-. left. split; [reflexivity | exact Ea].
        + split; [exact HSf|]. split; [intros _; destruct Hor as [Hor|Hor]; [exact Hor | exfalso; exact (Ea Hor)]|].
          split; [rewrite Stf; exact Ss1|]. split; [rewrite Aif, Es1; reflexivity|]. intros rc HH; discriminate HH.
      - destruct ((cs_avail_in (ds_strm s1) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)) eqn:Er.
        + unfold err_return in Ehead. inversion Ehead; try subst s2; try subst r2. split; [exact (ST_err_return c0 s0 s1 Z_BUF_ERROR HS1)|].
          split; [intros HH; discriminate HH|]. dsred. split; [exact Ss1|]. split; [rewrite Es1; reflexivity|].
          intros rc HH. injection HH as <-. right. split; [reflexivity|].
          apply andb_prop in Er as [Er _]. apply andb_prop in Er as [Er _]. apply Z.eqb_eq in Er. rewrite Es1 in Er. exact Er.
        + inversion Ehead; try subst s2; try subst r2. split; [exact HS1|].
          split; [intros _; destruct (Z.eqb_spec (ds_pending s1) 0); [assumption | discriminate Ep]|].
          split; [exact Ss1|]. split; [rewrite Es1; reflexivity|]. intros rc HH; discriminate HH. }
    clear Ehead. destruct H2 as (HS2 & Hp2 & Ss2 & Ai2 & Hr2).
    destruct r2 as [rc|].
    { unfold CQ. cbn [fst snd]. destruct (Hr2 rc eq_refl) as [[Erc A]|[Erc A]]; subst rc.
      - split; [intros _; left; exact A|]. split; [intros E; discriminate E|]. split; [intros E; left; rewrite <- Ss2; exact E|].
        intros _ E; discriminate E.
      - split; [intros [E|E]; discriminate E|]. split; [intros _ _ _; exact A|]. split; [intros E; left; rewrite <- Ss2; exact E|].
        intros _ E; discriminate E. }
    specialize (Hp2 eq_refl).
    destruct ((ds_status s2 =? FINISH_STATE) && negb (cs_avail_in (ds_strm s2) =? 0)) eqn:Efa.
    { unfold CQ. rewrite err_return_fst. cbn [snd err_return]. dsred.
      apply andb_prop in Efa as [Efa _]. apply Z.eqb_eq in Efa.
      split; [intros [E|E]; discriminate E|]. split; [intros _ Hn; exfalso; rewrite Ss2 in Efa; exact (Hn Efa)|].
      split; [intros E; left; rewrite <- Ss2; exact E | intros _ E; discriminate E]. }
    set (s4 := if (ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0) then set_status s2 BUSY_STATE else s2).
    assert (HS4 : ST s4 /\ ds_pending s4 = 0 /\ cs_avail_in (ds_strm s4) = cs_avail_in (ds_strm s2)
                  /\ (ds_status s4 = FINISH_STATE -> ds_status s2 = FINISH_STATE)).
    { subst s4. destruct ((ds_status s2 =? INIT_STATE) && (ds_wrap s2 =? 0)) eqn:E.
      - apply andb_prop in E as [E1 E2]. apply Z.eqb_eq in E1. apply Z.eqb_eq in E2. pose proof HS2 as [H2' _].
        destruct (DC_set_status c0 s2 BUSY_STATE H2' ltac:(unfold BUSY_STATE; lia) ltac:(intros; exfalso; lia)
                    ltac:(unfold BUSY_STATE, FINISH_STATE; intros; lia)) as (H4 & K4 & S4).
        split; [split; [exact H4 | rewrite K4; exact (proj2 HS2)]|]. unfold set_status; dsred. split; [exact Hp2|].
        split; [reflexivity|]. unfold BUSY_STATE, FINISH_STATE. intros; lia.
      - split; [exact HS2|]. split; [exact Hp2|]. split; [reflexivity | intros E'; exact E']. }
    clearbody s4. destruct HS4 as (HS4 & Hp4 & Ai4 & Fin4).
    rewrite deflate_zlib_header_eq.
    match goal with |- CQ _ _ _ (let '(s, r) := ?head in _) => destruct head as [s5 r5] eqn:Ehead end.
    assert (H5 : ST s5 /\ (forall rc, r5 = Some rc -> rc = Z_OK /\ cs_avail_out (ds_strm s5) = 0 /\ ds_status s5 <> FINISH_STATE)
                 /\ (r5 = None -> ds_pending s5 = 0 /\ cs_avail_in (ds_strm s5) = cs_avail_in (ds_strm s2)
                                  /\ (ds_status s5 = FINISH_STATE -> ds_status s2 = FINISH_STATE))).
    { destruct (Z.eqb_spec (ds_status s4) INIT_STATE) as [E|E].
      - destruct (hdr_zlib c0 s0 HC0 Hs0 D0 s4 HS4 Hp4 E) as (_ & HSz & Stz & Horz & Aiz & _).
        cbv zeta in Ehead. set (F := flush_pending (zhdr_st s4)) in *. clearbody F.
        destruct (negb (ds_pending F =? 0)) eqn:Ep; inversion Ehead; try subst s5; try subst r5.
        + split; [apply ST_set_last_flush; [exact HSz | lia]|].
          split; [| intros HH; discriminate HH].
          intros rc HH. injection HH as <-. split; [reflexivity|]. dsred.
          split; [destruct Horz as [X0|X0]; [exfalso; rewrite X0 in Ep; discriminate Ep | exact X0]|].
          rewrite Stz. unfold BUSY_STATE, FINISH_STATE. lia.
        + split; [exact HSz|]. split; [intros rc HH; discriminate HH|]. intros _. rewrite Aiz, Stz.
          split; [destruct (Z.eqb_spec (ds_pending F) 0); [assumption | discriminate Ep]|].
          split; [exact Ai4 | unfold BUSY_STATE, FINISH_STATE; intros; lia].
      - inversion Ehead; try subst s5; try subst r5. split; [exact HS4|]. split; [intros rc HH; discriminate HH|].
        intros _. split; [exact Hp4|]. split; [exact Ai4 | exact Fin4]. }
    clear Ehead. destruct H5 as (HS5 & Hr5 & Hn5).
    destruct r5 as [rc|].
    { unfold CQ. cbn [fst snd]. destruct (Hr5 rc eq_refl) as (Erc & A & Sn). subst rc.
      split; [intros _; left; exact A|]. split; [intros E; discriminate E|].
      split; [intros E; exfalso; exact (Sn E) | intros _ E; discriminate E]. }
    destruct (Hn5 eq_refl) as (Hp5 & Ai5 & Fin5).
    rewrite deflate_gzip_header_eq.
    match goal with |- CQ _ _ _ (let '(s, r) := ?head in _) => destruct head as [s6 r6] eqn:Ehead end.
    assert (H6 : ST s6 /\ (forall rc, r6 = Some rc -> rc = Z_OK /\ cs_avail_out (ds_strm s6) = 0 /\ ds_status s6 <> FINISH_STATE)
                 /\ (r6 = None -> ds_pending s6 = 0 /\ cs_avail_in (ds_strm s6) = cs_avail_in (ds_strm s2)
                                  /\ (ds_status s6 = FINISH_STATE -> ds_status s2 = FINISH_STATE))).
    { destruct (Z.eqb_spec (ds_status s5) GZIP_STATE) as [E|E].
      - destruct (hdr_gzip c0 s0 HC0 Hs0 D0 s5 HS5 Hp5 E) as (_ & HSz & Stz & Horz & Aiz & _).
        cbv zeta in Ehead. set (F := flush_pending (gzhdr_st s5)) in *. clearbody F.
        destruct (negb (ds_pending F =? 0)) eqn:Ep; inversion Ehead; try subst s6; try subst r6.
        + split; [apply ST_set_last_flush; [exact HSz | lia]|].
          split; [| intros HH; discriminate HH].
          intros rc HH. injection HH as <-. split; [reflexivity|]. dsred.
          split; [destruct Horz as [X0|X0]; [exfalso; rewrite X0 in Ep; discriminate Ep | exact X0]|].
          rewrite Stz. unfold BUSY_STATE, FINISH_STATE. lia.
        + split; [exact HSz|]. split; [intros rc HH; discriminate HH|]. intros _. rewrite Aiz, Stz.
          split; [destruct (Z.eqb_spec (ds_pending F) 0); [assumption | discriminate Ep]|].
          split; [exact Ai5 | unfold BUSY_STATE, FINISH_STATE; intros; lia].
      - inversion Ehead; try subst s6; try subst r6. split; [exact HS5|]. split; [intros rc HH; discriminate HH|].
        intros _. split; [exact Hp5|]. split; [exact Ai5 | exact Fin5]. }
    clear Ehead. destruct H6 as (HS6 & Hr6 & Hn6).
    destruct r6 as [rc|].
    { unfold CQ. cbn [fst snd]. destruct (Hr6 rc eq_refl) as (Erc & A & Sn). subst rc.
      split; [intros _; left; exact A|]. split; [intros E; discriminate E|].
      split; [intros E; exfalso; exact (Sn E) | intros _ E; discriminate E]. }
    destruct (Hn6 eq_refl) as (Hp6 & Ai6 & Fin6).
    assert (Hfin6 : ds_status s6 = FINISH_STATE -> cs_avail_in (ds_strm s6) = 0).
    { intros E. rewrite Ai6. pose proof (Fin6 E) as E2. rewrite E2 in Efa. cbn in Efa.
      destruct (Z.eqb_spec (cs_avail_in (ds_strm s2)) 0); [assumption | discriminate Efa]. }
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 Hs0 D0 s6 flush HS6 Hp6 ltac:(lia) Hfin6) as (_ & HSr & Hr).
    destruct (blocks_ai s6 flush HS6 Hp6 Hfl Hfin6) as (BA1 & BA2 & BA3).
    destruct (deflate_blocks s6 flush) as [s7 r7]. cbn [fst snd] in HSr, Hr, BA1, BA2, BA3.
    assert (F7 : ds_status s7 = FINISH_STATE -> ds_status s0 = FINISH_STATE \/ (flush = Z_FINISH /\ cs_avail_in (ds_strm s7) = 0)).
    { intros E. destruct (BA3 E) as [B|B]; [left; rewrite <- Ss2; exact (Fin6 B) | right; exact B]. }
    destruct r7 as [rc|].
    { unfold CQ. cbn [fst snd]. destruct (BA1 rc eq_refl) as (Erc & A). subst rc.
      split; [intros _; exact A|]. split; [intros E; discriminate E|]. split; [exact F7 | intros _ E; discriminate E]. }
    destruct (Hr eq_refl) as [Hp7 Hfin7]. pose proof (BA2 eq_refl) as A7.
    destruct (negb (flush =? Z_FINISH)) eqn:Ef.
    { unfold CQ. cbn [fst snd]. split; [intros _; right; exact A7|]. split; [intros E; discriminate E|].
      split; [exact F7 | intros _ E; discriminate E]. }
    destruct (Z.leb_spec (ds_wrap s7) 0) as [W|W].
    { unfold CQ. cbn [fst snd]. split; [intros _; right; exact A7|]. split; [intros E; discriminate E|].
      split; [exact F7 | intros _ E; discriminate E]. }
    unfold CQ. pose proof (rc_trailer s7) as RC. pose proof (ai_trailer s7) as AT. pose proof (ss_trailer s7) as ST7.
    destruct (deflate_trailer s7) as [s8 rc]. cbn [fst snd] in RC, AT, ST7 |- *.
    split; [intros _; right; rewrite AT; exact A7|].
    split; [intros E; destruct RC as [R|R]; rewrite R in E; discriminate E|].
    split; [intros E; rewrite ST7 in E; rewrite AT; exact (F7 E)|].
    intros _ E. destruct RC as [R|R]; rewrite R in E; discriminate E.
  Qed.
End Core.

(** ** In [GzDA.DA_PathBr]'s call shape *)
Section Call.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinv ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let d0 := set_strm ds (cstrm_of_call zc).
  Let c0 := cstrm_of_call zc.

  Lemma ai_ST0 : RefDeflSafeI4.ST c0 d0 d0.
  Proof. split; [| reflexivity]. split; [apply DD_set_strm; exact (proj1 HINV) | subst d0 c0; apply SV_entry; exact HZC]. Qed.

  Lemma ai_CQ : CQ c0 d0 flush (deflate_core d0 flush) /\ RefDeflSafeI4.ST c0 d0 (fst (deflate_core d0 flush)).
  Proof.
    pose proof (C0OK'_of_call zc HZC) as HC0. pose proof ai_ST0 as HS.
    assert (D0 : dwf d0) by exact (proj1 (proj1 (proj1 HS))).
    assert (Hs0 : ds_strm d0 = c0) by reflexivity.
    assert (Hw : ds_w_size d0 = 32768) by exact (proj1 (proj2 (proj2 HINV))).
    assert (Hlb : ds_lit_bufsize d0 = 16384) by exact (proj1 (proj2 (proj2 (proj2 (proj2 HINV))))).
    assert (Hin : arr_len (cs_input c0) < 2 ^ 31) by (subst c0; cbn [cstrm_of_call cs_input]; rewrite arr_len_of_list; exact HIL).
    unfold Z_BLOCK in HFL.
    split; [exact (core_ai c0 d0 HC0 Hs0 D0 Hw Hlb Hin flush HS HFL)|].
    exact (core_result _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok) (fast_bf_spec FB_CALL_ok)
             (slow_bf_spec FB_CALL_ok) c0 d0 HC0 Hs0 D0 flush HS ltac:(lia)).
  Qed.

  Lemma ai_SV : SV c0 (fst (deflate_core d0 flush)).
  Proof. exact (proj2 (proj1 (proj2 ai_CQ))). Qed.

  Lemma ai_next_in : cs_avail_in (ds_strm (fst (deflate_core d0 flush))) = 0 ->
    cs_next_in (ds_strm (fst (deflate_core d0 flush))) = zlength (zc_input zc).
  Proof.
    intros A. pose proof (sv_inlen _ _ ai_SV) as E. subst c0. cbn [cstrm_of_call cs_input] in E.
    rewrite arr_len_of_list in E. lia.
  Qed.

  Theorem ai_all_in :
    (snd (deflate_core d0 flush) = Z_OK \/ snd (deflate_core d0 flush) = Z_STREAM_END) ->
    Z.of_nat (length (cs_out_rev (ds_strm (fst (deflate_core d0 flush))))) < zc_avail_out zc ->
    cs_next_in (ds_strm (fst (deflate_core d0 flush))) = zlength (zc_input zc).
  Proof using HINV HZC HFL HIL HAO.
    intros Hrc Hlen. destruct ai_CQ as [(C1 & _) _]. apply ai_next_in.
    destruct (C1 Hrc) as [A|A]; [| exact A]. exfalso.
    pose proof (sv_out _ _ ai_SV) as E. subst c0. cbn [cstrm_of_call cs_out_rev cs_avail_out] in E. unfold zlen in E.
    cbn [length Z.of_nat] in E. lia.
  Qed.

  Theorem ai_buf_error :
    snd (deflate_core d0 flush) = Z_BUF_ERROR -> ds_status ds <> FINISH_STATE -> 0 < zc_avail_out zc -> zc_input zc = [].
  Proof using HINV HZC HFL HIL HAO.
    intros Hrc Hst Hao. destruct ai_CQ as [(_ & C2 & _) _].
    pose proof (C2 Hrc Hst Hao) as A. subst c0. cbn [cstrm_of_call cs_avail_in] in A.
    destruct (zc_input zc) as [|b l]; [reflexivity|]. exfalso. unfold zlength in A. cbn [length] in A. lia.
  Qed.

  Theorem ai_live :
    ds_status ds <> FINISH_STATE -> flush <> Z_FINISH -> ds_status (fst (deflate_core d0 flush)) <> FINISH_STATE.
  Proof using HINV HZC HFL HIL HAO.
    intros Hst Hf E. destruct ai_CQ as [(_ & _ & C3 & _) _].
    destruct (C3 E) as [A|[A _]]; [exact (Hst A) | exact (Hf A)].
  Qed.

  Theorem ai_fin_all_in :
    ds_status (fst (deflate_core d0 flush)) = FINISH_STATE -> (ds_status ds <> FINISH_STATE \/ zc_input zc = []) ->
    cs_next_in (ds_strm (fst (deflate_core d0 flush))) = zlength (zc_input zc).
  Proof using HINV HZC HFL HIL HAO.
    intros E Hpre. destruct ai_CQ as [(_ & _ & C3 & _) _]. apply ai_next_in.
    destruct (C3 E) as [A|[_ A]]; [| exact A].
    destruct Hpre as [B|B]; [exfalso; exact (B A)|].
    pose proof (sv_inlen _ _ ai_SV) as I. pose proof (sv_nin _ _ ai_SV) as N. pose proof (sv_ain _ _ ai_SV) as P.
    subst c0. cbn [cstrm_of_call cs_input] in I. rewrite arr_len_of_list, B in I. rewrite zlength_nil in I. lia.
  Qed.

  Theorem ai_no_stream_error :
    (ds_status ds <> FINISH_STATE \/ flush = Z_FINISH) -> snd (deflate_core d0 flush) <> Z_STREAM_ERROR.
  Proof using HINV HZC HFL HIL HAO.
    intros Hpre. destruct ai_CQ as [(_ & _ & _ & C4) _]. exact (C4 Hpre).
  Qed.
End Call.

(** ** deflate's return code is one of four ([GzDA.Br_path.rc_core]'s walk, with the four values at the leaves) *)

Definition RC4 (rc : Z) : Prop := rc = Z_BUF_ERROR \/ rc = Z_STREAM_ERROR \/ rc = Z_OK \/ rc = Z_STREAM_END.

Local Ltac rc4_leaf := cbn [snd err_return]; unfold RC4, Z_OK, Z_STREAM_END, Z_BUF_ERROR, Z_STREAM_ERROR; lia.

Lemma rc4_dc_fin : forall X flush, RC4 (snd (dc_fin X flush)).
Proof.
  intros X flush. unfold dc_fin.
  destruct (negb (flush =? Z_FINISH)); cbv iota; [rc4_leaf|].
  destruct (ds_wrap X <=? 0); cbv iota; [rc4_leaf|].
  rewrite deflate_trailer_eq. cbv zeta. destruct (negb (_ =? 0)); rc4_leaf.
Qed.

Lemma rc4_dc_blocks : forall X flush, RC4 (snd (dc_blocks X flush)).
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
  destruct E as [E|E]; subst r; cbv iota; [apply rc4_dc_fin | rc4_leaf].
Qed.

Lemma rc4_dc_gz : forall X flush, RC4 (snd (dc_gz X flush)).
Proof.
  intros X flush. unfold dc_gz.
  destruct (ds_status X =? GZIP_STATE); cbv iota; [|apply rc4_dc_blocks].
  rewrite deflate_gzip_header_eq. cbv zeta. destruct (negb (_ =? 0)); cbv iota; [rc4_leaf | apply rc4_dc_blocks].
Qed.

Lemma rc4_dc_hdr : forall X flush, RC4 (snd (dc_hdr X flush)).
Proof.
  intros X flush. unfold dc_hdr.
  destruct (ds_status X =? INIT_STATE); cbv iota; [|apply rc4_dc_gz].
  rewrite deflate_zlib_header_eq. cbv zeta. destruct (negb (_ =? 0)); cbv iota; [rc4_leaf | apply rc4_dc_gz].
Qed.

Lemma rc4_dc_body : forall X flush, RC4 (snd (dc_body X flush)).
Proof.
  intros X flush. unfold dc_body.
  destruct ((ds_status X =? FINISH_STATE) && negb (cs_avail_in (ds_strm X) =? 0)); cbv iota; [rc4_leaf | apply rc4_dc_hdr].
Qed.

Theorem rc4_core : forall s flush, RC4 (snd (deflate_core s flush)).
Proof.
  intros s flush. rewrite deflate_core_eq.
  destruct (deflateStateCheck s || (Z_BLOCK <? flush) || (flush <? 0)); cbv iota; [rc4_leaf|].
  destruct ((ds_status s =? FINISH_STATE) && negb (flush =? Z_FINISH)); cbv iota; [rc4_leaf|].
  destruct (cs_avail_out (ds_strm s) =? 0); cbv iota; [rc4_leaf|].
  unfold dc_pend. cbv zeta.
  destruct (negb (ds_pending (set_last_flush s flush) =? 0)); cbv iota.
  - destruct (cs_avail_out (ds_strm (flush_pending (set_last_flush s flush))) =? 0); cbv iota; [rc4_leaf | apply rc4_dc_body].
  - destruct ((cs_avail_in (ds_strm (set_last_flush s flush)) =? 0) && (RANK flush <=? RANK (ds_last_flush s))
              && negb (flush =? Z_FINISH)); cbv iota; [rc4_leaf | apply rc4_dc_body].
Qed.
