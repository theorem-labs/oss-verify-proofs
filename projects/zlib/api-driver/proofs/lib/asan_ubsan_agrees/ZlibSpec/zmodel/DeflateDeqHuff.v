(*           (          , piece (c) of S6.4 part 2,          ): DEQ for deflate_huff (Z_HUFFMAN_ONLY), the efl-style
   twin of DeflateDeqFast.deflate_fast_rel. Two DREL-related states (equal up to the garbage DREL ignores) run
   deflate_huff to the same block_state and to DREL-related states, and HWI is kept. The safety side is
   DeflInvHuff (huff_run's pieces give the DRUN facts each step needs). A literal step reads only
   window[strstart], below strstart + lookahead <= high_water, where DREL makes the two windows agree. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  Prog ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateInvHash DeflateSetters DeflateInvKeep
  DeflateInv OverlayFBS.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import TreeModel FillWinModel DeflFastModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflInvTfb DeflInvFbo DeflInvFw DeflInvStep DeflInvFast
  DeflInvHuff.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateDeq DeflateDeqBits DeflateDeqTrees DeflateDeqSend
  DeflateDeqBT DeflateDeqFlush DeflateDeqBTrd DeflateDeqLz DeflateDeqLz2 DeflateDeqLm DeflateDeqFbo DeflateDeqFast.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(* ------------------------------------------------------------------ *)
(* The literal step (lit_core), shared with deflate_rle                *)
(* ------------------------------------------------------------------ *)

Lemma lit_core_frame : forall s,
  let r := fst (lit_core s) in
  ds_strstart r = ds_strstart s + 1 /\ ds_lookahead r = ds_lookahead s - 1 /\ ds_high_water r = ds_high_water s
  /\ ds_level r = ds_level s /\ ds_window_size r = ds_window_size s.
Proof.
  intros s. unfold lit_core.
  set (c := arr_get (ds_window s) (ds_strstart s)).
  pose proof (tally_lit_frame s c) as F. cbv zeta in F.
  destruct (tr_tally_lit s c) as [t b]. cbn [fst] in F |- *.
  destruct F as (Fs & Fl & Fh & Fv & Fw & _). dsr.
  rewrite Fs, Fl, Fh, Fv, Fw. repeat split; reflexivity.
Qed.

Lemma lit_core_HWI : forall s, HWI s -> 1 <= ds_lookahead s -> HWI (fst (lit_core s)).
Proof.
  intros s [H1 H2] Hl. pose proof (lit_core_frame s) as F. cbv zeta in F.
  destruct F as (Fs & Fl & Fh & Fv & Fw). unfold HWI. rewrite Fs, Fl, Fh, Fv, Fw. split; [lia|].
  intros Hv Hm. specialize (H2 Hv ltac:(lia)). replace (ds_strstart s + 1 + (ds_lookahead s - 1)) with (ds_strstart s + ds_lookahead s) by lia.
  exact H2.
Qed.

Lemma lit_core_rel : forall s1 s2, DREL s1 s2 -> SR s1 -> 0 <= ds_strstart s1 < ds_high_water s1 ->
  snd (lit_core s2) = snd (lit_core s1) /\ DREL (fst (lit_core s1)) (fst (lit_core s2)).
Proof.
  intros s1 s2 DR SR1 Hs.
  pose proof (DRELh_eq _ _ _ DR) as (Es & El & _).
  assert (Ew : arr_get (ds_window s2) (ds_strstart s2) = arr_get (ds_window s1) (ds_strstart s1)).
  { rewrite Es. pose proof DR as DR'. unfold DREL, DRELh in DR'. destruct DR' as (_ & _ & _ & _ & _ & AW & _).
    apply AW. lia. }
  unfold lit_core. rewrite Ew.
  set (c := arr_get (ds_window s1) (ds_strstart s1)).
  pose proof (tr_tally_lit_rel 0 s1 s2 c DR SR1) as [DRt Ebt].
  destruct (tr_tally_lit s1 c) as [t1 b1]. destruct (tr_tally_lit s2 c) as [t2 b2].
  cbn [fst snd] in DRt, Ebt |- *. split; [exact Ebt|].
  pose proof (DRELh_eq _ _ _ DRt) as (Es' & El' & _). rewrite Es', El'.
  apply (set_strstart_relh 0 0); [apply set_lookahead_relh; exact DRt | dsr; lia].
Qed.

(* ------------------------------------------------------------------ *)
(* deflate_huff                                                       *)
(* ------------------------------------------------------------------ *)

Section HREL.
  Variables (ws hs PBL ILEN OCAP tot0 : Z).
  Hypothesis TS : tfb_safe_stmt.
  Hypothesis TR : tfb_room_stmt.
  Hypothesis HPBL : 512 <= PBL.
  Variable flush : Z.
  Hypothesis Hflush : 0 <= flush <= 5.

  Let DRUN rm hb fz := drunR rm hb fz ws hs PBL ILEN OCAP tot0.

  (* one literal, then the tally flush: hbody (DeflInvHuff) *)
  Lemma hbody_rel : forall s1 s2, DREL s1 s2 -> HWI s1 -> DRUN 3 0 true s1 -> 1 <= ds_lookahead s1 -> ~ lz_strat s1 ->
    snd (hbody s2) = snd (hbody s1) /\ DREL (fst (hbody s1)) (fst (hbody s2)) /\ HWI (fst (hbody s1)).
  Proof.
    intros s1 s2 DR HW D Hlook NLZ. pose proof D as [[C I CL Ews Ehs Epbl Sst Swr Slz Sfl] P0 PO0].
    assert (I0 : dinvR 3 0 true (set_match_length s1 0)).
    { apply (dinv_set_match_length 3 0 true true s1 0 I); [unfold MAX_MATCH; lia | intros _ _ _; unfold MIN_MATCH; lia
        | intros _ _ B; exfalso; exact (NLZ B) | intros _ B; exfalso; exact (NLZ B)]. }
    assert (C0 : dcfg (set_match_length s1 0)) by (apply dcfg_set_match_length; exact C).
    assert (D0 : DRUN 3 0 true (set_match_length s1 0))
      by exact (drun_lzf _ _ _ _ _ _ _ _ _ _ _ _ _ _ D I0 C0 ltac:(constructor; dsr; reflexivity)).
    pose proof (drun_facts ws hs PBL ILEN OCAP tot0 HPBL 3 0 true s1 ltac:(lia) D)
      as (CF & Hs0 & Hl0 & Hsl & _ & _ & Hlv & Hwz & _ & _ & Hlb & Hsn & Hroom).
    assert (DRu : DREL (set_match_length s1 0) (set_match_length s2 0)).
    { apply set_match_length_relh; [exact DR|]. pose proof DR as DR'. unfold DREL, DRELh in DR'.
      destruct DR' as (_ & MS & _). intros [H|H]; [unfold MIN_MATCH in H; lia | apply MS; right; exact H]. }
    assert (SRu : SR (set_match_length s1 0)) by (unfold SR; dsr; lia).
    assert (HWu : HWI (set_match_length s1 0)) by (unfold HWI in *; dsr; exact HW).
    destruct (lit_core_rel (set_match_length s1 0) (set_match_length s2 0) DRu SRu
                ltac:(destruct HW as [HW1 _]; dsr; lia)) as [Eb DRv].
    destruct (lit_run ws hs PBL ILEN OCAP tot0 TS TR HPBL 0 true (set_match_length s1 0) ltac:(lia) D0
                ltac:(dsr; exact Hlook) ltac:(intros B; exfalso; exact (NLZ B))) as [_ LP].
    pose proof (lit_core_HWI (set_match_length s1 0) HWu ltac:(dsr; exact Hlook)) as HWv.
    unfold hbody.
    destruct (lit_core (set_match_length s1 0)) as [v1 b1]. destruct (lit_core (set_match_length s2 0)) as [v2 b2].
    cbn [fst snd] in Eb, DRv, HWv. subst b2.
    destruct LP as (Dv & _ & _ & _ & _).
    exact (after_tally_rel ws hs PBL ILEN OCAP tot0 TR HPBL v1 v2 b1 DRv HWv Dv).
  Qed.

  (* one trip: the fill when lookahead is 0, then hbody *)
  Lemma htrip_rel : forall s1 s2, DREL s1 s2 -> HWI s1 -> DRUN 3 0 true s1 -> ~ lz_strat s1 ->
    snd (deflate_huff_body s2 flush) = snd (deflate_huff_body s1 flush)
    /\ DREL (fst (deflate_huff_body s1 flush)) (fst (deflate_huff_body s2 flush))
    /\ HWI (fst (deflate_huff_body s1 flush)).
  Proof.
    intros s1 s2 DR HW D NLZ.
    pose proof (drun_facts ws hs PBL ILEN OCAP tot0 HPBL 3 0 true s1 ltac:(lia) D) as (CF & Hs0 & Hl0 & _).
    pose proof (DRELh_eq _ _ _ DR) as (_ & El & _).
    rewrite !deflate_huff_body_eq. rewrite El.
    destruct (Z.eqb_spec (ds_lookahead s1) 0) as [Hl|Hl].
    - pose proof (drun_dwin _ _ _ _ _ _ _ _ _ D) as W.
      pose proof (dwin_fw_wf _ _ _ _ _ _ W) as WF.
      assert (HLA : ds_lookahead s1 < MIN_LOOKAHEAD) by (rewrite Hl; ulz; lia).
      destruct (fill_window_rel ws hs (hc_pow _ _ _ CF) s1 s2 DR (proj1 HW) WF HLA) as (DR1 & HW1 & _).
      destruct (fw_run _ _ _ _ _ _ W HLA) as (W1 & Z1 & _).
      pose proof (dwin_drun _ _ _ _ _ _ _ _ _ _ D W1 Z1) as D1.
      cbv zeta.
      pose proof (DRELh_eq _ _ _ DR1) as (_ & El1 & _). rewrite El1.
      destruct (Z.eqb_spec (ds_lookahead (fill_window s1)) 0) as [E0|E0].
      + destruct (Z.eqb flush Z_NO_FLUSH); cbn [fst snd]; (split; [reflexivity | split; [exact DR1 | exact HW1]]).
      + pose proof (drun_facts ws hs PBL ILEN OCAP tot0 HPBL 3 0 true (fill_window s1) ltac:(lia) D1) as (_ & _ & Hl1 & _).
        apply hbody_rel; [exact DR1 | exact HW1 | exact D1 | lia |].
        unfold lz_strat. rewrite (fw_strategy _ _ Z1). exact NLZ.
    - apply hbody_rel; [exact DR | exact HW | exact D | lia | exact NLZ].
  Qed.

  Lemma hloop_rel : forall n s1 s2, DREL s1 s2 -> HWI s1 -> DRUN 3 0 true s1 -> ~ lz_strat s1 ->
    snd (deflate_huff_loop n s2 flush) = snd (deflate_huff_loop n s1 flush)
    /\ DREL (fst (deflate_huff_loop n s1 flush)) (fst (deflate_huff_loop n s2 flush))
    /\ HWI (fst (deflate_huff_loop n s1 flush)).
  Proof.
    induction n as [|n IH]; intros s1 s2 DR HW D NLZ.
    { cbn [deflate_huff_loop fst snd]. split; [reflexivity|]. split; [exact DR | exact HW]. }
    rewrite !deflate_huff_loop_step.
    pose proof (htrip_rel s1 s2 DR HW D NLZ) as (Eb & DR1 & HW1).
    pose proof (proj2 (htrip_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush s1 D NLZ)) as TP.
    destruct (deflate_huff_body s1 flush) as [t1 o1]. destruct (deflate_huff_body s2 flush) as [t2 o2].
    cbn [fst snd] in Eb, DR1, HW1. subst o2.
    unfold LZPOST in TP. cbv beta iota in TP. destruct TP as [[EL ES] TP].
    destruct o1 as [| |bs]; cbv beta iota.
    - destruct TP as [D1 _]. apply IH; [exact DR1 | exact HW1 | exact D1 | unfold lz_strat; rewrite ES; exact NLZ].
    - cbn [fst snd]. split; [reflexivity|]. split; [exact DR1 | exact HW1].
    - cbn [fst snd]. split; [reflexivity|]. split; [exact DR1 | exact HW1].
  Qed.

  Theorem deflate_huff_rel : forall s1 s2,
    DREL s1 s2 -> HWI s1 -> DRUN 3 0 true s1 -> ds_strategy s1 = Z_HUFFMAN_ONLY ->
    snd (deflate_huff s2 flush) = snd (deflate_huff s1 flush)
    /\ DREL (fst (deflate_huff s1 flush)) (fst (deflate_huff s2 flush)) /\ HWI (fst (deflate_huff s1 flush)).
  Proof.
    intros s1 s2 DR HW D Hsg.
    assert (NLZ : ~ lz_strat s1) by (unfold lz_strat; rewrite Hsg; intros [A _]; exact (A eq_refl)).
    pose proof D as [[C I CL _ _ _ _ _ _ _] _ _].
    assert (EF : lz_fuel s2 = lz_fuel s1).
    { unfold lz_fuel. pose proof (DRELh_eq _ _ _ DR) as (_ & El & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Esm & _).
      rewrite El, Esm. reflexivity. }
    unfold deflate_huff. rewrite EF.
    pose proof (hloop_rel (lz_fuel s1) s1 s2 DR HW D NLZ) as (Eb & DR1 & HW1).
    destruct (hloop_run ws hs PBL ILEN OCAP tot0 TS TR HPBL flush (lz_fuel s1) s1 D NLZ) as [_ LP].
    { unfold lz_fuel, DeflInvFast.lzm. pose proof (di_look _ _ _ _ I). pose proof (dc_ai _ _ _ _ CL).
      rewrite Z2Nat.id by lia. lia. }
    destruct (deflate_huff_loop (lz_fuel s1) s1 flush) as [t1 r1].
    destruct (deflate_huff_loop (lz_fuel s1) s2 flush) as [t2 r2].
    cbn [fst snd] in Eb, DR1, HW1. subst r2.
    destruct LP as (EL & ES & LP).
    destruct r1 as [bs|]; cbv beta iota zeta.
    - cbn [fst snd]. split; [reflexivity|]. split; [exact DR1 | exact HW1].
    - destruct LP as (D1 & Lz & NF).
      pose proof D1 as [[C1 I1 _ _ _ _ _ _ _ _] _ _].
      assert (Ii : dinvR 3 0 true (set_insert t1 0))
        by (apply dinv_set_insert; [exact I1 | pose proof (di_str _ _ _ _ I1); lia]).
      assert (Ci : dcfg (set_insert t1 0)) by (apply dcfg_set_insert; exact C1).
      assert (Di : DRUN 3 0 true (set_insert t1 0))
        by (eapply drun_lzf; [exact D1 | exact Ii | exact Ci | constructor; dsr; reflexivity]).
      exact (deflate_tail_rel ws hs PBL ILEN OCAP tot0 TR HPBL flush 3 (set_insert t1 0) (set_insert t2 0) ltac:(lia)
               (set_insert_relh 0 t1 t2 0 DR1) (set_insert_HWI t1 0 HW1) Di).
  Qed.
End HREL.
