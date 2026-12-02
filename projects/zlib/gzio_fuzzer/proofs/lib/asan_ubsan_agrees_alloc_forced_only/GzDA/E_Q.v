(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefDeflProgress.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 382 of its 432 lines of code are new or changed and 698 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/E_Q.v of this fuzz target, with its module paths changed. *)
(** * GzDA.E_Q: piece E2, quiet after room at Z_PARTIAL_FLUSH / Z_SYNC_FLUSH / Z_FULL_FLUSH

    [deflate_core_quiet13]: a deflate call at flush 1-3 that wrote something and left room in the output leaves
    nothing pending and last_flush = flush ([core_Q]); so the next call at that flush with no input meets the rank
    test and writes nothing ([quiet2]).  At flush 1-3 a block function asks for more only with the output full
    (the Lz modes) or with nothing pending (stored), [rcfQ]; none writes last_flush ([AI_Lf.rcf_ds_last_flush]). *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate
  DeflateSafe FillWinModel FlushBlockModel TrSmallModel SendModel RefDeflateRel RefDeflSafeG RefDeflSafeI1 RefDeflSafeI2
  RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI6 RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5
  RefDeflSafeLF RefDeflSafeS RefDeflStored2 RefDeflStored4 RefDeflStored5 RefDeflStored6 RefDeflStored7
  RefDeflFastM RefDeflFast6 RefDeflSlow2 RefDeflSlow6 RefDeflSafeF DeflateTaintBits BoundMc.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzDA Require Import Br_pat Br_qzd AI_Gen AI_Core AI_Lf E_Pot E_Core.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** flush_pending leaves nothing pending or no room *)
Lemma fp_pz : forall s, 0 <= cs_avail_out (ds_strm s) -> 0 <= ds_pending s -> ds_pending s + 2 < 2 ^ 32 ->
  ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0.
Proof.
  intros s A P P32. pose proof (flush_pending_shape s A P P32) as SH. cbv zeta in SH.
  destruct SH as (po & st & E & _ & _ & _ & Eao & _). rewrite E. dsred. rewrite Eao. lia.
Qed.

(** ** The Lz modes at flush <> Z_NO_FLUSH: need_more only with the output full *)

Lemma tailQ : forall s fl, snd (deflate_tail s fl) = need_more -> cs_avail_out (ds_strm (fst (deflate_tail s fl))) = 0.
Proof.
  intros s fl. unfold deflate_tail. destruct (fl =? Z_FINISH).
  - rewrite flush_block_eq'. destruct (cs_avail_out (ds_strm (flush_block_only s 1)) =? 0); cbn [fst snd negb Z.eqb];
      intros H; discriminate H.
  - destruct (negb (ds_sym_next s =? 0)); [| cbn [fst snd]; intros H; discriminate H].
    rewrite flush_block_eq'. destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_block_only s 0))) 0) as [A|A];
      cbn [fst snd negb Z.eqb]; [intros _; exact A | intros H; discriminate H].
Qed.

Lemma hfillQ : forall s fl bs, fl <> Z_NO_FLUSH -> snd (hf_fill s fl) <> Some (LRet bs).
Proof.
  intros s fl bs F. unfold hf_fill. destruct (_ =? 0); [| cbn [snd]; discriminate]. cbv zeta.
  destruct (_ =? 0); [| cbn [snd]; discriminate].
  destruct (Z.eqb_spec fl Z_NO_FLUSH); [contradiction | cbn [snd]; discriminate].
Qed.

Lemma rfillQ : forall s fl bs, fl <> Z_NO_FLUSH -> snd (rl_fill s fl) <> Some (LRet bs).
Proof.
  intros s fl bs F. unfold rl_fill. destruct (_ <=? MAX_MATCH); [| cbn [snd]; discriminate]. cbv zeta.
  replace (fl =? Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact F). rewrite andb_false_r.
  destruct (_ =? 0); cbn [snd]; discriminate.
Qed.

Lemma sfillQ : forall s fl bs, fl <> Z_NO_FLUSH -> snd (st_fill s fl) <> Some (LRet bs).
Proof.
  intros s fl bs F. unfold st_fill. destruct (_ <? MIN_LOOKAHEAD); [| cbn [snd]; discriminate]. cbv zeta.
  replace (fl =? Z_NO_FLUSH) with false by (symmetry; apply Z.eqb_neq; exact F). rewrite andb_false_r.
  destruct (_ =? 0); cbn [snd]; discriminate.
Qed.

Lemma hloopQ : forall fuel s fl, fl <> Z_NO_FLUSH -> forall bs, snd (deflate_huff_loop fuel s fl) = Some bs ->
  cs_avail_out (ds_strm (fst (deflate_huff_loop fuel s fl))) = 0.
Proof.
  induction fuel as [|f IH]; intros s fl F bs; [cbn; discriminate|].
  rewrite hloop_step. destruct (snd (hf_body s fl)) as [| |b] eqn:Eb; cbn [fst snd].
  - apply IH; exact F.
  - discriminate.
  - intros _. revert Eb. rewrite hf_body_eq3. destruct (snd (hf_fill s fl)) as [o|] eqn:Eo; intros Eb.
    + cbn [snd] in Eb. subst o. exfalso. exact (hfillQ s fl b F Eo).
    + pose proof (ex_st_bflush0 (fst (hf_tally (fst (hf_fill s fl)))) (snd (hf_tally (fst (hf_fill s fl))))) as X.
      rewrite Eb in X. exact X.
Qed.

Lemma rloopQ : forall fuel s fl, fl <> Z_NO_FLUSH -> forall bs, snd (deflate_rle_loop fuel s fl) = Some bs ->
  cs_avail_out (ds_strm (fst (deflate_rle_loop fuel s fl))) = 0.
Proof.
  induction fuel as [|f IH]; intros s fl F bs; [cbn; discriminate|].
  rewrite rloop_step. destruct (snd (rl_body s fl)) as [| |b] eqn:Eb; cbn [fst snd].
  - apply IH; exact F.
  - discriminate.
  - intros _. revert Eb. rewrite rl_body_eq3. destruct (snd (rl_fill s fl)) as [o|] eqn:Eo; intros Eb.
    + cbn [snd] in Eb. subst o. exfalso. exact (rfillQ s fl b F Eo).
    + pose proof (ex_st_bflush0 (fst (rl_tally (rl_run (fst (rl_fill s fl))))) (snd (rl_tally (rl_run (fst (rl_fill s fl)))))) as X.
      rewrite Eb in X. exact X.
Qed.

Lemma floopQ : forall fuel s fl, fl <> Z_NO_FLUSH -> forall bs, snd (deflate_fast_loop fuel s fl) = Some bs ->
  cs_avail_out (ds_strm (fst (deflate_fast_loop fuel s fl))) = 0.
Proof.
  induction fuel as [|f IH]; intros s fl F bs; [cbn; discriminate|].
  rewrite loop_step. destruct (snd (st_body s fl)) as [| |b] eqn:Eb; cbn [fst snd].
  - apply IH; exact F.
  - discriminate.
  - intros _. revert Eb. rewrite st_body_eq2. destruct (snd (st_fill s fl)) as [o|] eqn:Eo; intros Eb.
    + cbn [snd] in Eb. subst o. exfalso. exact (sfillQ s fl b F Eo).
    + unfold st_rest in Eb |- *.
      match type of Eb with snd (st_bflush ?a ?c) = _ => pose proof (ex_st_bflush a c) as X end.
      rewrite Eb in X. exact X.
Qed.

Lemma decideQ : forall x b, snd (st_decide x) = LRet b -> cs_avail_out (ds_strm (fst (st_decide x))) = 0.
Proof.
  intros x b. unfold st_decide. destruct (dist_cond x).
  - intros Eb. pose proof (ex_st_bflush (fst (st_sdist x)) (snd (st_sdist x))) as X. rewrite Eb in X. exact X.
  - destruct (negb _).
    + unfold st_slit. destruct (tr_tally_lit _ _) as [s1 b1]. cbv zeta.
      match goal with |- context [cs_avail_out (ds_strm ?y) =? 0] => destruct (Z.eqb_spec (cs_avail_out (ds_strm y)) 0) as [A|A] end;
        cbn [fst snd]; [intros _; exact A | intros H; discriminate H].
    + unfold st_avail. cbn [snd]. intros H; discriminate H.
Qed.

Lemma sloopQ : forall fuel s fl, fl <> Z_NO_FLUSH -> forall bs, snd (deflate_slow_loop fuel s fl) = Some bs ->
  cs_avail_out (ds_strm (fst (deflate_slow_loop fuel s fl))) = 0.
Proof.
  induction fuel as [|f IH]; intros s fl F bs; [cbn; discriminate|].
  rewrite sloop_step'. destruct (snd (st_sbody s fl)) as [| |b] eqn:Eb; cbn [fst snd].
  - apply IH; exact F.
  - discriminate.
  - intros _. revert Eb. unfold st_sbody. destruct (snd (st_fill s fl)) as [o|] eqn:Eo; intros Eb.
    + cbn [snd] in Eb. subst o. exfalso. exact (sfillQ s fl b F Eo).
    + unfold st_srest in Eb |- *. exact (decideQ _ b Eb).
Qed.

Lemma huffQ : forall s fl, fl <> Z_NO_FLUSH -> snd (deflate_huff s fl) = need_more ->
  cs_avail_out (ds_strm (fst (deflate_huff s fl))) = 0.
Proof.
  intros s fl F. unfold deflate_huff. pose proof (hloopQ (lz_fuel s) s fl F) as L.
  destruct (deflate_huff_loop (lz_fuel s) s fl) as [L0 [bs|]]; cbn [fst snd] in L |- *.
  - intros _. exact (L bs eq_refl).
  - apply tailQ.
Qed.

Lemma rleQ : forall s fl, fl <> Z_NO_FLUSH -> snd (deflate_rle s fl) = need_more ->
  cs_avail_out (ds_strm (fst (deflate_rle s fl))) = 0.
Proof.
  intros s fl F. unfold deflate_rle. pose proof (rloopQ (lz_fuel s) s fl F) as L.
  destruct (deflate_rle_loop (lz_fuel s) s fl) as [L0 [bs|]]; cbn [fst snd] in L |- *.
  - intros _. exact (L bs eq_refl).
  - apply tailQ.
Qed.

Lemma fastQ : forall s fl, fl <> Z_NO_FLUSH -> snd (deflate_fast s fl) = need_more ->
  cs_avail_out (ds_strm (fst (deflate_fast s fl))) = 0.
Proof.
  intros s fl F. rewrite deflate_fast_eq. pose proof (floopQ (lz_fuel s) s fl F) as L.
  destruct (deflate_fast_loop (lz_fuel s) s fl) as [L0 [bs|]]; cbn [fst snd] in L |- *.
  - intros _. exact (L bs eq_refl).
  - apply tailQ.
Qed.

Lemma slowQ : forall s fl, fl <> Z_NO_FLUSH -> snd (deflate_slow s fl) = need_more ->
  cs_avail_out (ds_strm (fst (deflate_slow s fl))) = 0.
Proof.
  intros s fl F. rewrite deflate_slow_eq. pose proof (sloopQ (lz_fuel s) s fl F) as L.
  destruct (deflate_slow_loop (lz_fuel s) s fl) as [L0 [bs|]]; cbn [fst snd] in L |- *.
  - intros _. exact (L bs eq_refl).
  - cbv zeta. apply tailQ.
Qed.

(** ** stored: need_more after its final block (flushed) or with nothing pending *)

Lemma storedQ : forall c0 s fl, BFPRE c0 s fl -> dmode s = 0 -> snd (deflate_stored s fl) = need_more ->
  ds_pending (fst (deflate_stored s fl)) = 0 \/ cs_avail_out (ds_strm (fst (deflate_stored s fl))) = 0.
Proof.
  intros c0 s fl (HC0 & HDC & Hp & Hst & _) Hm.
  assert (HS : RefDeflSafeL0.SI c0 s s).
  { split; [exact HDC|]. split; [reflexivity|]. split; [exact Hm|]. split; [exact Hst|]. split; [apply OUTLE_refl | exact Hp]. }
  pose proof (SI_facts c0 s HC0 s HS) as (D & X & V & Sw & Sl & Epbs & _).
  rewrite deflate_stored_eq. cbv zeta.
  set (mb := wrap32 (MIN (ds_pending_buf_size s - 5) (ds_w_size s))).
  set (fuel := Z.to_nat (cs_avail_out (ds_strm s) + 1)).
  destruct (loop_stage c0 s fl HC0 fuel s mb HS) as [HSL HaiL].
  set (sL := fst (deflate_stored_loop fuel s fl mb)) in *.
  set (last := snd (deflate_stored_loop fuel s fl mb)) in *.
  clearbody sL last.
  set (u := wrap32 (cs_avail_in (ds_strm s) - cs_avail_in (ds_strm sL))).
  destruct (negb (last =? 0)); [cbn [snd]; intros H; discriminate H|].
  destruct (_ && _ && _ && _); [cbn [snd]; intros H; discriminate H|].
  intros Enm.
  (* the state before st_final has the kit's invariant only through the stages; we need its pending = 0, which
     [final_stage]'s pre gives: we redo the stage walk *)
  assert (HSW : forall t, RefDeflSafeL0.SI c0 s t -> 0 <= u <= cs_next_in (ds_strm t) -> RefDeflSafeL0.SI c0 s (hw_st (st_wupd t u))).
  { intros t Ht Hu. pose proof (wupd_stage c0 s HC0 t u Ht Hu) as W. cbv zeta in W. destruct W as (HSW & _).
    exact (proj1 (hw_stage c0 s HC0 _ HSW)). }
  revert Enm.
  set (s2 := hw_st (st_wupd sL u)).
  assert (HS2 : RefDeflSafeL0.SI c0 s s2).
  { apply HSW; [exact HSL|].
    pose proof (SI_facts c0 s HC0 sL HSL) as (_ & _ & VL & _).
    pose proof (sv_inlen _ _ V) as Il. pose proof (sv_inlen _ _ VL) as IlL. pose proof (sv_nin _ _ V) as Ni.
    pose proof (sv_ain _ _ V) as Ai. pose proof (sv_ain _ _ VL) as AiL.
    subst u. rewrite wrap32_id by lia. lia. }
  clearbody s2.
  pose proof (SI_facts c0 s HC0 s2 HS2) as (_ & _ & _ & Sw2 & _ & _ & _ & Hbs2 & _ & _ & Hstr2 & Ewsz2 & _).
  assert (Ehave : wrap32 (ds_window_size s2 - ds_strstart s2) = 2 * ds_w_size s2 - ds_strstart s2)
    by (rewrite Ewsz2; apply wrap32_id; lia).
  rewrite Ehave.
  pose proof (slide3_stage c0 s HC0 s2 _ HS2 eq_refl) as SL3. cbv zeta in SL3. destruct SL3 as (HS3 & _ & Ehave3 & Ews3).
  destruct (st_slide3 s2 (2 * ds_w_size s2 - ds_strstart s2)) as [s3 have]. cbn [fst snd] in HS3, Ehave3, Ews3 |- *.
  pose proof (SI_facts c0 s HC0 s3 HS3) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hstr3 & _ & _ & _ & _ & _ & _ & Hai3 & _).
  assert (Hfm : 0 <= fmin have (cs_avail_in (ds_strm s3)) <= cs_avail_in (ds_strm s3)
                /\ fmin have (cs_avail_in (ds_strm s3)) <= 2 * ds_w_size s3 - ds_strstart s3).
  { unfold fmin. rewrite Ehave3, Ews3.
    destruct (Z.ltb_spec (cs_avail_in (ds_strm s3)) (2 * ds_w_size s2 - ds_strstart s3)); lia. }
  pose proof (fillw_stage c0 s HC0 s3 _ HS3 (proj1 Hfm) (proj2 Hfm)) as FW. cbv zeta in FW. destruct FW as (HS4 & _).
  pose proof (hw_stage c0 s HC0 _ HS4) as (HS5 & _).
  set (s5 := hw_st (st_fillw s3 (fmin have (cs_avail_in (ds_strm s3))))) in *. clearbody s5.
  pose proof HS5 as (_ & _ & _ & _ & _ & Hp5).
  pose proof (SI_facts c0 s HC0 s5 HS5) as (D5 & _ & V5 & _ & Sl5 & Epbs5 & _ & _ & _ & _ & _ & _ & _ & _ & Hbv5 & Hbb5 & Hao5 & _).
  rewrite st_final_eq. destruct (fin_cond s5 fl); cbn [fst snd]; [| intros _; left; exact Hp5].
  intros _. unfold st_femit.
  pose proof (sb_hdr_eq s5 ltac:(lia)) as [Eh Hh].
  assert (Th : 0 <= t_have s5 <= 65535).
  { unfold t_have, MIN, MAX_STORED. change (Z.shiftr (ds_bi_valid s5 + 42) 3) with (sb_hdr s5). rewrite Eh, Epbs5.
    destruct (Z.ltb_spec 65535 (ds_lit_bufsize s5 * 4 - (ds_bi_valid s5 + 42) / 2 ^ 3)); lia. }
  assert (Hfl : 0 <= fin_len s5 <= 65535).
  { unfold fin_len, MIN. pose proof (wrap32_range (ds_strstart s5 - ds_block_start s5)).
    destruct (Z.ltb_spec (t_have s5) (wrap32 (ds_strstart s5 - ds_block_start s5))); lia. }
  pose proof (tsb_facts s5 (Some (ds_block_start s5)) (fin_len s5) (fin_last s5 fl) ltac:(lia) Hbb5) as T. cbv zeta in T.
  destruct T as (F1 & F2 & _ & _ & F5 & _).
  set (s1 := tr_stored_block s5 (Some (ds_block_start s5)) (fin_len s5) (fin_last s5 fl)) in *. clearbody s1.
  apply fp_pz; dsred; [rewrite F5; lia | rewrite F1, Hp5; lia | rewrite F1, Hp5; lia].
Qed.

Lemma rcfQ : forall c0 s fl, BFPRE c0 s fl -> fl <> Z_NO_FLUSH -> snd (run_compress_func s fl) = need_more ->
  ds_pending (fst (run_compress_func s fl)) = 0 \/ cs_avail_out (ds_strm (fst (run_compress_func s fl))) = 0.
Proof.
  intros c0 s fl HP F. rewrite run_compress_func_dmode. pose proof (dmode_range s) as R.
  assert (C : dmode s = 0 \/ dmode s = 1 \/ dmode s = 2 \/ dmode s = 3 \/ dmode s = 4) by lia.
  destruct C as [C|[C|[C|[C|C]]]]; rewrite C.
  - exact (storedQ c0 s fl HP C).
  - intros E. right. exact (huffQ s fl F E).
  - intros E. right. exact (rleQ s fl F E).
  - intros E. right. exact (fastQ s fl F E).
  - intros E. right. exact (slowQ s fl F E).
Qed.

(** ** last_flush through a block_done end *)

Lemma lf_bdone : forall s fl, ds_last_flush (bdone_st s fl) = ds_last_flush s.
Proof.
  intros s fl. unfold bdone_st. destruct (fl =? Z_PARTIAL_FLUSH).
  - unfold tr_align, send_code. cbv zeta.
    rewrite (k_bi_flush ds_last_flush true true keeps_ds_last_flush eq_refl),
      !(k_send_bits ds_last_flush true true keeps_ds_last_flush eq_refl).
    reflexivity.
  - destruct (negb _); [| reflexivity]. cbv zeta. rewrite <- (lf_tr_stored_block s None 0 0).
    generalize (tr_stored_block s None 0 0). intros T. destruct (_ =? Z_FULL_FLUSH); [| reflexivity].
    destruct (_ =? 0); reflexivity.
Qed.

(** ** the next call: at flush 1-3, nothing pending and last_flush = flush, no input: the rank test *)

Lemma quiet2 : forall x zc' fl, deflateStateCheck x = false -> ds_pending x = 0 -> ds_last_flush x = fl ->
  1 <= fl <= 3 -> zc_input zc' = [] -> 0 < zc_avail_out zc' ->
  cs_out_rev (ds_strm (fst (deflate_core (set_strm x (cstrm_of_call zc')) fl))) = [].
Proof.
  intros x zc' fl HC Hp Hlf Hfl Hin Hao.
  set (y := set_strm x (cstrm_of_call zc')).
  assert (Cy : deflateStateCheck y = false) by exact HC.
  assert (Py : ds_pending y = 0) by exact Hp.
  assert (Ly : ds_last_flush y = fl) by exact Hlf.
  assert (Ay : cs_avail_out (ds_strm y) = zc_avail_out zc') by reflexivity.
  assert (Iy : cs_avail_in (ds_strm y) = 0) by (subst y; cbn; rewrite Hin; reflexivity).
  assert (Oy : cs_out_rev (ds_strm y) = []) by reflexivity.
  clearbody y.
  unfold deflate_core. rewrite Cy.
  replace (Z_BLOCK <? fl) with false by (symmetry; apply Z.ltb_ge; unfold Z_BLOCK; lia).
  replace (fl <? 0) with false by (symmetry; apply Z.ltb_ge; lia).
  replace (fl =? Z_FINISH) with false by (symmetry; apply Z.eqb_neq; unfold Z_FINISH; lia).
  cbn [orb negb].
  destruct ((ds_status y =? FINISH_STATE) && true); [cbn [fst]; rewrite err_return_fst; exact Oy|].
  replace (cs_avail_out (ds_strm y) =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  cbv zeta.
  change (ds_pending (set_last_flush y fl)) with (ds_pending y). rewrite Py.
  change (cs_avail_in (ds_strm (set_last_flush y fl))) with (cs_avail_in (ds_strm y)). rewrite Iy, Ly, Z.leb_refl.
  cbn [Z.eqb negb andb].
  pose proof (err_return_fst (set_last_flush y fl) Z_BUF_ERROR) as EF.
  destruct (err_return (set_last_flush y fl) Z_BUF_ERROR) as [s' rc'].
  cbn [fst] in EF |- *. rewrite EF. exact Oy.
Qed.

Section Core.
  Variable c0 : cstrm.
  Variable s0 : deflate_state.
  Hypothesis HC0 : C0OK' c0.
  Hypothesis Hs0 : ds_strm s0 = c0.
  Hypothesis D0 : dwf s0.
  Let HC0w : C0OK c0 := c0'_ok _ HC0.
  Local Notation ST := (RefDeflSafeI4.ST c0 s0).
  Local Notation Hst := stored_bf_spec.
  Local Notation Hhf := (huff_bf_spec FB_CALL_ok).
  Local Notation Hrl := (rle_bf_spec FB_CALL_ok).
  Local Notation Hfa := (fast_bf_spec FB_CALL_ok).
  Local Notation Hsl := (slow_bf_spec FB_CALL_ok).

  Lemma fp_pz_DC : forall s, DC c0 s -> ds_pending (flush_pending s) = 0 \/ cs_avail_out (ds_strm (flush_pending s)) = 0.
  Proof.
    intros s HD. pose proof (DC_DOK c0 s HC0w HD) as OK. pose proof HD as [[D _] _].
    pose proof (dwf_sizes s D) as (_ & _ & Sl & _). pose proof (ok_pend _ OK) as Pd.
    apply fp_pz; [exact (proj1 (ok_aout _ OK)) | lia | lia].
  Qed.

  (** deflate_blocks at flush 1-3, from a state with nothing pending and last_flush = flush *)
  Lemma blocks_Q : forall s flush, ST s -> ds_pending s = 0 -> 1 <= flush <= 3 ->
    (ds_status s = FINISH_STATE -> cs_avail_in (ds_strm s) = 0) -> ds_last_flush s = flush ->
    (forall rc, snd (deflate_blocks s flush) = Some rc ->
       cs_avail_out (ds_strm (fst (deflate_blocks s flush))) = 0
       \/ (ds_pending (fst (deflate_blocks s flush)) = 0 /\ ds_last_flush (fst (deflate_blocks s flush)) = flush))
    /\ (snd (deflate_blocks s flush) = None ->
        ds_pending (fst (deflate_blocks s flush)) = 0 /\ ds_last_flush (fst (deflate_blocks s flush)) = flush).
  Proof.
    intros s flush HS Hp Hfl Hfin Hlf. pose proof HS as [H K]. pose proof H as [[D X] V].
    assert (Hfl5 : 0 <= flush <= 5) by lia.
    unfold deflate_blocks.
    match goal with |- context [if ?c then _ else (s, None)] => destruct c eqn:Hcond end.
    2:{ cbn [fst snd]. split; [intros rc HH; discriminate HH | intros _; split; assumption]. }
    assert (Hst0 : ds_status s <> FINISH_STATE).
    { intros Ef. rewrite (Hfin Ef), (dx_fin _ X Ef), Ef in Hcond. cbn in Hcond. rewrite andb_false_r in Hcond. discriminate Hcond. }
    assert (HP : BFPRE c0 s flush) by (split; [exact HC0|]; split; [exact H|]; split; [exact Hp|]; split; [exact Hst0 | exact Hfl5]).
    destruct (bf_call _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 s flush HS Hp Hst0 Hfl5) as [_ HPOST].
    pose proof (rcfQ c0 s flush HP ltac:(unfold Z_NO_FLUSH; lia)) as RQ.
    pose proof (rcf_ds_last_flush s flush) as LF. pose proof (rcf_fin s flush) as FN.
    destruct (run_compress_func s flush) as [s1 bst]. cbv beta iota zeta. cbn [fst snd] in RQ, LF, FN, HPOST.
    unfold BFPOST in HPOST. cbn [fst snd] in HPOST. destruct HPOST as (H1 & K1 & O1 & Pbd & Pfin & Pfd).
    unfold FINQ in FN.
    assert (NF : flush <> Z_FINISH) by (unfold Z_FINISH; lia).
    destruct bst; cbn [block_state_eqb orb].
    - (* need_more *)
      destruct (Z.eqb_spec (cs_avail_out (ds_strm s1)) 0) as [A|A]; cbn [fst snd].
      + split; [intros rc _; left; exact A | intros HH; discriminate HH].
      + split; [| intros HH; discriminate HH]. intros rc _. right.
        destruct (RQ eq_refl) as [P|P]; [| exfalso; exact (A P)]. split; [exact P | rewrite LF; exact Hlf].
    - (* block_done *)
      destruct (Pbd eq_refl) as (Hp1 & _ & Hma1).
      destruct (bdone_facts c0 s1 flush H1 Hp1 Hma1) as (B1 & _).
      match goal with |- context [flush_pending ?b] => replace b with (bdone_st s1 flush) by (unfold bdone_st; reflexivity) end.
      pose proof (fp_pz_DC _ B1) as PZ.
      assert (LB : ds_last_flush (flush_pending (bdone_st s1 flush)) = flush) by (rewrite lf_flush_pending, lf_bdone, LF; exact Hlf).
      set (F := flush_pending (bdone_st s1 flush)) in *. clearbody F.
      destruct (Z.eqb_spec (cs_avail_out (ds_strm F)) 0) as [A|A]; cbn [fst snd].
      + split; [intros rc _; left; exact A | intros HH; discriminate HH].
      + split; [intros rc HH; discriminate HH|]. intros _. split; [| exact LB].
        destruct PZ as [P|P]; [exact P | exfalso; exact (A P)].
    - (* finish_started: only at Z_FINISH *) exfalso. exact (NF (FN (or_introl eq_refl))).
    - (* finish_done: only at Z_FINISH *) exfalso. exact (NF (FN (or_intror eq_refl))).
  Qed.

  (** deflate_core at flush 1-3: a call that wrote something and left room has nothing pending and last_flush =
      flush *)
  Theorem core_Q : forall flush, ST s0 -> 1 <= flush <= 3 -> ds_status s0 <> INIT_STATE ->
    0 < olen (fst (deflate_core s0 flush)) -> 0 < cs_avail_out (ds_strm (fst (deflate_core s0 flush))) ->
    ds_pending (fst (deflate_core s0 flush)) = 0 /\ ds_last_flush (fst (deflate_core s0 flush)) = flush.
  Proof.
    intros flush HS0 Hfl Hni. pose proof HS0 as [H K]. pose proof H as [[D X] V].
    assert (O0 : olen s0 = 0) by (unfold olen; rewrite Hs0, (c0_out _ HC0w); reflexivity).
    assert (NF : flush <> Z_FINISH) by (unfold Z_FINISH; lia).
    unfold deflate_core. rewrite (df_status _ D).
    replace (Z_BLOCK <? flush) with false by (symmetry; apply Z.ltb_ge; unfold Z_BLOCK; lia).
    replace (flush <? 0) with false by (symmetry; apply Z.ltb_ge; lia). cbn [orb].
    destruct ((ds_status s0 =? FINISH_STATE) && negb (flush =? Z_FINISH)) eqn:Esf.
    { cbn [fst]. intros Hol _. exfalso. change (olen (fst (err_return s0 Z_STREAM_ERROR))) with (olen s0) in Hol. lia. }
    assert (Hsf : ds_status s0 <> FINISH_STATE).
    { intros E. rewrite E in Esf. replace (flush =? Z_FINISH) with false in Esf by (symmetry; apply Z.eqb_neq; exact NF).
      cbn in Esf. discriminate Esf. }
    destruct (Z.eqb_spec (cs_avail_out (ds_strm s0)) 0) as [Hao|Hao].
    { cbn [fst]. intros Hol _. exfalso. change (olen (fst (err_return s0 Z_BUF_ERROR))) with (olen s0) in Hol. lia. }
    cbv zeta.
    pose proof (ST_set_last_flush c0 s0 s0 flush HS0 ltac:(lia)) as HS1.
    assert (E1 : ds_strm (set_last_flush s0 flush) = c0 /\ ds_status (set_last_flush s0 flush) = ds_status s0
                 /\ ds_pending (set_last_flush s0 flush) = ds_pending s0 /\ olen (set_last_flush s0 flush) = 0
                 /\ ds_last_flush (set_last_flush s0 flush) = flush)
      by (split; [exact Hs0 | split; [reflexivity | split; [reflexivity | split; [exact O0 | reflexivity]]]]).
    set (s1 := set_last_flush s0 flush) in *. clearbody s1. destruct E1 as (Es1 & Ss1 & Ps1 & O1 & L1).
    match goal with |- context [let '(s, r) := ?head in _] => destruct head as [s2 r2] eqn:Ehead end.
    assert (H2 : ST s2 /\ ds_status s2 = ds_status s0 /\ cs_avail_in (ds_strm s2) = cs_avail_in c0
                 /\ (r2 = None -> ds_pending s2 = 0 /\ ds_last_flush s2 = flush)
                 /\ (forall rc, r2 = Some rc -> cs_avail_out (ds_strm s2) = 0 \/ olen s2 = 0)).
    { destruct (negb (ds_pending s1 =? 0)) eqn:Ep.
      - destruct (ST_flush_pending c0 s0 HC0 s1 HS1) as (HSf & _ & Hor & _ & Stf & _ & _ & Aif).
        assert (LF1 : ds_last_flush (flush_pending s1) = flush) by (rewrite lf_flush_pending; exact L1).
        destruct (Z.eqb_spec (cs_avail_out (ds_strm (flush_pending s1))) 0) as [Ea|Ea]; inversion Ehead; try subst s2; try subst r2.
        + split; [apply ST_set_last_flush; [exact HSf | lia]|].
          split; [change (ds_status (flush_pending s1) = ds_status s0); rewrite Stf; exact Ss1|].
          split; [change (cs_avail_in (ds_strm (flush_pending s1)) = cs_avail_in c0); rewrite Aif, Es1; reflexivity|].
          split; [intros HH; discriminate HH|]. intros rc _. left. exact Ea.
        + split; [exact HSf|]. split; [rewrite Stf; exact Ss1|]. split; [rewrite Aif, Es1; reflexivity|].
          split; [intros _; split; [destruct Hor as [Hor|Hor]; [exact Hor | exfalso; exact (Ea Hor)] | exact LF1]|].
          intros rc HH; discriminate HH.
      - destruct ((cs_avail_in (ds_strm s1) =? 0) && (RANK flush <=? RANK (ds_last_flush s0)) && negb (flush =? Z_FINISH)) eqn:Er.
        + unfold err_return in Ehead. inversion Ehead; try subst s2; try subst r2.
          split; [exact (ST_err_return c0 s0 s1 Z_BUF_ERROR HS1)|].
          split; [exact Ss1|]. split; [cbn; rewrite Es1; reflexivity|].
          split; [intros HH; discriminate HH|]. intros rc _. right. exact O1.
        + inversion Ehead; try subst s2; try subst r2. split; [exact HS1|].
          split; [exact Ss1|]. split; [rewrite Es1; reflexivity|].
          split; [intros _; split; [destruct (Z.eqb_spec (ds_pending s1) 0); [assumption | discriminate Ep] | exact L1]|].
          intros rc HH; discriminate HH. }
    clear Ehead. destruct H2 as (HS2 & Ss2 & Ai2 & Hn2 & Hs2).
    destruct r2 as [rc|].
    { cbn [fst]. intros Hol Hao'. exfalso. destruct (Hs2 rc eq_refl) as [A|A]; lia. }
    destruct (Hn2 eq_refl) as [Hp2 L2].
    replace (ds_status s2 =? FINISH_STATE) with false by (symmetry; apply Z.eqb_neq; rewrite Ss2; exact Hsf).
    cbn [andb].
    assert (HI2 : (ds_status s2 =? INIT_STATE) = false) by (apply Z.eqb_neq; rewrite Ss2; exact Hni).
    rewrite HI2. cbn [andb]. rewrite HI2. cbn [andb].
    rewrite deflate_gzip_header_eq.
    match goal with |- context [let '(s, r) := ?head in _] => destruct head as [s6 r6] eqn:Ehead end.
    assert (H6 : ST s6 /\ (r6 = None -> ds_pending s6 = 0 /\ ds_last_flush s6 = flush
                                        /\ cs_avail_in (ds_strm s6) = cs_avail_in (ds_strm s2)
                                        /\ ds_status s6 <> FINISH_STATE)
                 /\ (forall rc, r6 = Some rc -> cs_avail_out (ds_strm s6) = 0)).
    { destruct (Z.eqb_spec (ds_status s2) GZIP_STATE) as [E|E].
      - destruct (hdr_gzip c0 s0 HC0 Hs0 D0 s2 HS2 Hp2 E) as (_ & HSz & Stz & Horz & Aiz & _).
        assert (LZ : ds_last_flush (flush_pending (gzhdr_st s2)) = flush).
        { rewrite lf_flush_pending. unfold gzhdr_st. cbv zeta. exact L2. }
        cbv zeta in Ehead. set (F := flush_pending (gzhdr_st s2)) in *. clearbody F.
        destruct (negb (ds_pending F =? 0)) eqn:Ep; inversion Ehead; try subst s6; try subst r6.
        + split; [apply ST_set_last_flush; [exact HSz | lia]|].
          split; [intros HH; discriminate HH|]. intros rc _.
          destruct Horz as [P|P]; [rewrite P in Ep; discriminate Ep | exact P].
        + split; [exact HSz|]. split; [| intros rc HH; discriminate HH]. intros _. rewrite Aiz, Stz.
          split; [destruct (Z.eqb_spec (ds_pending F) 0); [assumption | discriminate Ep]|].
          split; [exact LZ|]. split; [reflexivity | unfold BUSY_STATE, FINISH_STATE; lia].
      - inversion Ehead; try subst s6; try subst r6. split; [exact HS2|].
        split; [intros _; split; [exact Hp2 | split; [exact L2 | split; [reflexivity | rewrite Ss2; exact Hsf]]]|].
        intros rc HH; discriminate HH. }
    clear Ehead. destruct H6 as (HS6 & Hn6 & Hs6).
    destruct r6 as [rc|].
    { cbn [fst]. intros _ Hao'. exfalso. rewrite (Hs6 rc eq_refl) in Hao'. lia. }
    destruct (Hn6 eq_refl) as (Hp6 & L6 & Ai6 & Sf6).
    assert (Hfin6 : ds_status s6 = FINISH_STATE -> cs_avail_in (ds_strm s6) = 0) by (intros E; exfalso; exact (Sf6 E)).
    destruct (blocks_stage _ _ _ _ Hst Hhf Hrl Hfa Hsl c0 s0 HC0 Hs0 D0 s6 flush HS6 Hp6 ltac:(lia) Hfin6) as (_ & _ & Hr).
    destruct (blocks_Q s6 flush HS6 Hp6 Hfl Hfin6 L6) as [BQ1 BQ2].
    destruct (deflate_blocks s6 flush) as [s7 r7]. cbn [fst snd] in Hr, BQ1, BQ2.
    destruct r7 as [rc|].
    { cbn [fst]. intros _ Hao'. destruct (BQ1 rc eq_refl) as [A|A]; [exfalso; lia | exact A]. }
    replace (negb (flush =? Z_FINISH)) with true by (symmetry; apply negb_true_iff, Z.eqb_neq; exact NF).
    cbn [fst]. intros _ _. exact (BQ2 eq_refl).
  Qed.
End Core.

(** ** E2 in the call shape *)
Section Call.
  Variables (ds : deflate_state) (zc : ZCall) (flush : Z).
  Hypothesis HINV : dinvq ds.
  Hypothesis HZC : dcall_wf zc.
  Hypothesis HFL : 0 <= flush <= Z_BLOCK.
  Hypothesis HIL : zlength (zc_input zc) < 2^31.
  Hypothesis HAO : zc_avail_out zc < 2^31.

  Let d0 := set_strm ds (cstrm_of_call zc).
  Let x1 := fst (deflate_core d0 flush).

  Theorem deflate_core_quiet13 : (flush = Z_PARTIAL_FLUSH \/ flush = Z_SYNC_FLUSH \/ flush = Z_FULL_FLUSH) ->
    0 < Z.of_nat (length (cs_out_rev (ds_strm x1))) < zc_avail_out zc ->
    forall zc', zc_input zc' = [] -> 0 < zc_avail_out zc' ->
    cs_out_rev (ds_strm (fst (deflate_core (set_strm x1 (cstrm_of_call zc')) flush))) = [].
  Proof using HINV HZC HFL HIL HAO.
    intros Hf Hroom zc' Hin' Hao'.
    destruct HINV as [HI _].
    pose proof (C0OK'_of_call zc HZC) as HC0.
    pose proof (ai_ST0 ds zc HI HZC) as HS.
    assert (D0 : dwf d0) by exact (proj1 (proj1 (proj1 HS))).
    assert (Hfl : 1 <= flush <= 3) by (unfold Z_PARTIAL_FLUSH, Z_SYNC_FLUSH, Z_FULL_FLUSH in Hf; lia).
    pose proof (core_result _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok)
                  (fast_bf_spec FB_CALL_ok) (slow_bf_spec FB_CALL_ok) (cstrm_of_call zc) d0 HC0 eq_refl D0 flush HS
                  ltac:(lia)) as HS1.
    assert (Hni : ds_status d0 <> INIT_STATE).
    { destruct HI as (_ & [_ P2] & _). change (ds_status d0) with (ds_status ds).
      unfold INIT_STATE, GZIP_STATE, BUSY_STATE, FINISH_STATE in *. lia. }
    pose proof HS1 as [[[D1 _] V1] _].
    pose proof (sv_out _ _ V1) as SO. cbn [cstrm_of_call cs_out_rev cs_avail_out] in SO. unfold zlen in SO. cbn [length Z.of_nat] in SO.
    fold x1 in D1, V1, SO.
    destruct (core_Q (cstrm_of_call zc) d0 HC0 eq_refl D0 flush HS Hfl Hni ltac:(fold x1; unfold olen; lia)
                ltac:(fold x1; lia)) as [P1 L1].
    fold x1 in P1, L1.
    exact (quiet2 x1 zc' flush (df_status _ D1) P1 L1 Hfl Hin' Hao').
  Qed.
End Call.
