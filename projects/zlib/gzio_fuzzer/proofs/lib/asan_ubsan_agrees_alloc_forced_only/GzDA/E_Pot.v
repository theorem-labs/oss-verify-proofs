(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_small_fuzzer/proofs/lib/plain_halts_any_exit/Z/BoundSlow.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 86 of its 129 lines of code are new or changed and 1291 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzDA/E_Pot.v of this fuzz target, with its module paths changed. *)
(** * GzDA.E_Pot: the output budget [ebud] (HDEF's dbud) and the step laws it obeys

    [ebud s] bounds what deflate may still write from [s] with no new input: the pending bytes and bits
    ([BoundTfb.Mloc]), 6 bytes per buffered symbol, per pending lazy literal and per window byte not yet in a block,
    12 per lookahead byte, and a reserve [Rres] for the gzip header (10), the final block (5) and the trailer (8).
    Every deflate call keeps [EG s = olen s + ebud s - 12 * next_in s] from growing, except by 5 at a
    Z_PARTIAL_FLUSH / Z_SYNC_FLUSH / Z_FULL_FLUSH call (its flush marker).  This file has the laws of the pieces:
    fill_window keeps [EG] ([EG_fill_window]); a block flush through [tr_flush_block] does not raise it unless the
    block has no symbol, and then by at most 5 ([tfb6], [EG_fbo]); flush_pending keeps it ([EG_flush_pending]);
    a header or trailer byte adds 1 ([EG_put_byte]). *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Z Require Import ZIface DeflateState Trees DeflateLz FillWinModel CompressModel
  TrSmallModel FlushBlockModel DeflateOverlay RefDeflSafeZ RefDeflSafeFB RefDeflSafeE1 RefDeflSafeE3 RefDeflSafeE5
  OverlayCoreL BoundArith BoundTfb RefDeflFastM RefDeflFast1 BoundMc RefDeflSafeW RefDeflSafeLW BoundFw RefDeflateRel
  RefDeflSafeI1 RefDeflSafeLF.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

(** the fixed costs not yet paid: the gzip header, the final block, the trailer *)
Definition Rres (s : deflate_state) : Z :=
  (if ds_status s =? GZIP_STATE then 10 else 0) + (if ds_status s =? FINISH_STATE then 0 else 5)
  + (if 0 <? ds_wrap s then 8 else 0).

Definition ebud (s : deflate_state) : Z :=
  Mloc s + 6 * nsym s + 6 * ds_match_available s + 6 * (ds_strstart s - ds_block_start s) + 12 * ds_lookahead s
  + Rres s.

(** the quantity a deflate call keeps from growing *)
Definition EG (s : deflate_state) : Z := olen s + ebud s - 12 * cs_next_in (ds_strm s).

Lemma Rres_range : forall s, 0 <= Rres s <= 23.
Proof. intros s. unfold Rres. destruct (_ =? GZIP_STATE), (_ =? FINISH_STATE), (0 <? _); lia. Qed.

Lemma ebud_nonneg : forall s, DD s -> 0 <= ebud s.
Proof.
  intros s [D X]. unfold ebud, Mloc.
  pose proof (df_pend _ D) as (_ & P & _). pose proof (df_bi _ D) as ((Bv & _) & _). pose proof (df_look _ D) as L.
  pose proof (cdiv8_nonneg (ds_bi_valid s) Bv). pose proof (dx_nsym _ X). pose proof (dx_ma _ X). pose proof (Rres_range s).
  assert (SB : 0 <= ds_strstart s - ds_block_start s).
  { destruct (Z.eq_dec (dmode s) 0) as [M0|M0]; [pose proof (dx_st0 _ X M0) | pose proof (dx_ext _ X M0)]; lia. }
  lia.
Qed.

Lemma EG_fill_window : forall s, EG (fill_window s) = EG s.
Proof.
  intros s. pose proof (fill_window_keep s) as K. pose proof (fwG_fields _ _ (fwG_fill_window s)) as (_ & ED & EI & _ & _).
  pose proof (CF_fields _ _ (CF_fill_window s)) as (_ & _ & EW & ES & _).
  destruct K as (Kp & _ & Kbv & _ & _ & _ & _ & Ksn & _ & _ & _ & _ & _ & Kma & _ & _ & _ & Kor & _ & _ & Kla).
  unfold EG, ebud, Rres, Mloc, olen, nsym. rewrite Kp, Kbv, Ksn, Kma, Kor, EW, ES. lia.
Qed.

(** a block through [tr_flush_block]: at most 6 bytes per symbol and per byte of the block, or 5 when it has no
    symbol *)
Theorem tfb6 : forall s last, fb_entry s last ->
  Mloc (tr_flush_block s (fb_buf s) (fb_len s) last)
  <= cdiv8 (ds_bi_valid s) + 6 * nsym s + 6 * (ds_strstart s - ds_block_start s) + (if nsym s =? 0 then 5 else 0).
Proof.
  intros s last FE.
  pose proof (X6n s last FE) as (P1 & P2 & P3 & P4 & _). pose proof (FEn s last FE) as (F1 & F2 & F3 & F4 & F5 & F6 & F7 & F8 & F9 & _).
  pose proof (fe_diff _ _ FE) as Fd.
  assert (Elen : fb_len s = ds_strstart s - ds_block_start s) by (unfold fb_len; apply wrap64_id; lia).
  pose proof (emit_facts s last FE overlay_core_proof) as EF. cbv zeta in EF. destruct EF as [EMy _].
  assert (EPRE : tfb_pre s (fb_buf s) (fb_len s) last = tfb_emit (tfb_branch (ov_X6 s) (fb_buf s) (fb_len s)) (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) by (apply tfb_pre_ov; lia).
  rewrite tr_flush_block_eq, EPRE.
  set (d := tfb_branch (ov_X6 s) (fb_buf s) (fb_len s)) in *.
  set (y := tfb_emit d (ov_X6 s) (ov_mb s) (fb_buf s) (fb_len s) last) in *.
  pose proof (em_bv _ _ EMy) as BVy.
  assert (EFIN : Mloc (tfb_fin last y) = Mloc y).
  { unfold tfb_fin. cbv zeta. pose proof (init_block_facts y) as IB.
    assert (EI : Mloc (init_block y) = Mloc y) by (unfold Mloc; rewrite (ib_pend _ _ IB), (ib_bv _ _ IB); reflexivity).
    destruct (negb (last =? 0)); [| exact EI]. rewrite Mloc_bi_windup by (rewrite (ib_bv _ _ IB); exact BVy). exact EI. }
  rewrite EFIN, Mloc_W.
  pose proof (stat_val s last FE) as [SV SB].
  pose proof (tp_opt _ (tree_phase s (OP s last FE))) as HO. pose proof (tp_stat_range _ (tree_phase s (OP s last FE))) as HS.
  assert (KS : cdiv8 (ds_static_len (ov_X6 s) + 3) <= 6 * nsym s + (if nsym s =? 0 then 5 else 0)).
  { rewrite SV. unfold cdiv8. destruct (Z.eqb_spec (nsym s) 0) as [N0|N0].
    - Z.to_euclidean_division_equations. lia.
    - Z.to_euclidean_division_equations. lia. }
  assert (KN : 0 <= (if nsym s =? 0 then 5 else 0)) by (destruct (_ =? 0); lia).
  destruct (branch_cases (ov_X6 s) (fb_buf s) (fb_len s)) as [E|[E|E]]; fold d in E.
  - subst y. rewrite E. rewrite (stat_W s last FE E).
    replace (ds_bi_valid s + 3 + ds_static_len (ov_X6 s)) with (ds_bi_valid s + (ds_static_len (ov_X6 s) + 3)) by lia.
    pose proof (cdiv8_add (ds_bi_valid s) (ds_static_len (ov_X6 s) + 3) ltac:(lia) ltac:(lia)). lia.
  - subst y. rewrite E. destruct (dyn_W s last FE overlay_core_proof E) as [WD LT].
    pose proof (cdiv8_le _ _ WD) as C1.
    replace (ds_bi_valid s + 3 + ds_opt_len (ov_X6 s)) with (ds_bi_valid s + (ds_opt_len (ov_X6 s) + 3)) in C1 by lia.
    pose proof (cdiv8_add (ds_bi_valid s) (ds_opt_len (ov_X6 s) + 3) ltac:(lia) ltac:(lia)).
    pose proof (cdiv8_le (ds_opt_len (ov_X6 s) + 3) (ds_static_len (ov_X6 s) + 3) ltac:(lia)). lia.
  - subst y. rewrite E. destruct (sto_W s last FE E) as [WS _]. rewrite WS.
    pose proof (tsb_hP_small (ov_X6 s) P2 ltac:(rewrite P4; lia)) as HP. rewrite P4 in HP.
    unfold cdiv8 at 1. replace (8 * (tsb_hP (ov_X6 s) + 4 + fb_len s) + 7) with (7 + (tsb_hP (ov_X6 s) + 4 + fb_len s) * 8) by lia.
    rewrite Z.div_add by lia. change (7 / 8) with 0.
    destruct (Z.eqb_spec (nsym s) 0); lia.
Qed.

(** the fields a deflate step's potential reads, besides the pending bytes and bits *)
Definition EV (s : deflate_state) :=
  (ds_strstart s, ds_block_start s, ds_lookahead s, ds_sym_next s, ds_match_available s, ds_status s, ds_wrap s,
   cs_next_in (ds_strm s)).

Lemma EV_fields : forall a b, EV b = EV a ->
  ds_strstart b = ds_strstart a /\ ds_block_start b = ds_block_start a /\ ds_lookahead b = ds_lookahead a
  /\ ds_sym_next b = ds_sym_next a /\ ds_match_available b = ds_match_available a /\ ds_status b = ds_status a
  /\ ds_wrap b = ds_wrap a /\ cs_next_in (ds_strm b) = cs_next_in (ds_strm a).
Proof.
  intros a b E. unfold EV in E.
  repeat match type of E with (_, _) = (_, _) => apply pair_equal_spec in E; destruct E as [E ?] end.
  repeat split; assumption.
Qed.

Lemma EG_EV : forall a b, EV b = EV a -> Mc b = Mc a -> EG b = EG a.
Proof.
  intros a b E M. pose proof (EV_fields a b E) as (E1 & E2 & E3 & E4 & E5 & E6 & E7 & E8).
  unfold EG, ebud, Rres, nsym. unfold Mc in M. rewrite E1, E2, E3, E4, E5, E6, E7, E8. lia.
Qed.

Lemma EV_tr_flush_bits : forall s, EV (tr_flush_bits s) = EV s.
Proof. intros s. destruct (tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; reflexivity. Qed.

Lemma EV_flush_pending : forall s, EV (flush_pending s) = EV s.
Proof.
  intros s. rewrite flush_pending_eq. cbv zeta.
  assert (ET : forall u len, EV (fp_tail u len) = EV u) by (intros u len; unfold fp_tail, cs_emit; destruct (_ =? 0); reflexivity).
  destruct (_ =? 0); rewrite ?ET; apply EV_tr_flush_bits.
Qed.

Lemma EG_flush_pending : forall s, 0 <= ds_bi_valid s <= 16 -> 0 <= ds_pending (tr_flush_bits s) < 2 ^ 32 ->
  0 <= cs_avail_out (ds_strm (tr_flush_bits s)) -> EG (flush_pending s) = EG s.
Proof. intros s Hb Hp Ha. apply EG_EV; [apply EV_flush_pending | exact (Mc_flush_pending s Hb Hp Ha)]. Qed.

(** a block flush on variable states: [x'] after the flush, [m8] the block's [Mloc] *)
Lemma EG_step_fbo : forall x x' m8,
  Mc x' = olen x + m8 ->
  m8 <= cdiv8 (ds_bi_valid x) + 6 * nsym x + 6 * (ds_strstart x - ds_block_start x) + (if nsym x =? 0 then 5 else 0) ->
  ds_pending x = 0 -> ds_match_available x' = ds_match_available x -> ds_wrap x' = ds_wrap x ->
  ds_status x' = ds_status x -> ds_strstart x' = ds_strstart x -> ds_block_start x' = ds_strstart x ->
  ds_lookahead x' = ds_lookahead x -> ds_sym_next x' = 0 -> cs_next_in (ds_strm x') = cs_next_in (ds_strm x) ->
  EG x' <= EG x + (if nsym x =? 0 then 5 else 0).
Proof.
  intros x x' m8 EM TB Hp Ema Ewr Est Estr Ebs Elook Esn Enin.
  assert (N' : nsym x' = 0) by (unfold nsym; rewrite Esn; reflexivity).
  assert (Mx : Mloc x = cdiv8 (ds_bi_valid x)) by (unfold Mloc; rewrite Hp; lia).
  unfold EG, ebud, Rres. unfold Mc in EM. rewrite N', Ema, Ewr, Est, Estr, Ebs, Elook, Enin. lia.
Qed.

(** a block flush ([flush_block_only]), from the fields the kit's [flush_block_only_facts] gives *)
Lemma EG_fbo : forall x last, fb_entry x last -> fb_post x last (tr_flush_block x (fb_buf x) (fb_len x) last) ->
  0 <= cs_avail_out (ds_strm x) -> 2048 <= ds_lit_bufsize x <= 32768 ->
  PF (flush_block_only x last) = PF x -> ds_strstart (flush_block_only x last) = ds_strstart x ->
  ds_block_start (flush_block_only x last) = ds_strstart x -> ds_lookahead (flush_block_only x last) = ds_lookahead x ->
  ds_sym_next (flush_block_only x last) = 0 -> cs_next_in (ds_strm (flush_block_only x last)) = cs_next_in (ds_strm x) ->
  EG (flush_block_only x last) <= EG x + (if nsym x =? 0 then 5 else 0).
Proof.
  intros x last FE FP Ha Hl EPF Estr Ebs Elook Esn Enin.
  pose proof (PF_fields _ _ EPF) as (_ & (_ & _ & _ & Ema & _ & _ & _ & Ewr) & (Est & _) & _).
  exact (EG_step_fbo x (flush_block_only x last) _ (Mc_flush_block_only x last _ eq_refl FP Ha Hl) (tfb6 x last FE)
           (fe_pending _ _ FE) Ema Ewr Est Estr Ebs Elook Esn Enin).
Qed.

Lemma EG_put_byte : forall s b, EG (put_byte s b) = EG s + 1.
Proof. intros s b. unfold EG, ebud, Rres, Mloc, olen, nsym, put_byte. dsred. lia. Qed.
