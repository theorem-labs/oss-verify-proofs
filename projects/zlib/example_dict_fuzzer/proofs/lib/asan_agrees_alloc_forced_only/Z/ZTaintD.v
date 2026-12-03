(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflateInitLib RefDeflSafeI1 RefDeflSafeI5b DeflateTaintInit.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState Inflate HarnessSmall ZApiInst ZTaint HarnessDict ZApiInstD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma dparams_range : forall p, 0 <= p < 256 ->
  9 <= dwbits p <= 15 /\ 1 <= dmem p <= 9 /\ 2 <= dlevel p <= 9 /\ 0 <= dstrat p <= 4.
Proof.
  intros p Hp. unfold dwbits, dmem, dlevel, dstrat.
  pose proof (Z.mod_pos_bound p 8 ltac:(lia)). pose proof (Z.mod_pos_bound p 9 ltac:(lia)).
  pose proof (Z.mod_pos_bound p 11 ltac:(lia)). pose proof (Z.mod_pos_bound p 5 ltac:(lia)).
  split; [destruct (Z.eqb_spec (8 + p mod 8) 8); lia|]. split; [lia|]. split; [|lia].
  destruct (Z.eqb_spec (p mod 11 - 1) (-1)); destruct (Z.eqb_spec (p mod 11 - 1) 0); destruct (Z.eqb_spec (p mod 11 - 1) 1); cbn [orb]; lia.
Qed.

Lemma di_level_D : forall p, di_level (dlevel_arg p) = dlevel p.
Proof.
  intros p. unfold di_level, dlevel_arg, dlevel, Z_DEFAULT_COMPRESSION.
  destruct (Z.eqb_spec (p mod 11 - 1) (-1)) as [E|E]; destruct (Z.eqb_spec (p mod 11 - 1) 0) as [E0|E0]; destruct (Z.eqb_spec (p mod 11 - 1) 1) as [E1|E1]; cbn [orb];
    try (rewrite ?E, ?E0, ?E1; reflexivity); try lia.
  all: first [rewrite Z.eqb_refl; reflexivity | destruct (Z.eqb_spec (p mod 11 - 1) (-1)); [lia|reflexivity]].
Qed.

Lemma di_wrap_D : forall p, 0 <= p < 256 -> di_wrap (dwbits_arg p) = 1.
Proof. intros p Hp. unfold di_wrap, dwbits_arg. pose proof (Z.mod_pos_bound p 8 ltac:(lia)). destruct (Z.ltb_spec (8 + p mod 8) 0); [lia|]. destruct (Z.ltb_spec 15 (8 + p mod 8)); [lia|reflexivity]. Qed.

Lemma di_wb_D : forall p, 0 <= p < 256 -> di_wb (dwbits_arg p) = dwbits_arg p.
Proof. intros p Hp. unfold di_wb, dwbits_arg. pose proof (Z.mod_pos_bound p 8 ltac:(lia)). destruct (Z.ltb_spec (8 + p mod 8) 0); [lia|]. destruct (Z.ltb_spec 15 (8 + p mod 8)); [lia|reflexivity]. Qed.

Lemma di_wb9_D : forall p, 0 <= p < 256 -> di_wb9 (dwbits_arg p) = dwbits p.
Proof. intros p Hp. unfold di_wb9, dwbits. rewrite (di_wb_D p Hp). unfold dwbits_arg. reflexivity. Qed.

Lemma di_bad_D : forall p, 0 <= p < 256 -> di_bad (dlevel_arg p) Z_DEFLATED (dwbits_arg p) (dmem p) (dstrat p) = false.
Proof.
  intros p Hp. pose proof (dparams_range p Hp) as (Rw & Rm & Rl & Rs).
  unfold di_bad, di_chk. rewrite (di_wb_D p Hp), (di_wrap_D p Hp), di_level_D.
  unfold dwbits_arg, MAX_MEM_LEVEL, Z_FIXED, Z_DEFLATED in *. unfold dwbits in Rw.
  pose proof (Z.mod_pos_bound p 8 ltac:(lia)).
  repeat match goal with
  | |- context [?a <? ?b] => destruct (Z.ltb_spec a b); [try lia|]
  | |- context [?a =? ?b] => destruct (Z.eqb_spec a b); [|try lia]
  end; cbn [andb orb negb]; try reflexivity; try lia.
Qed.

Definition dinitD_of (G : N -> Z -> Z) (p : Z) : deflate_state :=
  dFg 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) dinit_cs 1 (dwbits p) (dmem p) (dlevel p) (dstrat p) 8.

Definition dinitD_zr (p : Z) : ZRet := zret_of_cs (ds_strm (dinitD_of (fun _ => g0) p)) Z_OK.

Lemma dinitD_strm : forall G p, ds_strm (dinitD_of G p) = ds_strm (dinitD_of (fun _ => g0) p).
Proof. intros G p. unfold dinitD_of. rewrite !DeflateTaintInit.dFg_strm. reflexivity. Qed.

Lemma dinitD_run_safe : forall G p, 0 <= p < 256 ->
  DeflateSafe.dpure (deflateInit2_m DeflateSafe.dhooks (zc_none zstrm0) (dlevel_arg p) Z_DEFLATED (dwbits_arg p) (dmem p) (dstrat p)) (dchs G)
  = Some (Some (dinitD_of G p), dinitD_zr p).
Proof.
  intros G p Hp.
  rewrite (RefDeflSafeI5b.dinit_run (zc_none zstrm0) (dlevel_arg p) Z_DEFLATED (dwbits_arg p) (dmem p) (dstrat p) (dchs G) (di_bad_D p Hp)).
  unfold dchs. cbn [ohd otl].
  pose proof (S5og_proj 0%N (G 0%N) (cs_init (zc_none zstrm0)) (di_wrap (dwbits_arg p)) (di_wb9 (dwbits_arg p)) (dmem p)
                (Some (1%N, G 1%N)) (Some (2%N, G 2%N)) (Some (3%N, G 3%N)) (Some (4%N, G 4%N))) as PJ.
  cbv zeta in PJ. destruct PJ as (Ew & Ep & Eh & Eb).
  unfold dinit_body, all_some. rewrite Ew, Ep, Eh, Eb. cbn [option_map fst].
  change (S5og 0%N (G 0%N) (cs_init (zc_none zstrm0)) (di_wrap (dwbits_arg p)) (di_wb9 (dwbits_arg p)) (dmem p)
               (Some (1%N, G 1%N)) (Some (2%N, G 2%N)) (Some (3%N, G 3%N)) (Some (4%N, G 4%N)))
    with (S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) (cs_init (zc_none zstrm0)) (di_wrap (dwbits_arg p)) (di_wb9 (dwbits_arg p)) (dmem p)).
  rewrite (reset_S5g 0%N 1%N 2%N 3%N 4%N (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) (cs_init (zc_none zstrm0)) (di_wrap (dwbits_arg p)) (di_wb9 (dwbits_arg p))
             (dmem p) (di_level (dlevel_arg p)) (dstrat p) Z_DEFLATED (proj1 (di_wrap_range (dwbits_arg p)))).
  rewrite (di_wrap_D p Hp), (di_wb9_D p Hp), di_level_D.
  unfold dinitD_zr. rewrite <- (dinitD_strm G). reflexivity.
Qed.

Theorem dinitD_run_of : forall G p, 0 <= p < 256 -> dinitD_run p (dchs G) zstrm0 = Some (Some (dinitD_of G p), dinitD_zr p).
Proof. intros G p Hp. unfold dinitD_run. rewrite hs_dpure_eq, hs_dhooks_eq. exact (dinitD_run_safe G p Hp). Qed.

Theorem dsD_of : forall p, 0 <= p < 256 -> dsD p = dinitD_of (fun _ => g0) p.
Proof. intros p Hp. unfold dsD, dinitD. rewrite (dinitD_run_of _ p Hp). reflexivity. Qed.

Theorem dzD_of : forall p, 0 <= p < 256 -> dzD p = zr_strm (dinitD_zr p).
Proof. intros p Hp. unfold dzD, dinitD. rewrite (dinitD_run_of _ p Hp). reflexivity. Qed.

Theorem dinitD_zs : forall p, zr_strm (dinitD_zr p) = mkZS 0 0 1 2 MSG_NULL.
Proof. intros p. reflexivity. Qed.

Theorem dinitD_fields : forall G p,
  let s := dinitD_of G p in
  ds_status s = INIT_STATE /\ ds_wrap s = 1 /\ ds_method s = 8 /\ ds_last_flush s = -2
  /\ ds_w_bits s = dwbits p /\ ds_w_size s = 2 ^ dwbits p /\ ds_w_mask s = 2 ^ dwbits p - 1 /\ ds_window_size s = 2 * 2 ^ dwbits p
  /\ ds_hash_bits s = dmem p + 7 /\ ds_hash_size s = 2 ^ (dmem p + 7) /\ ds_hash_mask s = 2 ^ (dmem p + 7) - 1 /\ ds_hash_shift s = (dmem p + 9) / 3
  /\ ds_lit_bufsize s = 2 ^ (dmem p + 6) /\ ds_pending_buf_size s = 2 ^ (dmem p + 6) * 4 /\ ds_sym_end s = (2 ^ (dmem p + 6) - 1) * 3
  /\ ds_level s = dlevel p /\ ds_strategy s = dstrat p
  /\ ds_pending s = 0 /\ ds_pending_out s = 0 /\ ds_strstart s = 0 /\ ds_lookahead s = 0 /\ ds_insert s = 0 /\ ds_block_start s = 0
  /\ ds_match_length s = 2 /\ ds_prev_length s = 2 /\ ds_match_available s = 0 /\ ds_ins_h s = 0 /\ ds_high_water s = 0
  /\ ds_sym_next s = 0 /\ ds_matches s = 0 /\ ds_bi_buf s = 0 /\ ds_bi_valid s = 0
  /\ arr_len (ds_window s) = 2 * 2 ^ dwbits p /\ arr_len (ds_prev s) = 2 ^ dwbits p /\ arr_len (ds_head s) = 2 ^ (dmem p + 7)
  /\ arr_len (ds_pending_buf s) = 2 ^ (dmem p + 6) * 4.
Proof.
  intros G p. cbv zeta. unfold dinitD_of, dFg.
  cbn [ds_status ds_wrap ds_method ds_last_flush ds_w_bits ds_w_size ds_w_mask ds_window_size ds_hash_bits ds_hash_size ds_hash_mask ds_hash_shift
       ds_lit_bufsize ds_pending_buf_size ds_sym_end ds_level ds_strategy ds_pending ds_pending_out ds_strstart ds_lookahead ds_insert ds_block_start
       ds_match_length ds_prev_length ds_match_available ds_ins_h ds_high_water ds_sym_next ds_matches ds_bi_buf ds_bi_valid ds_window ds_prev ds_head ds_pending_buf].
  rewrite !Z.shiftl_1_l.
  pose proof (Z.pow_nonneg 2 (dwbits p) ltac:(lia)). pose proof (Z.pow_nonneg 2 (dmem p + 7) ltac:(lia)). pose proof (Z.pow_nonneg 2 (dmem p + 6) ltac:(lia)).
  repeat split; try reflexivity; try lia;
    first [ replace (dmem p + 7 + MIN_MATCH - 1) with (dmem p + 9) by (unfold MIN_MATCH; lia); reflexivity
          | unfold blk_bytes, blk_ush; rewrite ?arr_len_fill, ?arr_len_set, ?arr_len_init; lia
          | match goal with |- ?G => idtac "dinitD_fields leftover:" G end ].
Qed.

Lemma pow2_mod8 : forall k, 3 <= k -> 2 ^ k mod 8 = 0.
Proof.
  intros k Hk. replace k with (k - 3 + 3) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 3) with 8. apply Z.mod_mul. lia.
Qed.

Theorem dsizes_range : forall p, 0 <= p < 256 ->
  512 <= 2 ^ dwbits p <= 32768 /\ 256 <= 2 ^ (dmem p + 7) <= 65536 /\ 128 <= 2 ^ (dmem p + 6) <= 32768
  /\ 2 ^ dwbits p mod 8 = 0 /\ 2 ^ (dmem p + 7) mod 8 = 0 /\ 2 ^ (dmem p + 6) mod 8 = 0.
Proof.
  intros p Hp. pose proof (dparams_range p Hp) as (Rw & Rm & _ & _).
  split; [change 512 with (2 ^ 9); change 32768 with (2 ^ 15); split; apply Z.pow_le_mono_r; lia|].
  split; [change 256 with (2 ^ 8); change 65536 with (2 ^ 16); split; apply Z.pow_le_mono_r; lia|].
  split; [change 128 with (2 ^ 7); change 32768 with (2 ^ 15); split; apply Z.pow_le_mono_r; lia|].
  split; [apply pow2_mod8; lia|]. split; apply pow2_mod8; lia.
Qed.

Theorem dinitD_dreach : forall G p, 0 <= p < 256 -> dreach (dinitD_of G p).
Proof.
  intros G p Hp. unfold dinitD_of.
  pose proof (DeflateTaintInit.dFg_dreach (zc_none zstrm0) (dlevel_arg p) Z_DEFLATED (dwbits_arg p) (dmem p) (dstrat p) 0%N 1%N 2%N 3%N 4%N
                (G 0%N) (G 1%N) (G 2%N) (G 3%N) (G 4%N) (di_bad_D p Hp)) as R.
  rewrite (di_wrap_D p Hp), (di_wb9_D p Hp), di_level_D in R. exact R.
Qed.

