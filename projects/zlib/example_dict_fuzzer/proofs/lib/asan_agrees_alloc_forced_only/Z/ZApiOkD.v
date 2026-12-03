(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZApiD ZHarnessD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe ModelRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflateInitLib RefDeflSafeI1 RefDeflSafeI5b RefDeflateDictM.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateState Inflate RefInflateSafeD RefInflateSafeS2 RefInflateEqS RefInflateEqB InflateCall HarnessSmall ZApiInst ZTaint ZTaintI ZInflDict HarnessDict ZApiInstD ZTaintD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import InflateFrameDict ZInflCheck.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Lemma dinitD_set_strm_check : forall G p cs, deflateStateCheck (set_strm (dinitD_of G p) cs) = false.
Proof. intros G p cs. unfold deflateStateCheck, dinitD_of, dFg, dinit_cs. cbn. reflexivity. Qed.

Lemma dinitD_set_strm_bad : forall G p cs, sd_bad (set_strm (dinitD_of G p) cs) = false.
Proof. intros G p cs. unfold sd_bad, dinitD_of, dFg, dinit_cs. cbn. reflexivity. Qed.

Lemma sd_tail_rc : forall w s d, zr_rc (snd (sd_tail w s d)) = Z_OK.
Proof. intros w s d. unfold sd_tail, sd_fin. cbv zeta. cbn [snd zr_rc zret_of_cs]. reflexivity. Qed.

Theorem setdict_rc_init : forall G p zc dict, zr_rc (snd (deflateSetDictionary_m (dinitD_of G p) zc dict)) = Z_OK.
Proof.
  intros G p zc dict. rewrite sdm_unfold. cbv zeta.
  rewrite dinitD_set_strm_check, dinitD_set_strm_bad.
  destruct (sd_split _ _ dict) as [s3 dict']. apply sd_tail_rc.
Qed.

Theorem zdd_setdict_rc : forall p dict, 0 <= p < 256 -> snd (zdd_setdict (zdd_init p) dict) = Z_OK.
Proof.
  intros p dict Hp. unfold zdd_setdict, zdd_init. cbn [dz_s dz_z]. rewrite (dsD_of p Hp).
  destruct (deflateSetDictionary_m (dinitD_of (fun _ : N => g0) p) (zc_none (dzD p)) dict) as [s' zr] eqn:E. cbn [snd].
  pose proof (setdict_rc_init (fun _ => g0) p (zc_none (dzD p)) dict) as R. rewrite E in R. exact R.
Qed.

Lemma shiftr_range : forall n k, 0 <= n -> 0 <= k -> 0 <= Z.shiftr n k <= n.
Proof.
  intros n k Hn Hk. rewrite Z.shiftr_div_pow2 by exact Hk. pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) Hk) as P.
  split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [lia|]. nia.
Qed.

Lemma wrap64_smallD : forall x, 0 <= x < 2 ^ 64 -> wrap64 x = x.
Proof. intros x Hx. apply ModelRel.wrap64_small. unfold two64. exact Hx. Qed.

Lemma sat_bound64_idD : forall n v, 0 <= n <= v -> v < 2 ^ 64 -> sat_bound64 n v = v.
Proof. intros n v H1 H2. unfold sat_bound64. rewrite wrap64_smallD by lia. destruct (Z.ltb_spec v n); [lia | reflexivity]. Qed.

Lemma sat_add64_idD : forall b k, 0 <= b -> 0 <= k -> b + k < 2 ^ 64 -> sat_add64 b k = b + k.
Proof. intros b k H1 H2 H3. unfold sat_add64. rewrite wrap64_smallD by lia. destruct (Z.ltb_spec (b + k) b); [lia | reflexivity]. Qed.

Theorem deflateBound_m_range : forall s n, 0 <= n <= ZD_MAX -> 0 <= deflateBound_m s n <= ZDB_MAX.
Proof.
  intros s n Hn. unfold ZD_MAX, ZDB_MAX in *. unfold deflateBound_m. cbv zeta.
  pose proof (shiftr_range n 3 ltac:(lia) ltac:(lia)). pose proof (shiftr_range n 8 ltac:(lia) ltac:(lia)). pose proof (shiftr_range n 9 ltac:(lia) ltac:(lia)).
  pose proof (shiftr_range n 5 ltac:(lia) ltac:(lia)). pose proof (shiftr_range n 7 ltac:(lia) ltac:(lia)). pose proof (shiftr_range n 11 ltac:(lia) ltac:(lia)).
  pose proof (shiftr_range n 12 ltac:(lia) ltac:(lia)). pose proof (shiftr_range n 14 ltac:(lia) ltac:(lia)). pose proof (shiftr_range n 25 ltac:(lia) ltac:(lia)).
  assert (E8 : Z.shiftr n 3 <= 12800) by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; apply Z.div_le_upper_bound; lia).
  rewrite !sat_bound64_idD by lia.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    rewrite ?sat_add64_idD, ?sat_bound64_idD by lia; lia.
Qed.

Theorem zdd_bound_range : forall x n, 0 <= n <= ZD_MAX -> 0 <= zdd_bound x n <= ZDB_MAX.
Proof. intros x n Hn. unfold zdd_bound. apply deflateBound_m_range. exact Hn. Qed.

Theorem iend_rc_INV : forall s, INV s -> iend_rc s = Z_OK.
Proof. intros s HI. unfold iend_rc. rewrite (INV_check s HI). reflexivity. Qed.

Theorem zdd_init_fields : forall p, 0 <= p < 256 ->
  let s := dz_s (zdd_init p) in
  ds_w_size s = 2 ^ dwbits p /\ ds_hash_size s = 2 ^ (dmem p + 7) /\ ds_lit_bufsize s = 2 ^ (dmem p + 6)
  /\ ds_level s = dlevel p /\ ds_strategy s = dstrat p /\ ds_wrap s = 1 /\ ds_status s = INIT_STATE
  /\ dz_z (zdd_init p) = mkZS 0 0 1 2 MSG_NULL.
Proof.
  intros p Hp. cbv zeta. unfold zdd_init. cbn [dz_s dz_z]. rewrite (dsD_of p Hp), (dzD_of p Hp), dinitD_zs.
  pose proof (dinitD_fields (fun _ => g0) p) as F. cbv zeta in F.
  destruct F as (Fst & Fwr & _ & _ & _ & Fws & _ & _ & _ & Fhs & _ & _ & Flb & _ & _ & Flv & Fstr & _).
  repeat split; assumption || reflexivity.
Qed.

Theorem zid_inflate_facts : forall inp x ao ok,
  INV (iz_s x) -> ZC (mkZCall inp ao (iz_z x)) ->
  let '(x', consumed, bs, rc) := zid_inflate inp x ao ok in
  0 <= zlength bs <= ao
  /\ (rc = Z_OK -> 0 <= consumed <= zlength inp /\ 0 < consumed + zlength bs)
  /\ - 2 ^ 31 <= rc < 2 ^ 31
  /\ INV (iz_s x').
Proof.
  intros inp x ao ok HI Hz. unfold zid_inflate.
  destruct (inflate_p (wans ok) (iz_s x) (mkZCall inp ao (iz_z x)) Z_NO_FLUSH) as [[s' zr] asked] eqn:EP. cbn [fst snd iz_s].
  pose proof (inflate_p_pure (wans ok) (iz_s x) (mkZCall inp ao (iz_z x)) Z_NO_FLUSH (INV_check _ HI)) as E. rewrite EP in E. cbn [fst] in E.
  pose proof (RefInflateEqB.inflate_m_post Z_NO_FLUSH (iz_s x) (mkZCall inp ao (iz_z x)) (wans ok) (s', zr) HI Hz E) as P1.
  pose proof (inflate_m_post2 Z_NO_FLUSH (iz_s x) (mkZCall inp ao (iz_z x)) (wans ok) (s', zr) HI Hz E) as P2.
  pose proof (inflate_INV' (iz_s x) (mkZCall inp ao (iz_z x)) Z_NO_FLUSH (wans ok) s' zr HI Hz E) as I'.
  unfold IPOST in P1. unfold IPOST2 in P2. cbn [snd zc_avail_out zc_input] in P1, P2.
  destruct P1 as [P1 _]. destruct P2 as [P2 P3].
  split; [exact P1|]. split; [| split; [exact P3 | exact I']].
  intros Hrc. destruct (P2 Hrc) as (A & _ & B). split; [exact A | exact B].
Qed.

Theorem zid_inflate_dict : forall inp x ao ok, 0 <= ao -> ICKz (iz_s x) (iz_z x) ->
  let '(x', consumed, bs, rc) := zid_inflate inp x ao ok in
  is_havedict (iz_s x') = is_havedict (iz_s x) /\ ICKz (iz_s x') (iz_z x')
  /\ (inflateStateCheck (iz_s x) = false ->
        (rc = Z_NEED_DICT -> is_havedict (iz_s x) = 0 /\ is_mode (iz_s x') = DICT)
     /\ (rc <> Z_NEED_DICT -> is_mode (iz_s x') <> DICT)).
Proof.
  intros inp x ao ok Hao Hck. unfold zid_inflate.
  pose proof (inflate_p_dict (wans ok) (iz_s x) (mkZCall inp ao (iz_z x)) Z_NO_FLUSH Hao Hck) as D.
  destruct (inflate_p (wans ok) (iz_s x) (mkZCall inp ao (iz_z x)) Z_NO_FLUSH) as [[s' zr] asked]. cbn [fst snd iz_s iz_z zc_strm] in D |- *. exact D.
Qed.

Theorem zid_inflate_need_dict : forall inp x ao ok, INV (iz_s x) -> ICKz (iz_s x) (iz_z x) -> ZC (mkZCall inp ao (iz_z x)) ->
  let '(x', consumed, bs, rc) := zid_inflate inp x ao ok in
  rc = Z_NEED_DICT -> 0 <= consumed <= zlength inp /\ is_havedict (iz_s x) = 0 /\ is_mode (iz_s x') = DICT /\ is_havedict (iz_s x') = 0.
Proof.
  intros inp x ao ok HI Hck Hz. unfold zid_inflate.
  pose proof (inflate_p_need_dict (wans ok) (iz_s x) (mkZCall inp ao (iz_z x)) Z_NO_FLUSH HI Hck Hz) as D.
  destruct (inflate_p (wans ok) (iz_s x) (mkZCall inp ao (iz_z x)) Z_NO_FLUSH) as [[s' zr] asked]. cbn [fst snd iz_s zc_input] in D |- *. exact D.
Qed.

Lemma dlevel_arg_eff : forall p, (if dlevel_arg p =? -1 then 6 else dlevel_arg p) = dlevel p.
Proof.
  intros p. unfold dlevel_arg, dlevel. cbv zeta.
  destruct (Z.eqb_spec (p mod 11 - 1) 0) as [E0|E0]; [rewrite E0; reflexivity|].
  destruct (Z.eqb_spec (p mod 11 - 1) 1) as [E1|E1]; [rewrite E1; reflexivity|]. cbn [orb].
  destruct (Z.eqb_spec (p mod 11 - 1) (-1)) as [E|E]; reflexivity.
Qed.

Lemma dwbits_arg_eff : forall p, (if dwbits_arg p =? 8 then 9 else dwbits_arg p) = dwbits p.
Proof. intros p. reflexivity. Qed.

Lemma dlevel_arg_cases : forall p, dlevel_arg p = -1 \/ 2 <= dlevel_arg p <= 9.
Proof.
  intros p. unfold dlevel_arg. cbv zeta. pose proof (Z.mod_pos_bound p 11 ltac:(lia)).
  destruct (Z.eqb_spec (p mod 11 - 1) 0) as [E0|E0]; [left; reflexivity|].
  destruct (Z.eqb_spec (p mod 11 - 1) 1) as [E1|E1]; [left; reflexivity|]. cbn [orb].
  destruct (Z.eq_dec (p mod 11) 0) as [E|E]; [left; rewrite E; reflexivity | right; lia].
Qed.

Lemma dwbits_arg_range : forall p, 8 <= dwbits_arg p <= 15.
Proof. intros p. unfold dwbits_arg. pose proof (Z.mod_pos_bound p 8 ltac:(lia)). lia. Qed.

Lemma zd_sizes_shift : forall p,
  zd_dwin p = 2 * Z.shiftl 1 (dwbits p) /\ zd_dprev p = 2 * Z.shiftl 1 (dwbits p)
  /\ zd_dhead p = 2 * Z.shiftl 1 (dmem p + 7) /\ zd_dpend p = Z.shiftl 1 (dmem p + 6) * 4.
Proof.
  intros p. unfold zd_dwin, zd_dprev, zd_dhead, zd_dpend.
  rewrite !Z.shiftl_1_l. repeat split; try reflexivity. apply Z.mul_comm.
Qed.
