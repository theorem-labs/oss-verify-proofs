(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import ZApi ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateOverlay ModelRel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflateInitLib RefDeflateDictM RefDeflSafeG RefDeflSafeLF RefDeflSafeL0 RefDeflSafeL2 RefDeflSafeL3 RefDeflSafeL4 RefDeflSafeL5.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflSafeI1 RefDeflSafeI2 RefDeflSafeI3 RefDeflSafeI4 RefDeflSafeI5 RefDeflSafeI5b RefDeflSafeI6 BoundFw DeflPat2 DeflPatD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst ZTaint HarnessDict ZApiInstD ZTaintD ZApiOkD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Theorem PATD_dinitD : forall G p, 0 <= p < 256 -> dstrat p <= 1 -> PATD (dinitD_of G p).
Proof.
  intros G p Hp Hs. pose proof (dparams_range p Hp) as (Rw & Rm & Rl & Rs).
  pose proof (dinitD_fields G p) as F. cbv zeta in F.
  destruct F as (Fst & Fwr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Flv & Fstr & _).
  split.
  - constructor.
    + unfold dmode. rewrite Flv, Fstr. unfold Z_HUFFMAN_ONLY, Z_RLE.
      replace (dlevel p =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (dstrat p =? 2) with false by (symmetry; apply Z.eqb_neq; lia).
      replace (dstrat p =? 3) with false by (symmetry; apply Z.eqb_neq; lia).
      destruct (dlevel p <=? 3); [right; left | right; right]; reflexivity.
    + rewrite Fstr. lia.
    + left. exact Fwr.
    + left. exact Fst.
  - rewrite Flv. lia.
Qed.

Theorem PAT3_dinitD : forall G p, 0 <= p < 256 -> PAT3 (dinitD_of G p).
Proof.
  intros G p Hp. pose proof (dparams_range p Hp) as (Rw & Rm & Rl & Rs).
  pose proof (dinitD_fields G p) as F. cbv zeta in F.
  destruct F as (Fst & Fwr & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Flv & Fstr & _).
  constructor; [rewrite Flv; lia | rewrite Fstr; lia | left; exact Fwr | left; exact Fst].
Qed.

Section SetDictFrame.
  Variable s : deflate_state.
  Variable zc : ZCall.
  Variable dict : list Z.
  Hypothesis HDD : DD s.
  Hypothesis Hz : zstrm_okP (zc_strm zc).
  Hypothesis Hb : bytes_okP dict.
  Hypothesis Hlen : 0 <= zlength dict < 2 ^ 32.

  Let t := fst (deflateSetDictionary_m s zc dict).

  Theorem setdict_frame : SDK s t /\ ds_wrap t = ds_wrap s.
  Proof.
    subst t. rewrite sdm_unfold. cbv zeta. set (s0 := set_strm s (cstrm_of_call zc)).
    assert (K0 : SDK s s0) by (subst s0; apply SDK_strm).
    destruct (deflateStateCheck s0) eqn:Hchk; [cbn [fst]; split; [exact K0 | reflexivity]|].
    destruct (sd_bad s0) eqn:Hbad; [cbn [fst]; split; [exact K0 | reflexivity]|].
    destruct (sd_split (ds_wrap s0) (sd_s2 s0 dict) dict) as [s3 dict'] eqn:E.
    pose proof (sd3_facts s zc dict HDD Hz Hb Hlen s3 dict' Hbad E) as F3. cbv zeta in F3. destruct F3 as (_ & K3 & _).
    unfold sd_tail.
    assert (KT : SDK s (setdict_outer (Z.to_nat (zlength dict' + 2)) (fill_window (sd_s4 s3 dict')))).
    { eapply SDK_trans; [exact K3|]. eapply SDK_trans; [apply SDK_strm|]. eapply SDK_trans; [apply fill_window_SDK | apply setdict_outer_SDK]. }
    revert KT. generalize (setdict_outer (Z.to_nat (zlength dict' + 2)) (fill_window (sd_s4 s3 dict'))). intros T KT.
    unfold sd_fin. cbv zeta. cbn [fst]. split.
    - eapply SDK_trans; [exact KT|].
      eapply SDK_trans; [apply SDK_strstart|]. eapply SDK_trans; [apply SDK_block_start|]. eapply SDK_trans; [apply SDK_insert|].
      eapply SDK_trans; [apply SDK_lookahead|]. eapply SDK_trans; [apply SDK_prev_length|]. eapply SDK_trans; [apply SDK_match_length|].
      eapply SDK_trans; [apply SDK_match_available|]. eapply SDK_trans; [apply SDK_strm|]. apply SDK_wrap.
    - reflexivity.
  Qed.

  Theorem setdict_CF4 : CF4 t = CF4 s.
  Proof.
    destruct setdict_frame as [K W]. unfold SDK in K.
    assert (E1 : ds_level t = ds_level s) by (rewrite K at 1; reflexivity).
    assert (E2 : ds_strategy t = ds_strategy s) by (rewrite K at 1; reflexivity).
    assert (E4 : ds_status t = ds_status s) by (rewrite K at 1; reflexivity).
    unfold CF4. rewrite E1, E2, W, E4. reflexivity.
  Qed.

  Theorem setdict_sizes :
    ds_w_size t = ds_w_size s /\ ds_hash_size t = ds_hash_size s /\ ds_lit_bufsize t = ds_lit_bufsize s
    /\ ds_w_bits t = ds_w_bits s /\ ds_hash_bits t = ds_hash_bits s /\ ds_window_size t = ds_window_size s
    /\ ds_pending_buf_size t = ds_pending_buf_size s /\ ds_sym_end t = ds_sym_end s
    /\ ds_w_mask t = ds_w_mask s /\ ds_hash_mask t = ds_hash_mask s /\ ds_hash_shift t = ds_hash_shift s
    /\ ds_status t = ds_status s /\ ds_level t = ds_level s /\ ds_strategy t = ds_strategy s /\ ds_pending t = ds_pending s.
  Proof.
    destruct setdict_frame as [K W]. unfold SDK in K.
    repeat split; (etransitivity; [rewrite K at 1; reflexivity | reflexivity]).
  Qed.

  Theorem setdict_PATD : PATD s -> PATD t.
  Proof. intros P. exact (PATD_CF4 s t setdict_CF4 P). Qed.
  Theorem setdict_PAT3 : PAT3 s -> PAT3 t.
  Proof. intros P. exact (PAT3_CF4 s t setdict_CF4 P). Qed.

  Theorem setdict_DD' : DD t.
  Proof. exact (setdict_DD s zc dict HDD Hz Hb Hlen). Qed.
End SetDictFrame.

Definition zdd1 (p : Z) (dict : list Z) : dstream := fst (zdd_setdict (zdd_init p) dict).

Lemma zstrm_ok_init : forall p, 0 <= p < 256 -> zstrm_okP (dz_z (zdd_init p)) /\ zs_total_in (dz_z (zdd_init p)) = 0 /\ zs_total_out (dz_z (zdd_init p)) = 0.
Proof.
  intros p Hp. unfold zdd_init. cbn [dz_z]. rewrite (dzD_of p Hp), dinitD_zs.
  unfold zstrm_okP. cbn [zs_total_in zs_total_out zs_adler zs_data_type]. repeat split; try reflexivity; lia.
Qed.

Lemma DD_init : forall p, 0 <= p < 256 -> DD (dz_s (zdd_init p)) /\ dreach (dz_s (zdd_init p)).
Proof.
  intros p Hp. unfold zdd_init. cbn [dz_s]. rewrite (dsD_of p Hp).
  split; [apply dreach_DD; apply dinitD_dreach; exact Hp | apply dinitD_dreach; exact Hp].
Qed.

Theorem zdd1_facts : forall p dict, 0 <= p < 256 -> bytes_okP dict -> zlength dict < 2 ^ 32 ->
  snd (zdd_setdict (zdd_init p) dict) = Z_OK
  /\ DD (dz_s (zdd1 p dict)) /\ dreach (dz_s (zdd1 p dict))
  /\ (dstrat p <= 1 -> PATD (dz_s (zdd1 p dict))) /\ PAT3 (dz_s (zdd1 p dict))
  /\ ds_w_size (dz_s (zdd1 p dict)) = 2 ^ dwbits p /\ ds_hash_size (dz_s (zdd1 p dict)) = 2 ^ (dmem p + 7)
  /\ ds_lit_bufsize (dz_s (zdd1 p dict)) = 2 ^ (dmem p + 6)
  /\ ds_status (dz_s (zdd1 p dict)) = INIT_STATE /\ ds_level (dz_s (zdd1 p dict)) = dlevel p /\ ds_strategy (dz_s (zdd1 p dict)) = dstrat p.
Proof.
  intros p dict Hp Hb Hl. pose proof (zlength_nonneg dict) as LN.
  split; [exact (zdd_setdict_rc p dict Hp)|].
  destruct (zstrm_ok_init p Hp) as (ZOK & _ & _). destruct (DD_init p Hp) as [HDD HDR].
  pose proof (zdd_init_fields p Hp) as F. cbv zeta in F. destruct F as (Fws & Fhs & Flb & Flv & Fst & Fwr & Fstat & Fz).
  unfold zdd1, zdd_setdict in *. cbn [dz_s dz_z] in *.
  set (zc := zc_none (dz_z (zdd_init p))) in *.
  assert (Hz : zstrm_okP (zc_strm zc)) by exact ZOK.
  pose proof (setdict_sizes (dz_s (zdd_init p)) zc dict HDD Hz Hb ltac:(lia)) as SZ.
  destruct (deflateSetDictionary_m (dz_s (zdd_init p)) zc dict) as [t zr] eqn:E. cbn [fst snd dz_s] in SZ |- *.
  destruct SZ as (S1 & S2 & S3 & _ & _ & _ & _ & _ & _ & _ & _ & S12 & S13 & S14 & _).
  assert (HDD1 : DD t) by (pose proof (setdict_DD' (dz_s (zdd_init p)) zc dict HDD Hz Hb ltac:(lia)) as X; rewrite E in X; exact X).
  assert (HDR1 : dreach t).
  { apply (DR_setdict (dz_s (zdd_init p)) zc dict t zr HDR Hz Hb ltac:(lia)). exact E. }
  split; [exact HDD1|]. split; [exact HDR1|].
  split.
  { intros Hs. pose proof (setdict_PATD (dz_s (zdd_init p)) zc dict HDD Hz Hb ltac:(lia)) as X. rewrite E in X. cbn [fst] in X.
    apply X. unfold zdd_init. cbn [dz_s]. rewrite (dsD_of p Hp). apply PATD_dinitD; [exact Hp | exact Hs]. }
  split.
  { pose proof (setdict_PAT3 (dz_s (zdd_init p)) zc dict HDD Hz Hb ltac:(lia)) as X. rewrite E in X. cbn [fst] in X.
    apply X. unfold zdd_init. cbn [dz_s]. rewrite (dsD_of p Hp). apply PAT3_dinitD. exact Hp. }
  rewrite S1, S2, S3, S12, S13, S14. repeat split; assumption.
Qed.

Theorem deflate_m_book : forall ds zc flush, DD ds -> dcall_wf zc -> 0 <= flush < 16 ->
  let '(s', zr) := deflate_m ds zc flush in
  0 <= zr_consumed zr <= zlength (zc_input zc) /\ 0 <= zlength (zr_output zr) <= zc_avail_out zc /\ DD s'
  /\ zs_total_in (zr_strm zr) = cs_total_in (ds_strm s') /\ 0 <= cs_total_in (ds_strm s') < 2 ^ 64
  /\ 0 <= zs_adler (zr_strm zr) < 2 ^ 64 /\ - 2 ^ 31 <= zs_data_type (zr_strm zr) < 2 ^ 31.
Proof.
  intros ds zc flush HDD Hzc Hfl.
  pose proof (deflate_m_DD _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok) (fast_bf_spec FB_CALL_ok) (slow_bf_spec FB_CALL_ok)
                ds zc flush HDD Hzc Hfl) as HDD'.
  unfold deflate_m in *.
  set (c0 := cstrm_of_call zc) in *. set (d0 := set_strm ds c0) in *.
  assert (HC0 : C0OK' c0) by exact (C0OK'_of_call zc Hzc).
  assert (DC0 : DC c0 d0) by (split; [apply DD_set_strm; exact HDD | subst d0 c0; apply SV_entry; exact Hzc]).
  assert (ST0 : RefDeflSafeI4.ST c0 d0 d0) by (split; [exact DC0 | reflexivity]).
  pose proof (RefDeflSafeI4.core_result _ _ _ _ stored_bf_spec (huff_bf_spec FB_CALL_ok) (rle_bf_spec FB_CALL_ok) (fast_bf_spec FB_CALL_ok) (slow_bf_spec FB_CALL_ok)
                c0 d0 HC0 eq_refl (proj1 (proj1 DC0)) flush ST0 Hfl) as ST1.
  destruct (deflate_core d0 flush) as [s' rc]. cbn [fst snd] in ST1, HDD' |- *.
  destruct ST1 as [[_ V] _].
  pose proof (sv_nin _ _ V) as N1. pose proof (sv_inlen _ _ V) as N2. pose proof (sv_ain _ _ V) as N3.
  pose proof (sv_out _ _ V) as O1. pose proof (sv_aout _ _ V) as O2. pose proof (sv_tin _ _ V) as T1.
  pose proof (sv_adler _ _ V) as A1. pose proof (sv_dt _ _ V) as DT1.
  pose proof (c0_out _ (c0'_ok _ HC0)) as E0.
  assert (EI : arr_len (cs_input c0) = zlength (zc_input zc)) by (subst c0; unfold cstrm_of_call; cbn [cs_input]; apply arr_len_of_list).
  assert (EA : cs_avail_out c0 = zc_avail_out zc) by (subst c0; reflexivity).
  rewrite E0, EA in O1. unfold zlen in O1. cbn [length Z.of_nat] in O1.
  unfold zret_of_cs. cbn [zr_consumed zr_output zr_strm zstrm_of_cs zs_total_in zs_adler zs_data_type].
  unfold cs_output. rewrite <- rev_alt. unfold zlength in *. rewrite length_rev.
  pose proof (Nat2Z.is_nonneg (length (cs_out_rev (ds_strm s')))) as ZN.

  clearbody c0 d0.
  split; [rewrite <- EI; lia|]. split; [lia|]. split; [exact HDD'|]. split; [reflexivity|]. split; [exact T1|]. split; [exact A1 | exact DT1].
Qed.

Theorem zdd_deflate_facts : forall inp x aout flush, DD (dz_s x) -> zstrm_okP (dz_z x) -> bytes_okP inp -> zlength inp < 2 ^ 32 ->
  0 <= aout < 2 ^ 32 -> 0 <= flush < 16 ->
  let '(x', consumed, bs, rc) := zdd_deflate inp x aout flush in
  0 <= consumed <= zlength inp /\ 0 <= zlength bs <= aout /\ DD (dz_s x').
Proof.
  intros inp x aout flush HDD Hz Hb Hl Hao Hfl. unfold zdd_deflate.
  assert (Hzc : dcall_wf (mkZCall inp aout (dz_z x))).
  { unfold dcall_wf. cbn [zc_strm zc_avail_out zc_input]. split; [exact Hz|]. split; [exact Hao|]. split; [exact Hl | exact Hb]. }
  pose proof (deflate_m_book (dz_s x) (mkZCall inp aout (dz_z x)) flush HDD Hzc Hfl) as B.
  destruct (deflate_m (dz_s x) (mkZCall inp aout (dz_z x)) flush) as [s' zr]. cbn [zc_input zc_avail_out dz_s] in B |- *.
  destruct B as (B1 & B2 & B3 & _). split; [exact B1|]. split; [exact B2 | exact B3].
Qed.
