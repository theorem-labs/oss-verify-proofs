(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe FillWinModel RefDeflFastM.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeI1 RefDeflSafeL2 RefDeflSafeI5.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import HarnessSmall ZApiInst HarnessDict ZApiInstD.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section ZKB.
Variable B : option Z.

Definition ZKT (st : cstrm) : Prop :=
  match B with
  | None => 0 <= cs_total_in st < 2 ^ 64
  | Some b => 0 <= cs_avail_in st /\ 0 <= cs_total_in st /\ cs_total_in st + cs_avail_in st <= b /\ b < 2 ^ 64
  end.

Definition ZK (a : Z) (s : deflate_state) : Prop :=
  ds_wrap s = 0 /\ cs_adler (ds_strm s) = a /\ ZKT (ds_strm s).

Lemma ZK_read_buf a s dst n : 0 <= n -> ZK a s -> ZK a (fst (read_buf s dst n)).
Proof.
  intros Hn (W & A & T). unfold read_buf. cbv beta iota zeta.
  set (len := if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)).
  assert (HL : len <= cs_avail_in (ds_strm s) /\ (0 <= cs_avail_in (ds_strm s) -> 0 <= len))
    by (subst len; destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
  clearbody len.
  destruct (len =? 0); [exact (conj W (conj A T))|].
  unfold ZK, ZKT in *. destruct B as [b|];
    destruct dst; dsred; rewrite W; cbn [Z.eqb]; dsred; (split; [reflexivity || exact W|]); (split; [exact A|]);
    cbn [cs_total_in cs_avail_in cset_total_in cset_next_in cset_avail_in cset_adler cset_out_rev cs_emit] in *;
    [ rewrite wrap64_id by lia; lia | rewrite wrap64_id by lia; lia | apply wrap64_range | apply wrap64_range ].
Qed.

Lemma ZK_insert a n : forall s str, ZK a s -> ZK a (fill_window_insert n s str).
Proof.
  induction n as [|n IH]; intros s str K; [exact K|].
  cbn -[update_hash Z.ltb Z.eqb Z.add Z.sub Z.land arr_get arr_set wrap16 negb ZK].
  destruct (negb (ds_insert s =? 0)); [|exact K].
  destruct (_ <? _); [exact K|]. apply IH. exact K.
Qed.

Lemma ZK_slide_hash a s : ZK a s -> ZK a (slide_hash s).
Proof. intros K. exact K. Qed.

Lemma ZK_body a s ws : ZK a s -> ZK a (fst (fill_window_body s ws)).
Proof.
  intros K. rewrite fill_window_body_eq.
  set (s1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then fw_slide s ws (fw_more s) else s).
  set (m1 := if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then wrap32 (fw_more s + ws) else fw_more s).
  assert (K1 : ZK a s1).
  { subst s1. destruct (_ <=? _); [|exact K]. unfold fw_slide. apply ZK_slide_hash. destruct (_ <? _); exact K. }
  replace (if ws + (ds_w_size s - MIN_LOOKAHEAD) <=? ds_strstart s then (fw_slide s ws (fw_more s), wrap32 (fw_more s + ws)) else (s, fw_more s))
    with (s1, m1) by (subst s1 m1; destruct (_ <=? _); reflexivity).
  cbv beta iota zeta.
  destruct (cs_avail_in (ds_strm s1) =? 0); [exact K1|].
  assert (Hm1 : 0 <= m1) by (subst m1; destruct (_ <=? _); [apply (proj1 (wrap32_range _)) | unfold fw_more; apply (proj1 (wrap32_range _))]).
  pose proof (ZK_read_buf a s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1 Hm1 K1) as K2.
  destruct (read_buf s1 (RB_window (ds_strstart s1 + ds_lookahead s1)) m1) as [s2 n]. cbn [fst] in K2 |- *.
  unfold fw_insert. dsred. destruct (MIN_MATCH <=? _); [apply ZK_insert; exact K2 | exact K2].
Qed.

Lemma ZK_loop a n : forall s ws, ZK a s -> ZK a (fill_window_loop n s ws).
Proof.
  induction n as [|n IH]; intros s ws K; [exact K|].
  cbn [fill_window_loop]. pose proof (ZK_body a s ws K) as K1. destruct (fill_window_body s ws) as [s1 b]. cbn [fst] in K1.
  destruct b; [exact K1|]. destruct (_ && _); [apply IH; exact K1 | exact K1].
Qed.

Lemma ZK_high a s : ZK a s -> ZK a (fill_window_high s).
Proof.
  intros K. unfold fill_window_high. destruct (_ <? _); [|exact K]. destruct (_ <? _); [exact K|]. destruct (_ <? _); exact K.
Qed.

Lemma ZK_fill_window a s : ZK a s -> ZK a (fill_window s).
Proof. intros K. unfold fill_window. apply ZK_high, ZK_loop. exact K. Qed.

Lemma ZK_setdict_inner a k : forall s str n, ZK a s -> ZK a (fst (setdict_inner k s str n)).
Proof.
  induction k as [|k IH]; intros s str n K; [exact K|]. rewrite setdict_inner_S'.
  destruct (negb _); [apply IH; exact K | exact K].
Qed.

Lemma ZK_setdict_outer a f : forall s, ZK a s -> ZK a (setdict_outer f s).
Proof.
  induction f as [|f IH]; intros s K; [exact K|]. cbn [setdict_outer].
  destruct (MIN_MATCH <=? _); [|exact K].
  destruct (setdict_inner _ s _ _) as [s1 str] eqn:E.
  pose proof (ZK_setdict_inner a (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s) (ds_lookahead s - (MIN_MATCH - 1)) K) as K1.
  rewrite E in K1. cbn [fst] in K1.
  apply IH. apply ZK_fill_window. exact K1.
Qed.

End ZKB.

Lemma fw_rest_setdict_inner k : forall s str n, fw_rest (fst (setdict_inner k s str n)) = fw_rest s.
Proof.
  induction k as [|k IH]; intros s str n; [reflexivity|]. rewrite setdict_inner_S'.
  destruct (negb _); [rewrite IH|]; unfold fw_rest; dsred; reflexivity.
Qed.
Lemma fw_rest_setdict_outer f : forall s, fw_rest (setdict_outer f s) = fw_rest s.
Proof.
  induction f as [|f IH]; intros s; [reflexivity|]. cbn [setdict_outer]. destruct (MIN_MATCH <=? _); [|reflexivity].
  destruct (setdict_inner _ s _ _) as [s1 str] eqn:E.
  pose proof (fw_rest_setdict_inner (Z.to_nat (ds_lookahead s - (MIN_MATCH - 1))) s (ds_strstart s) (ds_lookahead s - (MIN_MATCH - 1))) as E1.
  rewrite E in E1. cbn [fst] in E1.
  rewrite IH, fw_rest_fill_window. rewrite <- E1. unfold fw_rest; dsred; reflexivity.
Qed.

Ltac zok_cs := unfold zstrm_okP, zstrm_of_cs; cbn [zs_total_in zs_total_out zs_adler zs_data_type cstrm_of_call cs_total_in cs_total_out cs_adler cs_data_type].

Theorem setdict_zok_totals : forall s zc dict,
  zstrm_okP (zc_strm zc) -> bytes_okP dict -> ds_wrap s = 1 -> zlength dict < ds_w_size s ->
  let z' := zr_strm (snd (deflateSetDictionary_m s zc dict)) in
  zstrm_okP z' /\ zs_total_out z' = zs_total_out (zc_strm zc)
  /\ (zs_total_in (zc_strm zc) + zlength dict < 2 ^ 64 ->
      0 <= zs_total_in z' <= zs_total_in (zc_strm zc) + zlength dict).
Proof.
  intros s zc dict Hz Hb Hw Hlen. pose proof Hz as ((T0 & T1) & (O0 & O1) & (A0 & A1) & (D0 & D1)). pose proof (zlength_nonneg dict) as LN.
  cbv zeta. unfold deflateSetDictionary_m. dsred. rewrite Hw. change (1 =? 2) with false. change (1 =? 1) with true. cbn [orb andb].
  destruct (deflateStateCheck _).
  { cbn [snd zr_strm zret_of_cs]. zok_cs. repeat split; try assumption; lia. }
  match goal with |- context [if ?c then (_, zret_of_cs _ Z_STREAM_ERROR) else _] => destruct c end.
  { cbn [snd zr_strm zret_of_cs]. zok_cs. repeat split; try assumption; lia. }
  cbv zeta. dsred.
  destruct (Z.leb_spec (ds_w_size s) (zlength dict)); [exfalso; lia|].
  cbn [snd fst].
  match goal with |- context [setdict_outer ?f (fill_window ?w)] => set (w1 := w); set (fu := f) end.
  assert (Hadl : 0 <= adler32_upd (zs_adler (zc_strm zc)) dict < 2 ^ 64).
  { apply adler32_upd_range. intros b Hin. exact (proj1 (List.Forall_forall _ _) Hb b Hin). }

  assert (K : ZK None (adler32_upd (zs_adler (zc_strm zc)) dict) w1).
  { subst w1. unfold ZK, ZKT. dsred. cbn [cstrm_of_call cs_adler cs_total_in]. split; [reflexivity|]. split; [reflexivity|]. lia. }
  pose proof (ZK_setdict_outer None _ fu _ (ZK_fill_window None _ _ K)) as (Kw & Ka & Kt). unfold ZKT in Kt.

  assert (K2 : zs_total_in (zc_strm zc) + zlength dict < 2 ^ 64 ->
               ZK (Some (zs_total_in (zc_strm zc) + zlength dict)) (adler32_upd (zs_adler (zc_strm zc)) dict) (setdict_outer fu (fill_window w1))).
  { intros HW. apply ZK_setdict_outer, ZK_fill_window. subst w1. unfold ZK, ZKT. dsred. cbn [cstrm_of_call cs_adler cs_total_in cs_avail_in].
    unfold zlength in *. split; [reflexivity|]. split; [reflexivity|]. lia. }
  pose proof (fw_rest_setdict_outer fu (fill_window w1)) as R1. rewrite fw_rest_fill_window in R1.
  pose proof (fw_rest_fields _ _ R1) as (_ & _ & (_ & _ & _ & Eto & Emsg & Edt)).
  set (T := setdict_outer fu (fill_window w1)) in *. clearbody T.
  subst w1.
  cbn [snd zr_strm zret_of_cs]. unfold zstrm_okP, zstrm_of_cs. cbn [zs_total_in zs_total_out zs_adler zs_data_type]. dsred.
  rewrite Eto, Edt, Ka. dsred. cbn [cstrm_of_call cs_total_out cs_msg cs_data_type cs_adler cs_total_in].
  split; [repeat split; lia|]. split; [reflexivity|].
  intros HW. destruct (K2 HW) as (_ & _ & KT). unfold ZKT in KT. cbn [cstrm_of_call cs_total_in cs_avail_in] in KT. lia.
Qed.

Theorem setdict_zok : forall s zc dict,
  zstrm_okP (zc_strm zc) -> bytes_okP dict -> ds_wrap s = 1 -> zlength dict < ds_w_size s ->
  zstrm_okP (zr_strm (snd (deflateSetDictionary_m s zc dict))).
Proof. intros s zc dict Hz Hb Hw Hlen. exact (proj1 (setdict_zok_totals s zc dict Hz Hb Hw Hlen)). Qed.

Theorem zdd_setdict_zok : forall x dict,
  zstrm_okP (dz_z x) -> bytes_okP dict -> ds_wrap (dz_s x) = 1 -> zlength dict < ds_w_size (dz_s x) ->
  zstrm_okP (dz_z (fst (zdd_setdict x dict))).
Proof.
  intros x dict Hz Hb Hw Hl. unfold zdd_setdict.
  pose proof (setdict_zok (dz_s x) (zc_none (dz_z x)) dict Hz Hb Hw Hl) as X.
  destruct (deflateSetDictionary_m (dz_s x) (zc_none (dz_z x)) dict) as [s' zr]. cbn [fst snd dz_z] in *. exact X.
Qed.

Theorem zdd_setdict_totals : forall x dict,
  zstrm_okP (dz_z x) -> bytes_okP dict -> ds_wrap (dz_s x) = 1 -> zlength dict < ds_w_size (dz_s x) ->
  zs_total_in (dz_z x) + zlength dict < 2 ^ 64 ->
  zs_total_out (dz_z (fst (zdd_setdict x dict))) = zs_total_out (dz_z x)
  /\ 0 <= zs_total_in (dz_z (fst (zdd_setdict x dict))) <= zs_total_in (dz_z x) + zlength dict.
Proof.
  intros x dict Hz Hb Hw Hl HW. unfold zdd_setdict.
  pose proof (setdict_zok_totals (dz_s x) (zc_none (dz_z x)) dict Hz Hb Hw Hl) as X. cbv zeta in X.
  destruct (deflateSetDictionary_m (dz_s x) (zc_none (dz_z x)) dict) as [s' zr]. cbn [fst snd dz_z zc_none zc_strm] in *.
  destruct X as (_ & X1 & X2). split; [exact X1 | exact (X2 HW)].
Qed.
