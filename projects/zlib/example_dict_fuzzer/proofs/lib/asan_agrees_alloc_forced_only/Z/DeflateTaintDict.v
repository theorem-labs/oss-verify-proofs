(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-11: its module paths are now those of lib/asan_agrees_alloc_forced_only/. *)
From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import ZProg ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import RefDeflateRel RefDeflSafeI1 RefDeflSafeI5 RefDeflSafeI6.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Z Require Import DeflateTaintRel DeflateTaintBits DeflateTaintLz DeflateTaintBlk DeflateTaintCall.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section TaintD1.
Context {CF : dcfg} {CFOK : dcfg_ok}.

Definition sdq (s : deflate_state) : Z * Z * Z * Z * Z :=
  (ds_pending s, ds_pending_out s, ds_sym_next s, ds_lit_bufsize s, ds_level s).
Lemma sdq_eq s s' : sdq s' = sdq s ->
  ds_pending s' = ds_pending s /\ ds_pending_out s' = ds_pending_out s /\ ds_sym_next s' = ds_sym_next s
  /\ ds_lit_bufsize s' = ds_lit_bufsize s /\ ds_level s' = ds_level s.
Proof.
  intros E. unfold sdq in E.
  pose proof (f_equal (fun p => snd p) E). pose proof (f_equal (fun p => snd (fst p)) E).
  pose proof (f_equal (fun p => snd (fst (fst p))) E). pose proof (f_equal (fun p => snd (fst (fst (fst p)))) E).
  pose proof (f_equal (fun p => fst (fst (fst (fst p)))) E). cbn [fst snd] in *. repeat split; assumption.
Qed.
Lemma sdq_fill_window s : INV s -> sdq (fill_window s) = sdq s.
Proof.
  intros I. pose proof (fwk_fields _ _ (fwk_fill_window s (iv_wsize s I))) as (E1 & E2 & E3 & E4 & _ & E6).
  unfold sdq. rewrite E1, E2, E3, E4, E6. reflexivity.
Qed.
Lemma sdq_insert_string s str : sdq (fst (insert_string s str)) = sdq s.
Proof. reflexivity. Qed.

Definition SDR (W C B : Z -> Prop) (bnd : Z) (ms pm : bool) (s1 s2 : deflate_state) : Prop :=
  REL W C B bnd ms pm s1 s2 /\ INV s1 /\ INV s2 /\ (forall i, i < WHI s1 -> W i) /\ bnd <= ds_strstart s1.

Lemma setdict_inner_rel : forall k W C B bnd ms pm s1 s2 str n,
  REL W C B bnd ms pm s1 s2 -> INV s1 -> INV s2 ->
  0 <= str -> Z.of_nat k = n -> 0 < n -> str + n - 1 <= bnd ->
  (forall i, 0 <= i < str + n + 2 -> W i) -> str + n + 1 < 2 * c_ws ->
  let r1 := setdict_inner k s1 str n in let r2 := setdict_inner k s2 str n in
  snd r1 = str + n /\ snd r2 = str + n
  /\ exists C', (forall p, C p -> C' p) /\ REL W C' B bnd ms pm (fst r1) (fst r2) /\ INV (fst r1) /\ INV (fst r2)
     /\ lz5 (fst r1) = lz5 s1 /\ sdq (fst r1) = sdq s1 /\ ds_insert (fst r1) = ds_insert s1.
Proof.
  induction k as [|k IH]; intros W C B bnd ms pm s1 s2 str n R I1 I2 Hs Hk Hn Hb HW Hw; [cbn in Hk; lia|].
  cbv zeta. rewrite !setdict_inner_S'. rewrite Nat2Z.inj_succ in Hk.
  destruct (insert_string_rel W C B bnd ms pm s1 s2 str R I1 I2 ltac:(lia) ltac:(dlia) ltac:(apply HW; lia) ltac:(lia)) as (_ & R1 & _).
  pose proof (INV_insert_string s1 str I1) as I1'. pose proof (INV_insert_string s2 str I2) as I2'.
  pose proof (insert_string_lz5 s1 str) as L1. pose proof (sdq_insert_string s1 str) as Q1.
  assert (Ei : ds_insert (fst (insert_string s1 str)) = ds_insert s1) by reflexivity.
  set (s1' := fst (insert_string s1 str)) in *. set (s2' := fst (insert_string s2 str)) in *. clearbody s1' s2'.
  destruct (Z.eqb_spec (n - 1) 0) as [Z0|Z0]; cbn [negb].
  - cbn [fst snd]. split; [lia|]. split; [lia|]. exists (fun p => C p \/ p = Z.land str (c_ws - 1)).
    split; [auto|]. split; [exact R1|]. split; [exact I1'|]. split; [exact I2'|]. split; [exact L1|]. split; [exact Q1|exact Ei].
  - destruct (IH W _ B bnd ms pm s1' s2' (str + 1) (n - 1) R1 I1' I2' ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                 ltac:(intros i Hi; apply HW; lia) ltac:(lia)) as (E1 & E2 & C' & HC' & R3 & J1 & J2 & L3 & Q3 & Ei3).
    split; [lia|]. split; [lia|]. exists C'. split; [intros p Cp; apply HC'; left; exact Cp|]. split; [exact R3|].
    split; [exact J1|]. split; [exact J2|]. split; [rewrite L3; exact L1|]. split; [rewrite Q3; exact Q1|rewrite Ei3; exact Ei].
Qed.

Lemma set_la_ss s a b : set_lookahead (set_strstart s a) b = set_strstart (set_lookahead s b) a.
Proof. destruct s; reflexivity. Qed.

Lemma sd_trip_rel W C B bnd ms pm s1 s2 :
  SDR W C B bnd ms pm s1 s2 -> MIN_MATCH <= ds_lookahead s1 ->
  let n := ds_lookahead s1 - (MIN_MATCH - 1) in
  let t1 := fill_window (set_lookahead (set_strstart (fst (setdict_inner (Z.to_nat n) s1 (ds_strstart s1) n)) (snd (setdict_inner (Z.to_nat n) s1 (ds_strstart s1) n))) (MIN_MATCH - 1)) in
  let t2 := fill_window (set_lookahead (set_strstart (fst (setdict_inner (Z.to_nat n) s2 (ds_strstart s1) n)) (snd (setdict_inner (Z.to_nat n) s2 (ds_strstart s1) n))) (MIN_MATCH - 1)) in
  exists W' C' bnd', (forall p, C p -> C' p) /\ SDR W' C' B bnd' ms pm t1 t2 /\ sdq t1 = sdq s1.
Proof.
  intros (R & I1 & I2 & HW & Hb) HL. cbv zeta.
  pose proof (iv_ss s1 I1). pose proof (iv_sl s1 I1). pose proof (iv_ins s1 I1). pose proof (iv_look s1 I1). unfold MIN_MATCH in *.
  set (n := ds_lookahead s1 - (3 - 1)).
  pose proof (rel_bnd_up _ _ _ bnd (Z.max bnd (ds_strstart s1 + n - 1)) _ _ _ _ R ltac:(lia)) as R0.
  destruct (setdict_inner_rel (Z.to_nat n) _ _ _ _ _ _ _ _ (ds_strstart s1) n R0 I1 I2 ltac:(lia) ltac:(subst n; lia) ltac:(lia) ltac:(lia)
              ltac:(intros i Hi; apply HW; unfold WHI; lia) ltac:(dlia)) as (E1 & E2 & C' & HC' & R1 & J1 & J2 & L5 & Q1 & Ei).
  rewrite E1, E2.
  pose proof (lz5_eq _ _ L5) as (Ess & Elk & Ehw & Elv & Ebs).
  set (a1 := fst (setdict_inner (Z.to_nat n) s1 (ds_strstart s1) n)) in *. set (a2 := fst (setdict_inner (Z.to_nat n) s2 (ds_strstart s1) n)) in *.
  clearbody a1 a2.
  rewrite !set_la_ss.
  pose proof (rel_set_strstart _ _ _ _ _ _ _ _ (ds_strstart s1 + n) (rel_set_lookahead _ _ _ _ _ _ _ _ (3 - 1) R1)) as R2.
  pose proof (INV_set_strstart (set_lookahead a1 (3 - 1)) (ds_strstart s1 + n) ltac:(lia) ltac:(dsr; rewrite Ei; lia) ltac:(dsr; lia)
                (INV_set_lookahead a1 (3 - 1) ltac:(lia) ltac:(rewrite Ess; lia) J1)) as K1.
  pose proof (rel_strstart _ _ _ _ _ _ _ _ R1) as Ess2. pose proof (rel_insert _ _ _ _ _ _ _ _ R1) as Ei2.
  pose proof (INV_set_strstart (set_lookahead a2 (3 - 1)) (ds_strstart s1 + n) ltac:(lia) ltac:(dsr; rewrite Ei2, Ei; lia) ltac:(dsr; lia)
                (INV_set_lookahead a2 (3 - 1) ltac:(lia) ltac:(rewrite Ess2, Ess; lia) J2)) as K2.
  set (u1 := set_strstart (set_lookahead a1 (3 - 1)) (ds_strstart s1 + n)) in *.
  set (u2 := set_strstart (set_lookahead a2 (3 - 1)) (ds_strstart s1 + n)) in *.
  assert (HWu : forall i, i < WHI u1 -> W i) by (intros i Hi; apply HW; unfold WHI in *; subst u1; dsr; rewrite Ehw in Hi; lia).
  assert (Hbu : Z.max bnd (ds_strstart s1 + n - 1) <= ds_strstart u1) by (subst u1; dsr; lia).
  assert (Qu : sdq u1 = sdq s1) by (subst u1; unfold sdq in *; dsr; exact Q1).
  clearbody u1 u2.
  pose proof (fill_window_rel _ _ _ _ _ _ _ _ R2 K1 K2 HWu Hbu) as (W' & C'' & bnd' & HC'' & HW' & Hb' & R3).
  pose proof (fill_window_facts u1 K1) as (K1' & _). pose proof (fill_window_facts u2 K2) as (K2' & _).
  pose proof (sdq_fill_window u1 K1) as Qf.
  exists W', C'', bnd'. split; [intros p Cp; apply HC'', HC', Cp|]. split; [|rewrite Qf; exact Qu].
  split; [exact R3|]. split; [exact K1'|]. split; [exact K2'|]. split; [exact HW'|exact Hb'].
Qed.

Lemma setdict_outer_S' : forall f t,
  setdict_outer (S f) t =
  (if MIN_MATCH <=? ds_lookahead t then
     let n := ds_lookahead t - (MIN_MATCH - 1) in
     setdict_outer f (fill_window (set_lookahead (set_strstart (fst (setdict_inner (Z.to_nat n) t (ds_strstart t) n)) (snd (setdict_inner (Z.to_nat n) t (ds_strstart t) n))) (MIN_MATCH - 1)))
   else t).
Proof. intros f t. cbn [setdict_outer]. destruct (MIN_MATCH <=? _); [|reflexivity]. destruct (setdict_inner _ _ _ _); reflexivity. Qed.

Lemma setdict_outer_rel : forall f W C B bnd ms pm s1 s2,
  SDR W C B bnd ms pm s1 s2 ->
  exists W' C' bnd', (forall p, C p -> C' p) /\ SDR W' C' B bnd' ms pm (setdict_outer f s1) (setdict_outer f s2)
     /\ sdq (setdict_outer f s1) = sdq s1.
Proof.
  induction f as [|f IH]; intros W C B bnd ms pm s1 s2 SD.
  - exists W, C, bnd. split; [auto|]. split; [exact SD|reflexivity].
  - rewrite !setdict_outer_S'. pose proof SD as (R & I1 & I2 & HW & Hb).
    rewrite (rel_lookahead _ _ _ _ _ _ _ _ R), (rel_strstart _ _ _ _ _ _ _ _ R).
    destruct (Z.leb_spec MIN_MATCH (ds_lookahead s1)) as [L|L].
    + pose proof (sd_trip_rel W C B bnd ms pm s1 s2 SD L) as X. cbv zeta in X. destruct X as (W' & C' & bnd' & HC' & SD' & Q').
      cbv zeta. match goal with |- context [setdict_outer f ?a] => set (t1 := a) in * end.
      match goal with |- exists _ _ _, _ /\ SDR _ _ _ _ _ _ _ (setdict_outer f ?b) /\ _ => set (t2 := b) in * end.
      clearbody t1 t2.
      destruct (IH W' C' B bnd' ms pm t1 t2 SD') as (W'' & C'' & bnd'' & HC'' & SD'' & Q'').
      exists W'', C'', bnd''. split; [intros p Cp; apply HC'', HC', Cp|]. split; [exact SD''|rewrite Q''; exact Q'].
    + exists W, C, bnd. split; [auto|]. split; [exact SD|reflexivity].
Qed.

Lemma INV_sd_fin s st w :
  INV s -> 0 <= cs_avail_in st -> 0 <= cs_avail_out st ->
  INV (set_wrap (set_strm (set_match_available (set_match_length (set_prev_length (set_lookahead (set_insert (set_block_start
        (set_strstart s (ds_strstart s + ds_lookahead s)) (ds_strstart s + ds_lookahead s)) (ds_lookahead s)) 0) (MIN_MATCH - 1)) (MIN_MATCH - 1)) 0) st) w).
Proof.
  intros I Hai Hao. pose proof (iv_ss s I). pose proof (iv_look s I). pose proof (iv_sl s I). pose proof (iv_ins s I). pose proof (iv_hw s I).
  pose proof (iv_tl s I) as TL. unfold MIN_MATCH.
  destruct I; constructor; dsr; try assumption; try lia.
Qed.

Theorem setdict_rel s1 s2 zc dict :
  DCALL s1 s2 -> ds_level s1 <> 0 -> zstrm_okP (zc_strm zc) -> 0 <= zc_avail_out zc -> bytes_okP dict -> zlength dict < 256 ->
  snd (deflateSetDictionary_m s1 zc dict) = snd (deflateSetDictionary_m s2 zc dict)
  /\ DCALL (fst (deflateSetDictionary_m s1 zc dict)) (fst (deflateSetDictionary_m s2 zc dict)).
Proof.
  intros (Q & I1 & I2 & D1 & D2) Hlv Hz Hao Hb Hlen.
  pose proof (zlength_nonneg dict) as Hlen0.
  assert (DR1 : dreach (fst (deflateSetDictionary_m s1 zc dict))) by (eapply DR_setdict; [exact D1|exact Hz|exact Hb|lia|apply surjective_pairing]).
  assert (DR2 : dreach (fst (deflateSetDictionary_m s2 zc dict))) by (eapply DR_setdict; [exact D2|exact Hz|exact Hb|lia|apply surjective_pairing]).
  revert DR1 DR2.
  destruct Q as (W & C & B & bnd & ms & pm & R & HW & Hb0 & HPB & HS & HH). specialize (Hb0 Hlv).
  pose proof (iv_ss s1 I1). pose proof (iv_sl s1 I1). pose proof (iv_look s1 I1). pose proof (iv_aout s1 I1). pose proof (c_ws_range) as WR.
  unfold deflateSetDictionary_m.
  set (cs := cstrm_of_call zc).
  assert (Ain : 0 <= cs_avail_in cs) by (subst cs; cbn; exact Hlen0 || (unfold zlength; lia)).
  assert (Aout : 0 <= cs_avail_out cs) by (subst cs; cbn; exact Hao).
  pose proof (rel_set_strm _ _ _ _ _ _ _ _ cs R) as Rc. pose proof (INV_set_strm s1 cs Ain Aout I1) as Ic1. pose proof (INV_set_strm s2 cs Ain Aout I2) as Ic2.
  pose proof (r_clean _ _ _ _ _ _ _ _ Rc) as ECc.
  rewrite <- (clean_eq_fieldT deflateStateCheck _ _ ECc ltac:(intros; reflexivity)).
  destruct (deflateStateCheck (set_strm s1 cs)) eqn:Echk.
  { cbn [fst snd]. intros DR1 DR2. split; [reflexivity|]. split; [|split; [exact Ic1|split; [exact Ic2|split; assumption]]].
    exists W, C, B, bnd, ms, pm. split; [exact Rc|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [auto|]). exact HH. }
  rewrite <- (clean_eq_fieldT ds_wrap _ _ ECc ltac:(intros; reflexivity)), <- (clean_eq_fieldT ds_status _ _ ECc ltac:(intros; reflexivity)),
          <- (clean_eq_fieldT ds_lookahead _ _ ECc ltac:(intros; reflexivity)).
  match goal with |- context [if ?c then (set_strm s1 cs, _) else _] => destruct c eqn:Ebr end.
  { cbn [fst snd]. intros DR1 DR2. split; [reflexivity|]. split; [|split; [exact Ic1|split; [exact Ic2|split; assumption]]].
    exists W, C, B, bnd, ms, pm. split; [exact Rc|]. unfold WHI, SYMB, HWI in *. dsr. repeat (split; [auto|]). exact HH. }

  assert (Hl0 : ds_lookahead s1 = 0).
  { apply Bool.orb_false_elim in Ebr. destruct Ebr as [_ E3]. dsr. destruct (Z.eqb_spec (ds_lookahead s1) 0); [assumption|discriminate E3]. }

  set (v1 := if ds_wrap (set_strm s1 cs) =? 1 then set_strm (set_strm s1 cs) (cset_adler (ds_strm (set_strm s1 cs)) (adler32_upd (cs_adler (ds_strm (set_strm s1 cs))) dict)) else set_strm s1 cs).
  set (v2 := if ds_wrap (set_strm s1 cs) =? 1 then set_strm (set_strm s2 cs) (cset_adler (ds_strm (set_strm s2 cs)) (adler32_upd (cs_adler (ds_strm (set_strm s2 cs))) dict)) else set_strm s2 cs).
  assert (Rv : REL W C B bnd ms pm v1 v2 /\ INV v1 /\ INV v2 /\ ds_strm v2 = ds_strm v1 /\ lz5 v1 = lz5 s1 /\ sdq v1 = sdq s1 /\ ds_insert v1 = ds_insert s1
               /\ 0 <= cs_avail_out (ds_strm v1) /\ 0 <= cs_avail_in (ds_strm v1)).
  { subst v1 v2. destruct (ds_wrap (set_strm s1 cs) =? 1).
    - split; [apply rel_set_strm; exact Rc|]. split; [apply INV_set_strm; [dsr; exact Ain|dsr; exact Aout|exact Ic1]|].
      split; [apply INV_set_strm; [dsr; exact Ain|dsr; exact Aout|exact Ic2]|]. dsr. repeat split; try reflexivity; [exact Aout|exact Ain].
    - dsr. split; [exact Rc|]. split; [exact Ic1|]. split; [exact Ic2|]. repeat split; try reflexivity; [exact Aout|exact Ain]. }
  destruct Rv as (Rv & Iv1 & Iv2 & Esv & L5v & Qv & Eiv & Aov & Aiv).
  change (if ds_wrap (set_strm s1 cs) =? 1 then set_strm (set_strm s1 cs) (cset_adler (ds_strm (set_strm s1 cs)) (adler32_upd (cs_adler (ds_strm (set_strm s1 cs))) dict)) else set_strm s1 cs) with v1.
  change (if ds_wrap (set_strm s1 cs) =? 1 then set_strm (set_strm s2 cs) (cset_adler (ds_strm (set_strm s2 cs)) (adler32_upd (cs_adler (ds_strm (set_strm s2 cs))) dict)) else set_strm s2 cs) with v2.
  pose proof (lz5_eq _ _ L5v) as (Essv & Elkv & Ehwv & Elvv & Ebsv).
  clearbody v1 v2.

  pose proof (rel_set_wrap _ _ _ _ _ _ _ _ 0 Rv) as Rw. pose proof (INV_set_wrap v1 0 Iv1) as Iw1. pose proof (INV_set_wrap v2 0 Iv2) as Iw2.
  dsr. rewrite (iv_wsize v1 Iv1), <- (clean_eq_fieldT ds_w_size _ _ (r_clean _ _ _ _ _ _ _ _ Rv) ltac:(intros; reflexivity)), (iv_wsize v1 Iv1).
  destruct (Z.leb_spec c_ws (zlength dict)) as [Hbig|Hbig]; [exfalso; lia|].
  dsr. rewrite ?Esv.

  set (ci := cset_avail_in (cset_next_in (cset_input (ds_strm v1) (arr_of_list dict)) 0) (zlength dict)).
  assert (Aci : 0 <= cs_avail_in ci /\ 0 <= cs_avail_out ci) by (subst ci; dsr; split; [exact Hlen0|exact Aov]).
  pose proof (rel_set_strm _ _ _ _ _ _ _ _ ci Rw) as Ri. pose proof (INV_set_strm _ ci (proj1 Aci) (proj2 Aci) Iw1) as Ii1. pose proof (INV_set_strm _ ci (proj1 Aci) (proj2 Aci) Iw2) as Ii2.
  set (w1 := set_strm (set_wrap v1 0) ci) in *. set (w2 := set_strm (set_wrap v2 0) ci) in *.
  assert (SDw : SDR W C B bnd ms pm w1 w2).
  { split; [exact Ri|]. split; [exact Ii1|]. split; [exact Ii2|]. subst w1. unfold WHI in *. dsr. rewrite Ehwv, Essv, Elkv. split; [exact HW|exact Hb0]. }
  assert (Qw : sdq w1 = sdq s1) by (subst w1; unfold sdq in *; dsr; exact Qv).
  clearbody w1 w2.

  destruct SDw as (Rw' & Iw1' & Iw2' & HWw & Hbw).
  pose proof (fill_window_rel _ _ _ _ _ _ _ _ Rw' Iw1' Iw2' HWw Hbw) as (W1 & C1 & bnd1 & HC1 & HW1 & Hb1 & Rf).
  pose proof (fill_window_facts w1 Iw1') as (If1 & _). pose proof (fill_window_facts w2 Iw2') as (If2 & _).
  pose proof (sdq_fill_window w1 Iw1') as Qf.
  destruct (setdict_outer_rel (Z.to_nat (zlength dict + 2)) W1 C1 B bnd1 ms pm (fill_window w1) (fill_window w2)
              ltac:(split; [exact Rf|]; split; [exact If1|]; split; [exact If2|]; split; [exact HW1|exact Hb1]))
    as (W2 & C2 & bnd2 & HC2 & (Ro & Io1 & Io2 & HWo & Hbo) & Qo).
  rewrite Qf, Qw in Qo. pose proof (sdq_eq _ _ Qo) as (Ep & Epo & Esn & Elb & Elv).
  set (o1 := setdict_outer _ (fill_window w1)) in *. set (o2 := setdict_outer _ (fill_window w2)) in *. clearbody o1 o2.

  pose proof (r_clean _ _ _ _ _ _ _ _ Ro) as ECo. cbn [fst snd].
  rewrite <- !(clean_eq_fieldT ds_strstart _ _ ECo ltac:(intros; reflexivity)), <- !(clean_eq_fieldT ds_lookahead _ _ ECo ltac:(intros; reflexivity)).
  pose proof (iv_ss o1 Io1). pose proof (iv_look o1 Io1). pose proof (iv_aout o1 Io1). pose proof (iv_ain o1 Io1).
  intros DR1 DR2.
  match goal with |- _ /\ DCALL ?f1 ?f2 => set (z1 := f1) in *; set (z2 := f2) in * end.
  assert (Rz : REL W2 C2 B bnd2 ms pm z1 z2).
  { subst z1 z2. rewrite <- (clean_eq_fieldT ds_strm _ _ ECo ltac:(intros; reflexivity)).
    apply rel_set_wrap, rel_set_strm, rel_set_match_available. apply rel_set_match_length; [|unfold MIN_MATCH; intros; exfalso; lia].
    apply rel_set_prev_length; [|unfold MIN_MATCH; intros; exfalso; lia].
    apply rel_set_lookahead, rel_set_insert, rel_set_block_start, rel_set_strstart. exact Ro. }
  split.
  { f_equal. subst z1 z2. dsr. rewrite <- (clean_eq_fieldT ds_strm _ _ ECo ltac:(intros; reflexivity)). reflexivity. }
  split; [|split; [|split; [|split; assumption]]].
  - exists W2, C2, B, bnd2, ms, pm. split; [exact Rz|].
    subst z1. unfold WHI, SYMB, HWI in *. dsr. rewrite Ep, Epo, Esn, Elb, Elv.
    split; [intros i Hi; apply HWo; lia|]. split; [intros _; lia|]. split; [exact HPB|]. split; [exact HS|apply HWI4_look0].
  - subst z1. apply INV_sd_fin; [exact Io1| dsr; exact Aiv | dsr; lia].
  - subst z2. rewrite <- (clean_eq_fieldT ds_strm _ _ ECo ltac:(intros; reflexivity)).
    pose proof (rel_strstart _ _ _ _ _ _ _ _ Ro) as E1. pose proof (rel_lookahead _ _ _ _ _ _ _ _ Ro) as E2. rewrite <- E1, <- E2.
    apply INV_sd_fin; [exact Io2| dsr; exact Aiv | dsr; lia].
Qed.

End TaintD1.
