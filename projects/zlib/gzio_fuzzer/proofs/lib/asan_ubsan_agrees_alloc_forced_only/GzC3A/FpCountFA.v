(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/jsoncons/fuzz_json_cursor/proofs/lib/CJ/Spec/FmtFpTail.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 238 of its 263 lines of code are new or changed and 732 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_halts_any_exit/GzC3A/FpCountFA.v of this fuzz target, with its module paths changed. *)

From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp NumBase FmtFpProps SoftFloatProps
  FmtFpDig FmtFpRun FmtFpTail FmtFpF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require FmtFp_factsNF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P Require F_printf_snfp.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Opaque zrepeat.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac dlia := Z.div_mod_to_equations; lia.

Module GNF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P.FmtFp_factsNF.
Module PSF := OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFPA.P.F_printf_snfp.

(* ------------------------------------------------------------------------- *)
(* The division phase keeps a limb                                           *)
(* ------------------------------------------------------------------------- *)

Lemma dn_body_z : forall p r s s', 0 <= r -> fmt_fp_dn_body p CHR_f r s = Some s' ->
  (let '(_, _, z, _) := s in 1 <= z) -> (let '(_, _, z', _) := s' in 1 <= z').
Proof.
  intros p r [[[big a] z] e2] s' Hr E Hz. cbn in Hz. unfold fmt_fp_dn_body in E.
  destruct (fmt_fp_dn_inner _ _ _ _) as [[[b d] c]|]; [| discriminate E].
  change (Z.lor CHR_f 32 =? CHR_f) with true in E.
  assert (U : 0 <= u32 (p + LDBL_MANT_DIG / 3 + 8)) by (unfold u32; apply Z.mod_pos_bound; lia).
  assert (N1 : 1 <= 1 + u32 (p + LDBL_MANT_DIG / 3 + 8) / 9) by (pose proof (Z.div_pos _ 9 U ltac:(lia)); lia).
  destruct (negb (c =? 0)); cbv beta iota zeta in E; injection E as <-; cbv beta iota;
    match goal with |- context [if ?C then _ else _] => destruct C end; lia.
Qed.

Lemma dn_z : forall fuel p r s s', 0 <= r -> fmt_fp_dn fuel p CHR_f r s = Some s' ->
  (let '(_, _, z, _) := s in 1 <= z) -> (let '(_, _, z', _) := s' in 1 <= z').
Proof.
  induction fuel as [|fuel IH]; intros p r s s' Hr E Hz; [discriminate E|].
  destruct s as [[[big a] z] e2]. cbn [fmt_fp_dn] in E.
  destruct (e2 <? 0); [| injection E as <-; exact Hz].
  destruct (fmt_fp_dn_body p CHR_f r (big, a, z, e2)) as [s1|] eqn:E1; [| discriminate E].
  exact (IH p r s1 s' Hr E (dn_body_z p r _ s1 Hr E1 Hz)).
Qed.

(* ------------------------------------------------------------------------- *)
(* The text of "%f"                                                          *)
(* ------------------------------------------------------------------------- *)

(** [emit_f] at precision 6: the integer limbs from [min r a] (the first without leading zeros), ".", 6 digits. *)
Lemma emit_f_len : forall o big a r z k0, W9 big -> 0 <= a -> 0 <= r <= 127 -> 0 <= z <= 128 ->
  DIGk (znth big (if r <? a then r else a)) k0 -> 0 <= k0 <= 9 ->
  exists txt, fmt_fp_emit_f o big a r z 6 0 = Some (o ++ txt) /\
    zlength txt = Z.max k0 1 + 9 * (r - (if r <? a then r else a)) + 7.
Proof.
  intros o big a r z k0 WB Ha Hr Hz D0 Hk0. unfold fmt_fp_emit_f.
  set (a0 := if r <? a then r else a) in *.
  assert (A0 : 0 <= a0 <= r) by (subst a0; destruct (Z.ltb_spec r a); lia).
  clearbody a0.
  destruct (fint_spec big a0 r o k0 WB A0 ltac:(lia) D0 Hk0) as [t1 (E1 & F1 & L1)]. rewrite E1.
  change (negb (6 =? 0) || negb (Z.land 0 ALT_FORM =? 0)) with true. cbv iota.
  destruct (ffrac_spec big z (r + 1) 6 (out (o ++ t1) [CHR_dot]) WB ltac:(lia) ltac:(lia)) as [d' [p' [t3 (E3 & F3 & L3 & P3)]]].
  rewrite E3. rewrite pad_exact by lia.
  exists (t1 ++ [CHR_dot] ++ t3 ++ zrepeat CHR_0 (p' + 9 - 9)). unfold out. split; [rewrite <- !app_assoc; reflexivity|].
  rewrite !zlength_app, zlength_zrepeat', L1, L3. unfold zlength at 1. cbn [length]. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* After rounding                                                            *)
(* ------------------------------------------------------------------------- *)

(** The state the text is printed from: FmtFpF's [TSF], and the exponent tied to the first limb. *)
Definition HINV (r0 : Z) (big : list Z) (a z e : Z) : Prop :=
  TSF r0 big a z e /\
  (a <= r0 -> znth big a <> 0 /\ exists k, 1 <= k <= 9 /\ DIGk (znth big a) k /\ e = 9 * (r0 - a) + k - 1) /\
  (r0 < a -> e <= 0 /\ znth big r0 = 0).

(** [cnt_spec]'s count of a nonzero limb as [DIGk] (so that no power of 10 with a variable exponent reaches lia). *)
Lemma cnt_DIGk : forall v e0, 0 <= v < NB -> v <> 0 ->
  exists k, fmt_fp_cnt TEN_FUEL v (10, e0) = Some (10 ^ k, e0 + k - 1) /\ 1 <= k <= 9 /\ DIGk v k.
Proof.
  intros v e0 Hv NZ. destruct (cnt_spec v e0 Hv) as [k (E & Hk & H1 & H2)].
  exists k. split; [exact E|]. split; [exact Hk|]. right. split; [exact (proj1 Hk)|]. split; [exact (H2 NZ)| exact H1].
Qed.

(** FmtFpF's [R_total_f], with the exponent tied to the first limb. *)
Lemma R_count_f : forall prefix pl r0 big a z e, POSTF r0 big a z -> (r0 = 0 -> 1 <= z) -> ffp_e big a r0 z = Some e ->
  exists bigR aR zR eR, ffp_R CHR_f 6 prefix pl big a r0 z e 6 = Some (bigR, aR, zR, eR) /\ HINV r0 bigR aR zR eR /\ 0 <= aR.
Proof.
  intros prefix pl r0 big a z e (WB & LB & AZ & Z7 & NZ & ZB & R) HZ1 Ee.
  assert (HR : r0 = 0 \/ r0 = 122) by (destruct R as [(-> & _)|(-> & _)]; lia).
  assert (HA : r0 = 0 \/ (r0 = 122 /\ 118 <= a)) by (destruct R as [(-> & _)|(-> & ? & _)]; [left; reflexivity| right; lia]).
  assert (AZL : a <= r0 -> a < z).
  { intros H. destruct R as [(-> & _ & _) | (-> & _ & AZ' & _)]; [specialize (HZ1 eq_refl); lia | lia]. }
  (* the exponent before rounding *)
  assert (HE : (a <= r0 -> exists k, 1 <= k <= 9 /\ DIGk (znth big a) k /\ e = 9 * (r0 - a) + k - 1)
               /\ (r0 < a -> e <= 0) /\ -2000 <= e <= 2000).
  { unfold ffp_e in Ee. destruct (a <? z) eqn:Hlt; [apply Z.ltb_lt in Hlt | apply Z.ltb_ge in Hlt].
    - destruct (cnt_DIGk (znth big a) (9 * (r0 - a)) (WB a) NZ) as [k (E & Hk & Dk)]. rewrite E in Ee.
      cbn in Ee. injection Ee as <-. clear E.
      split; [intros _; exists k; split; [exact Hk|]; split; [exact Dk | lia]|].
      split; [intros H; lia | destruct HR as [-> | ->]; lia].
    - injection Ee as <-. split; [intros H; specialize (AZL H); lia|]. split; [intros _; lia | lia]. }
  destruct HE as (HE1 & HE2 & HE3).
  assert (H0 : forall zz, 0 <= zz <= 127 -> HINV r0 big a zz e).
  { intros zz Hzz. unfold HINV, TSF. split.
    - split; [exact WB|]. split; [exact LB|]. split; [lia|]. split; [lia|].
      split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; lia]| exact HE3].
    - split; [intros H; split; [exact NZ| exact (HE1 H)]|]. intros H. split; [exact (HE2 H)| apply ZB; lia]. }
  unfold ffp_R.
  destruct (Z.ltb_spec 6 (9 * (z - r0 - 1))) as [JL|JG].
  2:{ eexists _, _, _, _. split; [reflexivity|]. split; [apply H0; lia| lia]. }
  change LDBL_MAX_EXP with 16384. change (Z.quot (6 + 9 * 16384) 9 - 16384) with 0. change (Z.rem (6 + 9 * 16384) 9) with 6.
  rewrite (powi_spec 6) by lia. change (10 ^ (9 - 6)) with 1000. cbv zeta.
  replace (r0 + 1 + 0) with (r0 + 1) by lia.
  set (d := r0 + 1). assert (Hd : 1 <= d <= 123) by (subst d; lia).
  set (x := znth big d mod 1000).
  assert (Hx : 0 <= x <= znth big d /\ 0 <= x < 1000).
  { subst x. pose proof (WB d). pose proof (Z.mod_pos_bound (znth big d) 1000 ltac:(lia)). split; [|lia]. split; [lia|]. apply Z.mod_le; lia. }
  assert (ZZ : 0 <= (if d + 1 <? z then d + 1 else z) <= 127) by (destruct (d + 1 <? z); lia).
  destruct (negb (x =? 0) || negb (d + 1 =? z)).
  2:{ eexists _, _, _, _. split; [reflexivity|]. split; [apply H0; exact ZZ| lia]. }
  set (big1 := zupd big d (znth big d - x)).
  assert (W1 : W9 big1). { subst big1. apply W9_zupd; [exact WB|]. pose proof (WB d). lia. }
  assert (L1 : zlength big1 = 128) by (subst big1; rewrite zlength_zupd; exact LB).
  assert (U1 : forall i, i <> d -> znth big1 i = znth big i) by (intros i Hi; subst big1; apply znth_zupd_neq; lia).
  assert (H1 : forall zz, 0 <= zz <= 127 -> HINV r0 big1 a zz e).
  { intros zz Hzz. unfold HINV, TSF. split.
    - split; [exact W1|]. split; [exact L1|]. split; [lia|]. split; [lia|].
      split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; lia]| exact HE3].
    - split.
      + intros H. rewrite (U1 a ltac:(subst d; lia)). split; [exact NZ| exact (HE1 H)].
      + intros H. split; [exact (HE2 H)|]. rewrite (U1 r0 ltac:(subst d; lia)). apply ZB; lia. }
  assert (FIN : forall cmp : bool, exists bigR aR zR eR,
    match (if cmp
           then match fmt_fp_carry BIG_FUEL (zupd big1 d (u32 (znth big1 d + 1000)), d, a) with
                | Some (big0, d0, a0) =>
                  match fmt_fp_cnt TEN_FUEL (znth big0 a0) (10, 9 * (r0 - a0)) with
                  | Some (_, e0) => Some (big0, a0, d0, e0)
                  | None => None
                  end
                | None => None end
           else Some (big1, a, d, e)) with
    | Some (big0, a0, d0, e0) => Some (big0, a0, if d0 + 1 <? z then d0 + 1 else z, e0)
    | None => None end = Some (bigR, aR, zR, eR) /\ HINV r0 bigR aR zR eR /\ 0 <= aR).
  { intros cmp. destruct cmp.
    2:{ eexists _, _, _, _. split; [reflexivity|]. split; [apply H1; destruct (d + 1 <? z); lia| lia]. }
    assert (V1 : znth big1 d = znth big d - x) by (subst big1; apply znth_zupd_eq; rewrite LB; lia).
    assert (M1 : (znth big d - x) mod 1000 = 0).
    { subst x. rewrite Zminus_mod, Zmod_mod, Z.sub_diag. reflexivity. }
    assert (V1b : 0 <= znth big1 d <= NB - 1000).
    { rewrite V1. pose proof (WB d) as Wd. unfold NB in *. split; [lia|]. clear - M1 Wd Hx. dlia. }
    rewrite (u32_id (znth big1 d + 1000)) by (unfold NB in V1b; lia).
    set (big2 := zupd big1 d (znth big1 d + 1000)).
    assert (L2 : zlength big2 = 128) by (subst big2; rewrite zlength_zupd; exact L1).
    assert (V2 : znth big2 d = znth big1 d + 1000) by (subst big2; apply znth_zupd_eq; rewrite L1; lia).
    assert (U2 : forall i, i <> d -> znth big2 i = znth big i)
      by (intros i Hi; subst big2; rewrite znth_zupd_neq by lia; apply U1; exact Hi).
    assert (O2 : forall i, i <> d -> 0 <= znth big2 i < NB). { intros i Hi. rewrite (U2 i Hi). apply WB. }
    destruct (Z_le_gt_dec a d) as [AD|AD].
    - (* the carry *)
      destruct (carry_spec big2 d a L2 ltac:(lia) ltac:(lia) O2 ltac:(rewrite V2; lia))
        as [big3 [d3 [a3 (E3 & L3 & W3 & A3 & A3r & D3 & DD3 & Below3 & Mid3 & _)]]].
      { intros A0. subst a. split; [lia|]. destruct R as [(_ & B0 & _)|(-> & ? & _)]; [|lia].
        rewrite (U2 0 ltac:(subst d; lia)). unfold NB. lia. }
      rewrite E3.
      assert (NZ3 : znth big3 a3 <> 0).
      { destruct A3r as [-> | (-> & _ & One)]; [| rewrite One; lia].
        destruct (Z.eq_dec d3 a) as [E|N]; [subst d3; lia|].
        rewrite (Mid3 a ltac:(lia)). destruct (Z.eq_dec a d) as [->|Nd]; [rewrite V2; lia|].
        rewrite (U2 a Nd). exact NZ. }
      destruct (cnt_DIGk (znth big3 a3) (9 * (r0 - a3)) (W3 a3) NZ3) as [k (E4 & Hk & Dk)]. rewrite E4.
      eexists _, _, _, _. split; [reflexivity|]. split; [| exact A3]. clear E4.
      unfold HINV, TSF. split.
      + split; [exact W3|]. split; [exact L3|]. split; [lia|]. split; [destruct (d3 + 1 <? z); lia|].
        split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; destruct A3r as [->|(-> & _)]; lia]| lia].
      + split.
        * intros H. split; [exact NZ3|]. exists k. split; [exact Hk|]. split; [exact Dk| lia].
        * intros H. split; [lia|]. rewrite (Below3 r0 ltac:(lia)). rewrite (U2 r0 ltac:(subst d; lia)).
          apply ZB. destruct A3r as [->|(-> & _)]; lia.
    - (* [d] below the first limb: no carry *)
      assert (BD0 : znth big d = 0) by (apply ZB; lia).
      assert (X0 : x = 0) by (subst x; rewrite BD0; reflexivity).
      rewrite carry_none by (rewrite V2, V1, BD0, X0; lia).
      assert (W2 : W9 big2). { intros i. destruct (Z.eq_dec i d) as [->|NE]; [rewrite V2, V1, BD0, X0; unfold NB; lia| apply O2; exact NE]. }
      destruct (cnt_spec (znth big2 a) (9 * (r0 - a)) (W2 a)) as [k (E4 & Hk & _)]. rewrite E4.
      eexists _, _, _, _. split; [reflexivity|]. split; [| lia]. clear E4.
      unfold HINV, TSF. split.
      + split; [exact W2|]. split; [exact L2|]. split; [lia|]. split; [exact ZZ|].
        split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; lia]| lia].
      + split; [intros H; subst d; lia|]. intros H. split; [lia|]. rewrite (U2 r0 ltac:(subst d; lia)). apply ZB. lia. }
  fold big1.
  destruct (negb (pl =? 0) && (znth PREFIX_STR prefix =? CHR_minus)); cbv beta iota;
  match goal with |- context [negb (f128_le ?A ?B =? 0)] => exact (FIN (negb (f128_le A B =? 0))) end.
Qed.

(** FmtFpF's [H_total_f], with the count. *)
Lemma H_count_f : forall o prefix pl r0 big a z e, HINV r0 big a z e -> 0 <= pl <= 1 ->
  exists txt ret, ffp_H o 0 0 CHR_f 6 prefix pl big a r0 z e = Some (o ++ zsub PREFIX_STR prefix pl ++ txt, ret) /\
    ret = pl + zlength txt.
Proof.
  intros o prefix pl r0 big a z e ((WB & LB & Ha & Hz & HR & He) & HL & HG) Hpl. unfold ffp_H.
  destruct (strip_total big a z ltac:(lia) ltac:(lia)) as [z' (ES & Z1 & Z2 & Z3)]. rewrite ES.
  change (Z.lor CHR_f 32 =? CHR_g) with false. cbv iota.
  change (negb (6 =? 0) || negb (Z.land 0 ALT_FORM =? 0)) with true. cbv iota.
  change (INT_MAX - 1 - 1 <? 6) with false. cbv iota. change (1 + 6 + 1) with 8.
  change CHR_f with 102. rewrite (len_f_spec 8 e) by lia. cbv beta iota.
  replace (INT_MAX - pl <? (if 0 <? e then 8 + e else 8)) with false by (symmetry; apply Z.ltb_ge; unfold INT_MAX; destruct (0 <? e); lia).
  cbv beta iota. set (l := if 0 <? e then 8 + e else 8). assert (Hl : 8 <= l <= 2008) by (subst l; destruct (Z.ltb_spec 0 e); lia).
  assert (PAD : forall oo c fl, pad oo c 0 (pl + l) fl = Some oo).
  { intros oo c fl. unfold pad. replace (0 <=? pl + l) with true by (symmetry; apply Z.leb_le; lia). rewrite orb_true_r. reflexivity. }
  assert (Z4 : 0 <= z' <= 128).
  { split; [|lia]. destruct (Z_le_gt_dec z a); [rewrite Z2; lia| specialize (Z3 ltac:(lia)); lia]. }
  (* the first printed limb and its digit count *)
  assert (DK : exists k0, DIGk (znth big (if r0 <? a then r0 else a)) k0 /\ 0 <= k0 <= 9
               /\ Z.max k0 1 + 9 * (r0 - (if r0 <? a then r0 else a)) + 7 = l).
  { destruct (Z.ltb_spec r0 a) as [RA|RA].
    - destruct (HG RA) as (Ee & B0). exists 0. split; [left; split; [exact B0| reflexivity]|].
      split; [lia|]. subst l. destruct (Z.ltb_spec 0 e); lia.
    - destruct (HL RA) as (NZ & k & Hk & Dk & Ee). exists k. split; [exact Dk|].
      split; [lia|]. subst l. destruct (Z.ltb_spec 0 e); lia. }
  destruct DK as (k0 & D0 & Hk0 & LK).
  destruct (emit_f_len (out o (zsub PREFIX_STR prefix pl)) big a r0 z' k0 WB ltac:(lia)
              ltac:(destruct HR as [->|[-> _]]; lia) Z4 D0 Hk0) as [txt (EE & LL)].
  exists txt, (Z.max 0 (pl + l)).
  rewrite !PAD. change (Z.lor 102 32 =? 102) with true. cbv iota. rewrite EE. rewrite PAD.
  unfold out. rewrite <- app_assoc. split; [reflexivity|]. lia.
Qed.

(* ------------------------------------------------------------------------- *)
(* The count                                                                 *)
(* ------------------------------------------------------------------------- *)

(** A finite float that fits a float: FmtFpF's [fmt_fp_f_total], with the count. *)
Theorem fmt_fp_f_count : forall d, dflt d -> forall txt ret,
  fmt_fp [] (f128_of_d d) 0 (-1) 0 CHR_f = Some (txt, ret) -> ret = zlength txt.
Proof.
  intros d Hd txt ret HF.
  destruct (fmt_loops_f d Hd) as [nz [fr [e0 [y2 (C1 & C2 & C3 & C4 & REST)]]]].
  cbv zeta in REST. destruct REST as (He2 & [big [z (ED & Hz & WB & LB & ZO & W0 & ZC & [s1 (EU & HS1 & DS1 & ZS1 & [big2 [a2 [z2 (EDN & PN & PZ)]]])])]]).
  rewrite fmt_fp_split, ffp_sign_0 in HF.
  set (sb := negb (signbitl (f128_of_d d) =? 0)) in HF.
  assert (Y1 : forall prefix pl, (prefix = 0 /\ pl = 1) \/ (prefix = 1 /\ pl = 0) ->
     exists t ret', ffp_C [] 0 0 CHR_f (strip_sign (f128_of_d d)) (-1) prefix pl = Some (zsub PREFIX_STR prefix pl ++ t, ret') /\
       ret' = pl + zlength t).
  2:{ assert (SS : strip_sign (f128_of_d d) = if sb then Z.lxor (f128_of_d d) F128_SIGNBIT else f128_of_d d) by reflexivity.
      destruct sb; cbv beta iota in HF; rewrite <- SS in HF;
        replace (fpclassifyl _ <=? 1) with false in HF by (symmetry; apply Z.leb_gt; lia); cbv iota in HF.
      - destruct (Y1 0 1 ltac:(left; split; reflexivity)) as [t [ret' (E & L)]].
        rewrite E in HF. injection HF as Etxt Eret. subst txt ret.
        unfold zlength in *. cbn [length app] in *. lia.
      - destruct (Y1 1 0 ltac:(right; split; reflexivity)) as [t [ret' (E & L)]].
        rewrite E in HF. injection HF as Etxt Eret. subst txt ret.
        unfold zlength in *. cbn [length app] in *. lia. }
  intros prefix pl PP. assert (Hpl : 0 <= pl <= 1) by lia.
  unfold ffp_C. rewrite C2. cbv zeta. rewrite C3. unfold ffp_C2. rewrite C4.
  change (-1 <? 0) with true. cbv iota.
  destruct nz.
  - (* a nonzero float *)
    cbv iota in ED. cbv iota.
    set (e2 := e0 - 1 - 28) in *.
    unfold ffp_D. change (128 - 5 - 1) with 122.
    set (r0 := if e2 <? 0 then 0 else 122) in *.
    rewrite ED. unfold ffp_E. rewrite EU. unfold ffp_F.
    destruct s1 as [[[b1 a1] z1] e21]. rewrite EDN.
    rewrite ffp_G_eq.
    pose proof (PN eq_refl) as PO.
    pose proof PO as (W2 & L2 & AZ2 & Z72 & _ & _ & Rr).
    assert (HR0 : r0 = 0 \/ r0 = 122) by (destruct Rr as [(-> & _)|(-> & _)]; lia).
    (* the division phase keeps a limb: for r0 = 0, 1 <= z2 *)
    assert (Z21 : r0 = 0 -> 1 <= z2).
    { intros R0. assert (E2N : e2 < 0) by (subst r0; destruct (Z.ltb_spec e2 0); [lia | discriminate R0]).
      specialize (HS1 ltac:(lia)). injection HS1 as -> -> -> ->.
      exact (dn_z DN_FUEL 6 r0 (big, r0, z, e2) (big2, a2, z2, 0) ltac:(lia) EDN ltac:(cbv beta iota; lia)). }
    destruct (ffp_e_total r0 big2 a2 z2 W2 HR0 ltac:(lia)) as [e (Ee & Heb)]. rewrite Ee.
    change (ffp_j CHR_f 6 e) with (6 - 0 * e - 0). replace (6 - 0 * e - 0) with 6 by lia.
    destruct (R_count_f prefix pl r0 big2 a2 z2 e PO Z21 Ee) as [bigR [aR [zR [eR (ER & HIR & _)]]]].
    cbv zeta. rewrite ER.
    destruct (H_count_f [] prefix pl r0 bigR aR zR eR HIR Hpl) as [t [ret' (EH & L)]].
    rewrite EH. exists t, ret'. split; [reflexivity| exact L].
  - (* zero *)
    destruct (ZC eq_refl) as (E2 & Ez & Ebig). cbv iota in ED. cbv iota.
    rewrite E2 in *. change (0 <? 0) with false in *. cbv iota in ED. cbv iota.
    unfold ffp_D. change (128 - 5 - 1) with 122. change (0 <? 0) with false. cbv iota.
    rewrite ED. unfold ffp_E. rewrite EU. rewrite (HS1 ltac:(lia)). unfold ffp_F.
    rewrite (HS1 ltac:(lia)) in EDN. rewrite EDN.
    destruct (PZ eq_refl) as (-> & -> & ->).
    assert (G0 : ffp_G [] 0 0 CHR_f 6 0 1 (zrepeat 0 128) 122 122 123 = Some ([45; 48; 46; 48; 48; 48; 48; 48; 48], 9)) by (vm_compute; reflexivity).
    assert (G1 : ffp_G [] 0 0 CHR_f 6 1 0 (zrepeat 0 128) 122 122 123 = Some ([48; 46; 48; 48; 48; 48; 48; 48], 8)) by (vm_compute; reflexivity).
    destruct PP as [[-> ->]|[-> ->]].
    + rewrite G0. exists [48; 46; 48; 48; 48; 48; 48; 48], 9. split; [reflexivity| reflexivity].
    + rewrite G1. exists [48; 46; 48; 48; 48; 48; 48; 48], 8. split; [reflexivity| reflexivity].
Qed.

(** fmt_fp's count for "%f" of a promoted float (GzFP/P/F_printf_snfp's [promoted_double]) is its text's length. *)
Theorem fpf_len : forall d txt r, PSF.promoted_double d -> fmt_fp [] (f128_of_d d) 0 (-1) 0 CHR_f = Some (txt, r) ->
  r = zlength txt.
Proof.
  intros d txt r PD HF. destruct (PSF.promoted_double_cases d PD) as [NF|FI].
  - destruct NF as [-> | [-> | ->]]; vm_compute in HF; injection HF as <- <-; reflexivity.
  - exact (fmt_fp_f_count d FI txt r HF).
Qed.
