(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/jsoncons/fuzz_json_cursor/proofs/lib/CJ/Spec/FmtFpRun.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its numbers changed; 380 of its 482 lines of code are new or changed and 316 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/Spec/FmtFpF.v of this fuzz target, with its module paths changed; 10 of its 482 lines of code are new or changed and 10 lines of the source are left out. *)
From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp NumBase FmtFpProps SoftFloatProps FmtFpDig FmtFpRun.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Opaque zrepeat.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac dlia := Z.div_mod_to_equations; lia.






Definition needf (p : Z) : Z := 1 + u32 (p + 37 + 8) / 9.
Lemma needf_6 : needf 6 = 6. Proof. reflexivity. Qed.

Definition DNF (need : Z) (s : list Z * Z * Z * Z) : Prop :=
  let '(big, a, z, e2) := s in
  W9 big /\ zlength big = 128 /\ 0 <= a <= z /\ z <= need /\ znth big a <> 0 /\ zeros_below big a /\
  -1102 <= e2 <= 0 /\ znth big 0 < 2^29.


Lemma dn_inner_empty : forall sh z big c, fmt_fp_dn_inner sh BIG_FUEL z (big, z, c) = Some (big, z, c).
Proof.
  intros sh z big c. unfold BIG_FUEL. cbn [fmt_fp_dn_inner].
  replace (z <? z) with false by (symmetry; apply Z.ltb_irrefl). reflexivity.
Qed.

Lemma dn_body_spec_f : forall p big a z e2, 0 <= p -> 2 <= needf p <= 127 -> DNF (needf p) (big, a, z, e2) -> e2 < 0 ->
  exists s', fmt_fp_dn_body p CHR_f 0 (big, a, z, e2) = Some s' /\ DNF (needf p) s' /\
    (let '(_, _, _, e2') := s' in e2' = e2 + Z.min 9 (- e2)).
Proof.
  intros p big a z e2 Hp Hneed (WB & LB & AZ & ZN & NZ & ZB & E2 & B0) C1.
  unfold fmt_fp_dn_body.
  set (sh := Z.min 9 (- e2)). assert (Hsh : 1 <= sh <= 9) by (subst sh; lia).
  change LDBL_MANT_DIG with 113. change (113 / 3) with 37.
  fold (needf p). set (need := needf p) in *.
  change (Z.lor CHR_f 32 =? CHR_f) with true. cbv iota.
  destruct (Z.eq_dec a z) as [EAZ|NAZ].
  -
    subst a. rewrite dn_inner_empty.
    replace (znth big z =? 0) with false by (symmetry; apply Z.eqb_neq; exact NZ).
    change (negb (0 =? 0)) with false. cbv iota.
    replace (need <? z - 0) with false by (symmetry; apply Z.ltb_ge; lia).
    eexists. split; [reflexivity|]. split; [| reflexivity].
    unfold DNF. split; [exact WB|]. split; [exact LB|]. split; [lia|]. split; [exact ZN|]. split; [exact NZ|]. split; [exact ZB|]. split; [subst sh; lia| exact B0].
  - assert (AZ' : 0 <= a < z) by lia.
    destruct (dn_inner_spec sh a z big Hsh AZ' ltac:(lia) WB LB NZ) as [b [c (E1 & (W1 & L1 & [rm [Hrm Hc]] & AD & U1 & D0 & D1))]].
    rewrite E1.
    destruct (D1 ltac:(lia)) as [BA BS].
    assert (P2 : 2 <= 2 ^ sh). { change 2 with (2^1) at 1. apply Z.pow_le_mono_r; lia. }
    assert (Hc2 : 0 <= c < NB). { pose proof (dn_word_bound sh 0 rm Hsh ltac:(unfold NB; lia) Hrm) as X. rewrite Z.shiftr_0_l in X. lia. }
    assert (B0' : znth b 0 < 2^29).
    { destruct (Z.eq_dec a 0) as [A0|A0].
      - rewrite A0 in BA. rewrite BA. rewrite Z.shiftr_div_pow2 by lia.
        pose proof (WB 0). apply Z.div_lt_upper_bound; [lia|]. nia.
      - rewrite U1 by lia. exact B0. }
    set (a' := if znth b a =? 0 then a + 1 else a).
    assert (A' : (znth b a <> 0 /\ a' = a) \/ (znth b a = 0 /\ a' = a + 1)).
    { subst a'. destruct (Z.eqb_spec (znth b a) 0); [right| left]; auto. }
    clearbody a'.
    assert (ZB' : zeros_below b a').
    { intros k Hk. destruct A' as [[N ->]|[Zr ->]].
      - rewrite U1 by lia. apply ZB. lia.
      - destruct (Z.eq_dec k a) as [->|]; [exact Zr|]. rewrite U1 by lia. apply ZB. lia. }
    set (bz := if negb (c =? 0) then (zupd b z c, z + 1) else (b, z)).

    assert (BZ : exists b1 z1, bz = (b1, z1) /\ W9 b1 /\ zlength b1 = 128 /\ z <= z1 <= z + 1 /\
                 a' < z1 /\ znth b1 a' <> 0 /\ zeros_below b1 a' /\ znth b1 0 < 2^29 /\
                 (z1 = z + 1 -> znth b1 z <> 0)).
    { subst bz. destruct (Z.eqb_spec c 0) as [C0|C0]; cbn [negb].
      - eexists _, _. split; [reflexivity|]. split; [exact W1|]. split; [exact L1|]. split; [lia|].
        destruct A' as [[N ->]|[Zr ->]]. { split; [lia|]. split; [exact N|]. split; [exact ZB'|]. split; [exact B0'| lia]. }
        rewrite BA in Zr. destruct (BS Zr) as [B1 B2].
        destruct (Z.eq_dec z (a + 1)) as [E|NE]. { exfalso. specialize (B1 E). lia. }
        split; [lia|]. split; [specialize (B2 ltac:(lia)); lia|]. split; [exact ZB'|]. split; [exact B0'| lia].
      - eexists _, _. split; [reflexivity|]. split; [apply W9_zupd; [exact W1| lia]|]. split; [rewrite zlength_zupd; exact L1|]. split; [lia|].
        assert (ZZ : znth (zupd b z c) z <> 0) by (rewrite znth_zupd_eq by (rewrite L1; lia); exact C0).
        destruct A' as [[N ->]|[Zr ->]].
        { split; [lia|]. split; [rewrite znth_zupd_neq by lia; exact N|].
          split; [intros k Hk; rewrite znth_zupd_neq by lia; apply ZB'; lia|]. split; [rewrite znth_zupd_neq by lia; exact B0'| intros _; exact ZZ]. }
        rewrite BA in Zr. destruct (BS Zr) as [B1 B2].
        split; [lia|]. split.
        { destruct (Z.eq_dec z (a + 1)) as [->|NE].
          - exact ZZ.
          - rewrite znth_zupd_neq by lia. specialize (B2 ltac:(lia)). lia. }
        split; [intros k Hk; rewrite znth_zupd_neq by lia; apply ZB'; lia|].
        split; [destruct (Z.eq_dec z 0); [lia|]; rewrite znth_zupd_neq by lia; exact B0'| intros _; exact ZZ]. }
    destruct BZ as [b1 [z1 (-> & W2 & L2 & Z1 & AZ1 & N1 & ZB1 & B01 & ZZ1)]].
    eexists. split; [reflexivity|]. split; [| reflexivity].
    unfold DNF.
    assert (A'r : a <= a' <= a + 1) by (destruct A' as [[_ ->]|[_ ->]]; lia).
    destruct (Z.ltb_spec need (z1 - 0)) as [CAP|NCAP].
    +
      replace (0 + need) with need by lia.
      assert (z1 = z + 1) by lia. assert (z = need) by lia.
      split; [exact W2|]. split; [exact L2|]. split; [lia|]. split; [lia|]. split; [exact N1|]. split; [exact ZB1|]. split; [subst sh; lia| exact B01].
    + split; [exact W2|]. split; [exact L2|]. split; [lia|]. split; [lia|]. split; [exact N1|]. split; [exact ZB1|]. split; [subst sh; lia| exact B01].
Qed.

Lemma dn_iter_DNF : forall p n s s', 0 <= p -> 2 <= needf p <= 127 -> DNF (needf p) s -> dn_iter n p CHR_f 0 s = Some s' -> DNF (needf p) s'.
Proof.
  intros p n. induction n as [|n IH]; intros s s' Hp Hn HI E.
  - cbn in E. inversion E. subst. exact HI.
  - cbn [dn_iter] in E. destruct s as [[[big a] z] e2]. destruct (Z.ltb_spec e2 0); [|discriminate E].
    destruct (dn_body_spec_f p big a z e2 Hp Hn HI ltac:(lia)) as [s1 (E1 & HI1 & _)]. rewrite E1 in E.
    eapply IH; eauto.
Qed.

Lemma dn_spec_f : forall p s, 0 <= p -> 2 <= needf p <= 127 -> DNF (needf p) s ->
  exists s', fmt_fp_dn DN_FUEL p CHR_f 0 s = Some s' /\ DNF (needf p) s' /\ (let '(_, _, _, e2) := s' in e2 = 0).
Proof.
  intros p s Hp Hn HI. rewrite fmt_fp_dn_eq.
  destruct (owloop_total (fun s : list Z * Z * Z * Z => let '(_, _, _, e2) := s in e2 <? 0) (fmt_fp_dn_body p CHR_f 0) (DNF (needf p))
             (fun s => let '(_, _, _, e2) := s in dnm e2)) with (fuel := DN_FUEL) (s := s) as [s' (E & HI' & C)].
  - intros [[[big a] z] e2] HI1 C1. apply Z.ltb_lt in C1.
    destruct (dn_body_spec_f p big a z e2 Hp Hn HI1 C1) as [s1 (E1 & HI2 & He)].
    exists s1. split; [exact E1|]. split; [exact HI2|]. destruct s1 as [[[? ?] ?] e2']. rewrite He, dnm_step by lia.
    pose proof (dnm_pos e2 C1). unfold dnm in *. lia.
  - exact HI.
  - destruct s as [[[big a] z] e2]. destruct HI as (_ & _ & _ & _ & _ & _ & E2 & _). unfold dnm in *. unfold DN_FUEL. change (Z.of_nat 130) with 130.
    assert ((- e2 + 8) / 9 <= 124) by (apply Z.div_le_upper_bound; lia). lia.
  - exists s'. split; [exact E|]. split; [exact HI'|]. destruct s' as [[[? ?] ?] e2']. apply Z.ltb_ge in C.
    destruct HI' as (_ & _ & _ & _ & _ & _ & E2 & _). lia.
Qed.





Lemma up_body_a : forall big a z e2 b' a' z' e2', fmt_fp_up_body (big, a, z, e2) = Some (b', a', z', e2') ->
  a - 1 <= a' <= a /\ e2' = e2 - Z.min 29 e2.
Proof.
  intros big a z e2 b' a' z' e2' H. unfold fmt_fp_up_body in H.
  destruct (fmt_fp_up_inner (Z.min 29 e2) BIG_FUEL a (big, z - 1, 0)) as [[[b1 d1] c1]|]; [|discriminate H].
  destruct (negb (c1 =? 0)).
  - destruct (fmt_fp_strip BIG_FUEL (zupd b1 (a - 1) c1) (a - 1) z) as [z1|]; [|discriminate H]. inversion H; subst. lia.
  - destruct (fmt_fp_strip BIG_FUEL b1 a z) as [z1|]; [|discriminate H]. inversion H; subst. lia.
Qed.

Definition UPIK (K z0 : Z) (s : list Z * Z * Z * Z) : Prop :=
  UPI z0 s /\ (let '(_, a, _, e2) := s in 122 - a + upm e2 <= K).

Lemma up_spec_K : forall K z0 s, z0 <= 126 -> UPIK K z0 s ->
  exists s', fmt_fp_up UP_FUEL s = Some s' /\ UPIK K z0 s' /\ (let '(_, _, _, e2) := s' in e2 = 0).
Proof.
  intros K z0 s HZ0 HI. rewrite fmt_fp_up_eq.
  destruct (owloop_total (fun s : list Z * Z * Z * Z => let '(_, _, _, e2) := s in 0 <? e2) fmt_fp_up_body (UPIK K z0)
             (fun s => let '(_, _, _, e2) := s in upm e2)) with (fuel := UP_FUEL) (s := s) as [s' (E & HI' & C)].
  - intros [[[big a] z] e2] [HI1 HK] C1. apply Z.ltb_lt in C1.
    destruct (up_body_spec z0 big a z e2 HZ0 HI1 C1) as [s' (E & HI2 & He)].
    exists s'. split; [exact E|]. destruct s' as [[[b' a'] z'] e2'].
    destruct (up_body_a _ _ _ _ _ _ _ _ E) as [Ha' _].
    pose proof (upm_pos e2 C1) as UP1. pose proof (upm_step e2 C1) as UPS. subst e2'.
    split; [split; [exact HI2|]; rewrite UPS; lia|]. rewrite UPS. lia.
  - exact HI.
  - destruct s as [[[big a] z] e2]. destruct HI as [(_ & _ & _ & _ & _ & RA & E2 & _) _]. unfold upm in *. unfold UP_FUEL. change (Z.of_nat 40) with 40.
    assert ((e2 + 28) / 29 <= 37) by (apply Z.div_le_upper_bound; lia). lia.
  - exists s'. split; [exact E|]. split; [exact HI'|]. destruct s' as [[[? ?] ?] e2']. apply Z.ltb_ge in C.
    destruct HI' as [(_ & _ & _ & _ & _ & _ & E2 & _) _]. lia.
Qed.





Lemma f128_of_d_shape_exp : forall d, d_exp d <> 2047 -> ~ (d_exp d = 0 /\ d_frac d = 0) ->
  exists E0 K0, f128_of_d d = f128_pack (d_sign d) E0 (K0 * 2^60) /\ 15309 <= E0 <= 17406 /\ 0 <= K0 < 2^52 /\ E0 <= d_exp d + 15360.
Proof.
  intros d. pose proof (d_fields d) as (Hs & He & Hf & Hd).
  rewrite f128_of_d_mod. rewrite Hd.
  set (sd := d_sign d) in *. set (Ed := d_exp d) in *. set (Td := d_frac d) in *. clearbody sd Ed Td.
  intros HE HNZ. destruct (Z.eq_dec Ed 0) as [E0|E0].
  - subst Ed. assert (Tpos : 0 < Td) by lia.
    destruct (Z.log2_spec Td Tpos) as [L1 L2]. rewrite <- Z.add_1_r in L2. set (L := Z.log2 Td) in *.
    assert (HL : 0 <= L <= 51). { split; [apply Z.log2_nonneg|]. enough (L < 52) by lia. apply Z.log2_lt_pow2; lia. }
    exists (15309 + L), (Td * 2^(52 - L) - 2^52).
    replace (sd * 2 ^ 63 + 0 * 2 ^ 52 + Td) with (sd * 2^63 + Td) by lia.
    rewrite (f128_of_d_subnormal sd Td L) by lia.
    assert (E1 : 2^(112 - L) = 2^(52 - L) * 2^60) by (rewrite pow2_mul by lia; f_equal; lia).
    assert (E2 : 2^L * 2^(52 - L) = 2^52) by (rewrite pow2_mul by lia; f_equal; lia).
    assert (E3 : 2^(L+1) * 2^(52 - L) = 2^53) by (rewrite pow2_mul by lia; f_equal; lia).
    pose proof (pow2_pos' (52 - L) ltac:(lia)).
    split; [f_equal; rewrite E1; lia|]. split; [lia|]. split; [nia| lia].
  - exists (Ed + 15360), Td. rewrite f128_of_d_normal by lia. split; [reflexivity|]. lia.
Qed.

Lemma prologue_e0_bound : forall d fr e0, dfin d -> ~ (d_exp d = 0 /\ d_frac d = 0) ->
  frexpl FREXPL_FUEL (strip_sign (f128_of_d d)) 0 = Some (fr, e0) -> e0 <= d_exp d - 1022.
Proof.
  intros d fr e0 Hfin HNZ HF.
  destruct (f128_of_d_shape_exp d Hfin HNZ) as [E1 [K0 (EQ & HE1 & HK0 & HB)]].
  pose proof (d_fields d) as (Hs & _).
  rewrite EQ in HF. unfold strip_sign in HF. rewrite strip_sign_pack in HF by (constructor; lia).
  destruct (prologue_nonzero E1 K0 HE1 HK0) as (_ & C2 & _). cbv zeta in C2. rewrite C2 in HF. injection HF as _ <-. lia.
Qed.






Definition POSTF (r0 : Z) (big : list Z) (a z : Z) : Prop :=
  W9 big /\ zlength big = 128 /\ 0 <= a <= z /\ z <= 127 /\ znth big a <> 0 /\ zeros_below big a /\
  ((r0 = 0 /\ znth big 0 < 2^29 /\ z <= 6) \/ (r0 = 122 /\ 118 <= a <= 122 /\ a < z /\ zeros_from big z)).


Definition dflt (d : Z) : Prop := dfin d /\ d_exp d < 1151.

Theorem fmt_loops_f : forall d, dflt d ->
  let y1 := strip_sign (f128_of_d d) in
  exists (nz : bool) fr e0 y2,
    1 < fpclassifyl y1 /\ frexpl FREXPL_FUEL y1 0 = Some (fr, e0) /\ f128_mul fr (f128_of_i32 2) = y2 /\
    negb (f128_le y2 F128_ZERO =? 0) = nz /\
    let e1 := if nz then e0 - 1 else e0 in
    let y := if nz then f128_mul y2 (f128_of_d D_0x1p28) else y2 in
    let e2 := if nz then e1 - 28 else e1 in
    let r0 := if e2 <? 0 then 0 else 122 in
    -1102 <= e2 <= 99 /\
    exists big z, fmt_fp_dig DIG_FUEL (zrepeat 0 128, r0, y) = Some (big, z, f128_pack 0 0 0) /\ r0 + 1 <= z <= r0 + 4 /\
      W9 big /\ zlength big = 128 /\ (forall i, ~ (r0 <= i < z) -> znth big i = 0) /\
      (nz = true -> 2^28 <= znth big r0 < 2^29) /\
      (nz = false -> e2 = 0 /\ z = 123 /\ big = zrepeat 0 128) /\
      exists s1, fmt_fp_up UP_FUEL (big, r0, z, e2) = Some s1 /\
        (e2 <= 0 -> s1 = (big, r0, z, e2)) /\ (nz = true -> e2 < 0 -> DNF 6 s1) /\
        (0 <= e2 -> exists b1 a1 z1, s1 = (b1, a1, z1, 0)) /\
        exists big2 a2 z2, fmt_fp_dn DN_FUEL 6 CHR_f r0 s1 = Some (big2, a2, z2, 0) /\
          (nz = true -> POSTF r0 big2 a2 z2) /\ (nz = false -> big2 = zrepeat 0 128 /\ a2 = 122 /\ z2 = 123).
Proof.
  intros d [Hfin Hexp].
  destruct (prologue_ok_finite d Hfin) as [nz [fr [e0 [N0 (C1 & C2 & C3 & C4 & C5 & DIG)]]]].
  cbv zeta in C3, C4, C5. cbv zeta.
  exists nz, fr, e0, (f128_mul fr (f128_of_i32 2)).
  split; [exact C1|]. split; [exact C2|]. split; [reflexivity|]. split; [exact C3|].
  destruct nz.
  -
    destruct (C5 eq_refl) as (He0 & HN0 & EY). rewrite EY.
    assert (HNZ : ~ (d_exp d = 0 /\ d_frac d = 0)).
    { intros [E0 F0]. destruct (f128_of_d_shape d) as (_ & SHZ & _). pose proof (d_fields d) as (Hs & _).
      unfold strip_sign in C2. rewrite (SHZ E0 F0) in C2. rewrite strip_sign_pack in C2 by (constructor; lia).
      destruct prologue_zero as (_ & Z2 & Z3 & Z4). rewrite Z2 in C2. injection C2 as <- <-. rewrite Z3, Z4 in C3. discriminate C3. }
    pose proof (prologue_e0_bound d fr e0 Hfin HNZ C2) as HB.
    set (e2 := e0 - 1 - 28).
    assert (He2 : -1102 <= e2 <= 99) by (subst e2; lia).
    split; [exact He2|].
    set (r0 := if e2 <? 0 then 0 else 122).
    assert (Hr0 : (e2 < 0 /\ r0 = 0) \/ (0 <= e2 /\ r0 = 122)). { subst r0. destruct (Z.ltb_spec e2 0); lia. }
    destruct (DIG DIG_FUEL r0 (zrepeat 0 128)) as [big [z (E & HL & Hz & _ & W0 & Ws & Oth)]].
    { unfold DIG_FUEL. lia. } { lia. } { rewrite zlength_zrepeat; lia. }
    rewrite E. exists big, z. split; [reflexivity|]. split; [exact Hz|].
    assert (WB : W9 big). { intros i. destruct (Z.lt_ge_cases i r0); [|destruct (Z.lt_ge_cases i z)].
      - rewrite Oth by lia. rewrite znth_zrepeat. unfold NB. destruct (_ && _); lia.
      - unfold NB. apply Ws. lia.
      - rewrite Oth by lia. rewrite znth_zrepeat. unfold NB. destruct (_ && _); lia. }
    assert (LB : zlength big = 128). { unfold zlength. rewrite HL. pose proof (zlength_zrepeat 0 128). unfold zlength in H. lia. }
    assert (ZO : forall i, ~ (r0 <= i < z) -> znth big i = 0). { intros i Hi. rewrite Oth by lia. rewrite znth_zrepeat. destruct (_ && _); reflexivity. }
    destruct (W0 eq_refl) as [W0a W0b].
    split; [exact WB|]. split; [exact LB|]. split; [exact ZO|]. split; [intros _; exact W0b|]. split; [intros X; discriminate X|].
    destruct Hr0 as [[Hneg ->]|[Hnn ->]].
    +
      exists (big, 0, z, e2). rewrite fmt_fp_up_eq. unfold UP_FUEL. cbn [owloop].
      replace (0 <? e2) with false by (symmetry; apply Z.ltb_ge; lia).
      split; [reflexivity|]. split; [intros _; reflexivity|].
      assert (HD : DNF 6 (big, 0, z, e2)).
      { unfold DNF. split; [exact WB|]. split; [exact LB|]. split; [lia|]. split; [lia|]. split; [lia|].
        split; [intros k Hk; apply ZO; lia|]. split; lia. }
      split; [intros _ _; exact HD|]. split; [intros X; lia|].
      destruct (dn_spec_f 6 (big, 0, z, e2) ltac:(lia) ltac:(rewrite needf_6; lia) HD) as [[[[big2 a2] z2] e2'] (E2 & HI2 & He2')]. subst e2'.
      rewrite E2. exists big2, a2, z2. split; [reflexivity|]. split; [| intros X; discriminate X]. intros _.
      rewrite needf_6 in HI2. destruct HI2 as (W2 & L2 & AZ2 & ZN2 & NZ2 & ZB2 & _ & B02). unfold POSTF.
      split; [exact W2|]. split; [exact L2|]. split; [exact AZ2|]. split; [lia|].
      split; [exact NZ2|]. split; [exact ZB2|]. left. split; [reflexivity|]. split; [exact B02| exact ZN2].
    +
      assert (HU : UPIK 4 z (big, 122, z, e2)).
      { unfold UPIK, UPI. split.
        - split; [exact WB|]. split; [exact LB|]. split; [lia|]. split; [lia|]. split; [lia|].
          split. { unfold upm. assert ((e2 + 28) / 29 <= 35) by dlia. lia. }
          split; [lia|]. split; [lia|]. split; [intros k Hk; apply ZO; lia| intros k Hk; apply ZO; lia].
        - unfold upm. assert ((e2 + 28) / 29 <= 4) by dlia. lia. }
      destruct (up_spec_K 4 z (big, 122, z, e2) ltac:(lia) HU) as [[[[big1 a1] z1] e21] (E1 & [HI1 HK1] & He21)]. subst e21.
      rewrite E1. exists (big1, a1, z1, 0). split; [reflexivity|]. split.
      { intros Hle. assert (e2 = 0) by lia. rewrite fmt_fp_up_eq in E1. unfold UP_FUEL in E1. cbn [owloop] in E1.
        replace (0 <? e2) with false in E1 by (symmetry; apply Z.ltb_ge; lia). inversion E1; subst. reflexivity. }
      split; [intros _ X; lia|]. split; [intros _; eexists _, _, _; reflexivity|].
      rewrite fmt_fp_dn_eq. unfold DN_FUEL. cbn [owloop]. change (0 <? 0) with false. cbv iota.
      exists big1, a1, z1. split; [reflexivity|]. split; [| intros X; discriminate X]. intros _.
      destruct HI1 as (W1 & L1 & AZ1 & ZZ1 & AR1 & RA1 & _ & NZ1 & ZB1 & ZF1). unfold POSTF.
      split; [exact W1|]. split; [exact L1|]. split; [lia|]. split; [lia|]. split; [exact NZ1|]. split; [exact ZB1|].
      right. split; [reflexivity|]. split; [unfold upm in HK1; change ((0 + 28) / 29) with 0 in HK1; lia|]. split; [lia| exact ZF1].
  -
    destruct (C4 eq_refl) as [-> EY2]. rewrite EY2.
    change (0 <? 0) with false. cbv iota. change (0 - 28 <? 0) with true. cbv iota.
    split; [lia|].
    rewrite (dig_zero DIG_FUEL (zrepeat 0 128) 122) by (try rewrite zlength_zrepeat; unfold DIG_FUEL; lia).
    replace (zupd (zrepeat 0 128) 122 0) with (zrepeat 0 128).
    2:{ symmetry. etransitivity; [| apply (zupd_same (zrepeat 0 128) 122)]. rewrite znth_zrepeat. reflexivity. }
    exists (zrepeat 0 128), 123. split; [reflexivity|]. split; [lia|]. split; [apply W9_zrepeat|]. split; [apply zlength_zrepeat; lia|].
    split; [intros i _; rewrite znth_zrepeat; destruct (_ && _); reflexivity|]. split; [intros X; discriminate X|]. split; [intros _; repeat split; reflexivity|].
    exists (zrepeat 0 128, 122, 123, 0). rewrite fmt_fp_up_eq. unfold UP_FUEL. cbn [owloop]. change (0 <? 0) with false. cbv iota.
    split; [reflexivity|]. split; [intros _; reflexivity|]. split; [intros X; discriminate X|].
    split; [intros _; eexists _, _, _; reflexivity|].
    rewrite fmt_fp_dn_eq. unfold DN_FUEL. cbn [owloop]. change (0 <? 0) with false. cbv iota.
    exists (zrepeat 0 128), 122, 123. split; [reflexivity|]. split; [intros X; discriminate X|]. intros _. repeat split; reflexivity.
Qed.




From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.Spec Require Import FmtFpTail.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Notation "'let?' x ':=' e 'in' k" :=
  (match e with Some x => k | None => None end)
  (at level 200, x pattern, e at level 100, k at level 200, only parsing).


Definition TSF (r0 : Z) (big : list Z) (a z e : Z) : Prop :=
  W9 big /\ zlength big = 128 /\ 0 <= a <= 127 /\ 0 <= z <= 127 /\
  (r0 = 0 \/ (r0 = 122 /\ 117 <= a)) /\ -2000 <= e <= 2000.

Lemma strip_total : forall big a z, 0 <= z -> z - a <= 129 ->
  exists z', fmt_fp_strip BIG_FUEL big a z = Some z' /\ z' <= z /\ (z <= a -> z' = z) /\ (a <= z -> a <= z').
Proof.
  intros big a z Hz0 Hz. rewrite fmt_fp_strip_eq.
  destruct (wloop_total (fun z0 : Z => (a <? z0) && (znth big (z0 - 1) =? 0)) fmt_fp_strip_body
             (fun z0 => z0 <= z /\ (z <= a -> z0 = z) /\ (a <= z -> a <= z0)) (fun z0 => Z.max 0 (z0 - a)))
    with (fuel := BIG_FUEL) (s := z) as [z' (E & HI & _)].
  - intros z0 (H1 & H2 & H3) C. apply andb_true_iff in C. destruct C as [C _]. apply Z.ltb_lt in C.
    unfold fmt_fp_strip_body. split; [|lia]. split; [lia|]. split; [intros; lia| intros; lia].
  - split; [lia|]. split; intros; lia.
  - unfold BIG_FUEL. change (Z.of_nat 130) with 130. lia.
  - exists z'. split; [exact E| exact HI].
Qed.

Lemma carry_none : forall big d a, znth big d <= 999999999 -> fmt_fp_carry BIG_FUEL (big, d, a) = Some (big, d, a).
Proof.
  intros big d a H. unfold BIG_FUEL. cbn [fmt_fp_carry].
  replace (999999999 <? znth big d) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma ffp_e_total : forall r0 big a z, W9 big -> (r0 = 0 \/ r0 = 122) -> 0 <= a <= 127 ->
  exists e, ffp_e big a r0 z = Some e /\ -2000 <= e <= 2000.
Proof.
  intros r0 big a z WB Hr Ha. unfold ffp_e. destruct (a <? z).
  - destruct (cnt_spec (znth big a) (9 * (r0 - a)) (WB a)) as [k (E & Hk & _)]. rewrite E.
    eexists. split; [reflexivity|]. lia.
  - exists 0. split; [reflexivity| lia].
Qed.

Lemma R_total_f : forall prefix pl r0 big a z e, POSTF r0 big a z -> -2000 <= e <= 2000 ->
  exists bigR aR zR eR, ffp_R CHR_f 6 prefix pl big a r0 z e 6 = Some (bigR, aR, zR, eR) /\ TSF r0 bigR aR zR eR /\ 0 <= aR.
Proof.
  intros prefix pl r0 big a z e (WB & LB & AZ & Z7 & NZ & ZB & R) He.
  assert (HR : r0 = 0 \/ r0 = 122) by (destruct R as [(-> & _)|(-> & _)]; lia).
  assert (HA : r0 = 0 \/ (r0 = 122 /\ 118 <= a)) by (destruct R as [(-> & _)|(-> & ? & _)]; [left; reflexivity| right; lia]).
  unfold ffp_R.
  destruct (Z.ltb_spec 6 (9 * (z - r0 - 1))) as [JL|JG].
  2:{ eexists _, _, _, _. split; [reflexivity|]. split; [|lia]. unfold TSF. split; [exact WB|]. split; [exact LB|]. split; [lia|]. split; [lia|].
      split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; lia]| exact He]. }
  change LDBL_MAX_EXP with 16384. change (Z.quot (6 + 9 * 16384) 9 - 16384) with 0. change (Z.rem (6 + 9 * 16384) 9) with 6.
  rewrite (powi_spec 6) by lia. change (10 ^ (9 - 6)) with 1000. cbv zeta.
  replace (r0 + 1 + 0) with (r0 + 1) by lia.
  set (d := r0 + 1). assert (Hd : 1 <= d <= 123) by (subst d; lia).
  set (x := znth big d mod 1000).
  assert (Hx : 0 <= x <= znth big d /\ 0 <= x < 1000).
  { subst x. pose proof (WB d). pose proof (Z.mod_pos_bound (znth big d) 1000 ltac:(lia)). split; [|lia]. split; [lia|]. apply Z.mod_le; lia. }
  assert (TS0 : forall zz, 0 <= zz <= 127 -> TSF r0 big a zz e).
  { intros zz Hzz. unfold TSF. split; [exact WB|]. split; [exact LB|]. split; [lia|]. split; [lia|].
    split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; lia]| exact He]. }
  assert (ZZ : 0 <= (if d + 1 <? z then d + 1 else z) <= 127) by (destruct (d + 1 <? z); lia).
  destruct (negb (x =? 0) || negb (d + 1 =? z)).
  2:{ eexists _, _, _, _. split; [reflexivity|]. split; [apply TS0; exact ZZ| lia]. }

  set (big1 := zupd big d (znth big d - x)).
  assert (W1 : W9 big1). { subst big1. apply W9_zupd; [exact WB|]. pose proof (WB d). lia. }
  assert (L1 : zlength big1 = 128) by (subst big1; rewrite zlength_zupd; exact LB).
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
    | None => None end = Some (bigR, aR, zR, eR) /\ TSF r0 bigR aR zR eR /\ 0 <= aR).
  { intros cmp. destruct cmp.
  2:{ eexists _, _, _, _. split; [reflexivity|]. split; [| lia]. unfold TSF. split; [exact W1|]. split; [exact L1|]. split; [lia|]. split; [exact ZZ|].
        split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; lia]| exact He]. }
    assert (V1 : znth big1 d = znth big d - x) by (subst big1; apply znth_zupd_eq; rewrite LB; lia).
    assert (M1 : (znth big d - x) mod 1000 = 0).
    { subst x. rewrite Zminus_mod, Zmod_mod, Z.sub_diag. reflexivity. }
    assert (V1b : 0 <= znth big1 d <= NB - 1000).
    { rewrite V1. pose proof (WB d) as Wd. unfold NB in *. split; [lia|]. clear - M1 Wd Hx. dlia. }
    rewrite (u32_id (znth big1 d + 1000)) by (unfold NB in V1b; lia).
    set (big2 := zupd big1 d (znth big1 d + 1000)).
    assert (L2 : zlength big2 = 128) by (subst big2; rewrite zlength_zupd; exact L1).
    assert (V2 : znth big2 d = znth big1 d + 1000) by (subst big2; apply znth_zupd_eq; rewrite L1; lia).
    assert (O2 : forall i, i <> d -> 0 <= znth big2 i < NB). { intros i Hi. subst big2. rewrite znth_zupd_neq by lia. apply W1. }
    destruct (Z_le_gt_dec a d) as [AD|AD].
    -
      destruct (carry_spec big2 d a L2 ltac:(lia) ltac:(lia) O2 ltac:(rewrite V2; lia)) as [big3 [d3 [a3 (E3 & L3 & W3 & A3 & A3r & D3 & _)]]].
      { intros A0. subst a. split; [lia|]. destruct R as [(_ & B0 & _)|(-> & ? & _)]; [|lia].
        subst big2. rewrite znth_zupd_neq by lia. subst big1. rewrite znth_zupd_neq by lia. unfold NB. lia. }
      rewrite E3.
      destruct (cnt_spec (znth big3 a3) (9 * (r0 - a3)) (W3 a3)) as [k (E4 & Hk & _)]. rewrite E4.
      eexists _, _, _, _. split; [reflexivity|]. split; [| exact A3].
      unfold TSF. split; [exact W3|]. split; [exact L3|]. split; [lia|]. split; [destruct (d3 + 1 <? z); lia|].
      split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; lia]| lia].
    -
      assert (BD0 : znth big d = 0) by (apply ZB; lia).
      assert (X0 : x = 0) by (subst x; rewrite BD0; reflexivity).
      rewrite carry_none by (rewrite V2, V1, BD0, X0; lia).
      assert (W2 : W9 big2). { intros i. destruct (Z.eq_dec i d) as [->|NE]; [rewrite V2; unfold NB in *; lia| apply O2; exact NE]. }
      destruct (cnt_spec (znth big2 a) (9 * (r0 - a)) (W2 a)) as [k (E4 & Hk & _)]. rewrite E4.
      eexists _, _, _, _. split; [reflexivity|]. split; [| lia].
      unfold TSF. split; [exact W2|]. split; [exact L2|]. split; [lia|]. split; [exact ZZ|].
      split; [destruct HA as [->|[-> ?]]; [left; reflexivity| right; lia]| lia]. }
  fold big1.
  destruct (negb (pl =? 0) && (znth PREFIX_STR prefix =? CHR_minus)); cbv beta iota;
  match goal with |- context [negb (f128_le ?A ?B =? 0)] => exact (FIN (negb (f128_le A B =? 0))) end.
Qed.


Lemma emit_f_total : forall o big a r0 z, W9 big -> 0 <= a -> 0 <= r0 <= 127 -> 0 <= z <= 128 ->
  exists txt, fmt_fp_emit_f o big a r0 z 6 0 = Some (o ++ txt) /\
    zlength txt <= 9 * (r0 - (if r0 <? a then r0 else a) + 1) + 7.
Proof.
  intros o big a r0 z WB Ha Hr0 Hz. unfold fmt_fp_emit_f.
  set (a0 := if r0 <? a then r0 else a).
  assert (A0 : 0 <= a0 <= r0) by (subst a0; destruct (Z.ltb_spec r0 a); lia).
  clearbody a0.
  destruct (W9_DIGk big a0 WB) as [k0 (D0 & Hk0)].
  destruct (fint_spec big a0 r0 o k0 WB A0 ltac:(lia) D0 Hk0) as [t1 (E1 & F1 & L1)]. rewrite E1.
  change (negb (6 =? 0) || negb (Z.land 0 ALT_FORM =? 0)) with true. cbv iota.
  destruct (ffrac_spec big z (r0 + 1) 6 (out (o ++ t1) [CHR_dot]) WB ltac:(lia) ltac:(lia)) as [d' [p' [t3 (E3 & F3 & L3 & P3)]]].
  rewrite E3. rewrite pad_exact by lia.
  exists (t1 ++ [CHR_dot] ++ t3 ++ zrepeat CHR_0 (p' + 9 - 9)). unfold out. split; [rewrite <- !app_assoc; reflexivity|].
  rewrite !zlength_app, zlength_zrepeat', L1, L3. unfold zlength at 1. cbn [length]. lia.
Qed.


Lemma H_total_f : forall o prefix pl r0 big a z e, TSF r0 big a z e -> 0 <= pl <= 1 ->
  exists txt ret, ffp_H o 0 0 CHR_f 6 prefix pl big a r0 z e = Some (o ++ zsub PREFIX_STR prefix pl ++ txt, ret) /\
    zlength txt <= 61 /\ 0 <= ret <= 2100.
Proof.
  intros o prefix pl r0 big a z e (WB & LB & Ha & Hz & HR & He) Hpl. unfold ffp_H.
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
  destruct (emit_f_total (out o (zsub PREFIX_STR prefix pl)) big a r0 z' WB ltac:(lia) ltac:(destruct HR as [->|[-> _]]; lia) Z4) as [txt (EE & LL)].
  exists txt, (Z.max 0 (pl + l)).
  rewrite !PAD. change (Z.lor 102 32 =? 102) with true. cbv iota. rewrite EE. rewrite PAD.
  unfold out. rewrite <- app_assoc. split; [reflexivity|]. split; [| lia].
  destruct HR as [->|[-> A117]].
  - replace (0 <? a) with (negb (a =? 0)) in LL by (destruct (Z.eqb_spec a 0); [subst; reflexivity| symmetry; apply Z.ltb_lt; lia]).
    destruct (a =? 0); cbn [negb] in LL; lia.
  - destruct (Z.ltb_spec 122 a); lia.
Qed.





Lemma ffp_sign_0 : forall y, ffp_sign y 0 = if negb (signbitl y =? 0) then (Z.lxor y F128_SIGNBIT, 0, 1) else (y, 1, 0).
Proof. intros. reflexivity. Qed.

Lemma zlength_zsub_le : forall l i n, 0 <= n -> zlength (zsub l i n) <= n.
Proof.
  intros l i n Hn. unfold zsub, zlength. rewrite length_firstn. lia.
Qed.

Theorem fmt_fp_f_total : forall d, dflt d ->
  exists txt ret, fmt_fp [] (f128_of_d d) 0 (-1) 0 CHR_f = Some (txt, ret) /\ zlength txt <= 62 /\ 0 <= ret <= 2100.
Proof.
  intros d Hd.
  destruct (fmt_loops_f d Hd) as [nz [fr [e0 [y2 (C1 & C2 & C3 & C4 & REST)]]]].
  cbv zeta in REST. destruct REST as (He2 & [big [z (ED & Hz & WB & LB & ZO & W0 & ZC & [s1 (EU & HS1 & DS1 & ZS1 & [big2 [a2 [z2 (EDN & PN & PZ)]]])])]]).
  rewrite fmt_fp_split, ffp_sign_0.
  set (sb := negb (signbitl (f128_of_d d) =? 0)).
  assert (Y1 : forall prefix pl, (prefix = 0 /\ pl = 1) \/ (prefix = 1 /\ pl = 0) ->
     exists txt ret, ffp_C [] 0 0 CHR_f (strip_sign (f128_of_d d)) (-1) prefix pl = Some (zsub PREFIX_STR prefix pl ++ txt, ret) /\
       zlength txt <= 61 /\ 0 <= ret <= 2100).
  2:{ assert (SS : strip_sign (f128_of_d d) = if sb then Z.lxor (f128_of_d d) F128_SIGNBIT else f128_of_d d) by reflexivity.
      destruct sb.
      - destruct (Y1 0 1 ltac:(left; split; reflexivity)) as [txt [ret (E & L & B)]].
        rewrite <- SS. replace (fpclassifyl _ <=? 1) with false by (symmetry; apply Z.leb_gt; lia).
        rewrite E. eexists _, _. split; [reflexivity|]. split; [| exact B].
        rewrite zlength_app. pose proof (zlength_zsub_le PREFIX_STR 0 1 ltac:(lia)). lia.
      - destruct (Y1 1 0 ltac:(right; split; reflexivity)) as [txt [ret (E & L & B)]].
        rewrite <- SS. replace (fpclassifyl _ <=? 1) with false by (symmetry; apply Z.leb_gt; lia).
        rewrite E. eexists _, _. split; [reflexivity|]. split; [| exact B].
        rewrite zlength_app. pose proof (zlength_zsub_le PREFIX_STR 1 0 ltac:(lia)). lia. }
  intros prefix pl PP. assert (Hpl : 0 <= pl <= 1) by lia.
  unfold ffp_C. rewrite C2. cbv zeta. rewrite C3. unfold ffp_C2. rewrite C4.
  change (-1 <? 0) with true. cbv iota.
  destruct nz.
  -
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
    destruct (ffp_e_total r0 big2 a2 z2 W2 HR0 ltac:(lia)) as [e (Ee & Heb)]. rewrite Ee.
    change (ffp_j CHR_f 6 e) with (6 - 0 * e - 0). replace (6 - 0 * e - 0) with 6 by lia.
    destruct (R_total_f prefix pl r0 big2 a2 z2 e PO Heb) as [bigR [aR [zR [eR (ER & TSR & _)]]]].
    cbv zeta. rewrite ER.
    destruct (H_total_f [] prefix pl r0 bigR aR zR eR TSR Hpl) as [txt [ret (EH & L & B)]].
    rewrite EH. exists txt, ret. split; [reflexivity|]. split; [exact L| exact B].
  -
    destruct (ZC eq_refl) as (E2 & Ez & Ebig). cbv iota in ED. cbv iota.
    rewrite E2 in *. change (0 <? 0) with false in *. cbv iota in ED. cbv iota.
    unfold ffp_D. change (128 - 5 - 1) with 122. change (0 <? 0) with false. cbv iota.
    rewrite ED. unfold ffp_E. rewrite EU. rewrite (HS1 ltac:(lia)). unfold ffp_F.
    rewrite (HS1 ltac:(lia)) in EDN. rewrite EDN.
    destruct (PZ eq_refl) as (-> & -> & ->).
    assert (G0 : ffp_G [] 0 0 CHR_f 6 0 1 (zrepeat 0 128) 122 122 123 = Some ([45; 48; 46; 48; 48; 48; 48; 48; 48], 9)) by (vm_compute; reflexivity).
    assert (G1 : ffp_G [] 0 0 CHR_f 6 1 0 (zrepeat 0 128) 122 122 123 = Some ([48; 46; 48; 48; 48; 48; 48; 48], 8)) by (vm_compute; reflexivity).
    destruct PP as [[-> ->]|[-> ->]].
    + rewrite G0. exists [48; 46; 48; 48; 48; 48; 48; 48], 9. split; [reflexivity|]. split; [vm_compute; discriminate| lia].
    + rewrite G1. exists [48; 46; 48; 48; 48; 48; 48; 48], 8. split; [reflexivity|]. split; [vm_compute; discriminate| lia].
Qed.
