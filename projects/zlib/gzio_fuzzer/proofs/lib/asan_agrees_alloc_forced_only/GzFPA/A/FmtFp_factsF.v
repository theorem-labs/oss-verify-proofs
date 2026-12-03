(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: made from projects/cjson/cjson_read_fuzzer/proofs/lib/Spec/FmtFpDig.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67; 83 of its 90 lines of code are new or changed and 712 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: made from lib/asan_halts_any_exit/GzFP/P/FmtFp_factsF.v of this fuzz target, with its module paths changed; 3 of its 92 lines of code are new or changed and 1 line of the source is left out. *)
From Stdlib Require Import ZArith Bool List Lia.
Import ListNotations.
Open Scope Z_scope.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.Spec Require Import Prelim SoftFloat FmtFp NumBase FmtFpProps SoftFloatProps FmtFpDig FmtFpRun FmtFpTail FmtFpF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFP.P Require Import FmtFp_split.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.A Require Import FmtFp_facts FmtFp_facts2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_agrees_alloc_forced_only.GzFPA.Lib Require Import ImageA.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Open Scope Z_scope.
Local Opaque zrepeat.

Lemma fmt_fp_dn_iter_eq : forall n p t r s, fmt_fp_dn_iter n p t r s = dn_iter n p t r s.
Proof. reflexivity. Qed.
Lemma ffp_sign_fst : forall y, fst (fst (ffp_sign y 0)) = strip_sign y.
Proof. intros y. unfold ffp_sign, strip_sign. destruct (negb (signbitl y =? 0)); reflexivity. Qed.

Definition fmt_f_facts (d : Z) : Prop :=
  let y := f128_of_d d in
  yn_fact y /\ yn_fact (Z.lxor y F128_SIGNBIT)
  /\ dig_words_fact y 0 /\ e2_range_fact y 0 /\ dn_phase_fact y 0 (-1) CHR_f
  /\ words_all_fact y 0 (-1) CHR_f /\ carry_fact y 0 (-1) CHR_f /\ azr_fact y 0 (-1) CHR_f
  /\ below_a_fact y 0 (-1) CHR_f.

Theorem fmt_f_facts_proof : forall d, dflt d -> fmt_f_facts d.
Proof.
  intros d Hd. pose proof Hd as [Hfin _].
  pose proof (yn_widened d Hfin) as [YN0 YN1].
  destruct (fmt_loops_f d Hd) as [nz [fr [e0 [y2 (C1 & C2 & C3 & C4 & REST)]]]].
  cbv zeta in REST. destruct REST as (He2 & [big [z (ED & Hz & WB & LB & ZO & W0 & ZC & [s1 (EU & HS1 & DS1 & ZS1 & [big2 [a2 [z2 (EDN & PN & PZ)]]])])]]).
  set (y := f128_of_d d) in *.
  set (e2 := if nz then e0 - 1 - 28 else e0) in *.
  replace (if nz then (if nz then e0 - 1 else e0) - 28 else if nz then e0 - 1 else e0) with e2 in * by (subst e2; destruct nz; reflexivity).
  set (yy := if nz then f128_mul y2 (f128_of_d D_0x1p28) else y2) in *.
  set (r0 := if e2 <? 0 then 0 else 122) in *.
  assert (PRE : forall y1 fr' e0', fst (fst (ffp_sign y 0)) = y1 -> frexpl FREXPL_FUEL y1 0 = Some (fr', e0') -> fr' = fr /\ e0' = e0).
  { intros y1 fr' e0' <- E. rewrite ffp_sign_fst, C2 in E. injection E as <- <-. split; reflexivity. }
  assert (YE : forall y' e2', (y' = (if negb (f128_le (f128_mul fr (f128_of_i32 2)) F128_ZERO =? 0) then f128_mul (f128_mul fr (f128_of_i32 2)) (f128_of_d D_0x1p28) else f128_mul fr (f128_of_i32 2))
            /\ e2' = (if negb (f128_le (f128_mul fr (f128_of_i32 2)) F128_ZERO =? 0) then e0 - 1 - 28 else e0)) -> y' = yy /\ e2' = e2).
  { intros y' e2' [-> ->]. rewrite C3, C4. split; reflexivity. }
  assert (RUN : forall p1 r0' bigD aD zD, run_to_dn y 0 (-1) CHR_f p1 r0' bigD aD zD -> p1 = 6 /\ r0' = r0 /\ bigD = big2 /\ aD = a2 /\ zD = z2).
  { intros p1 r0' bigD aD zD (y1 & fr' & e0' & y' & e2' & b' & z' & yf & s & e2f & S1 & S2 & S3 & S4 & S5 & S6 & S7 & S8).
    destruct (PRE _ _ _ S1 S2) as [-> ->]. destruct (YE _ _ S3) as [-> ->].
    change (-1 <? 0) with true in S4. cbv iota in S4. subst p1 r0'. fold r0 in S6, S7, S8.
    rewrite ED in S6. injection S6 as <- <- <-. rewrite EU in S7. injection S7 as <-. rewrite EDN in S8. injection S8 as <- <- <- _.
    repeat split; reflexivity. }
  unfold fmt_f_facts. cbv zeta. fold y.
  split; [exact YN0|]. split; [exact YN1|].
  split. {
    intros y1 fr' e0' y' e2' b' z' y'' S1 S2 S3 S4.
    destruct (PRE _ _ _ S1 S2) as [-> ->]. destruct (YE _ _ S3) as [-> ->]. fold r0 in S4 |- *.
    rewrite ED in S4. injection S4 as <- <- <-. lia. }
  split. {
    intros y1 fr' e0' S1 S2. destruct (PRE _ _ _ S1 S2) as [-> ->]. cbv zeta. rewrite C3, C4. fold e2. lia. }
  split. {
    intros y1 fr' e0' y' e2' b' z' y'' s S1 S2 S3 S4 S5.
    destruct (PRE _ _ _ S1 S2) as [-> ->]. destruct (YE _ _ S3) as [-> ->]. fold r0 in S4, S5 |- *.
    rewrite ED in S4. injection S4 as <- <- <-. rewrite EU in S5. injection S5 as <-.
    change (-1 <? 0) with true. cbv iota.
    intros n bigI aI zI e2I IT HeI. rewrite fmt_fp_dn_iter_eq in IT.
    destruct (Z.lt_ge_cases e2 0) as [NEG|NNEG].
    - destruct nz; [| destruct (ZC eq_refl) as [E0 _]; lia].
      pose proof (DS1 eq_refl NEG) as DI. rewrite (HS1 ltac:(lia)) in DI, IT.
      assert (R0 : r0 = 0) by (subst r0; replace (e2 <? 0) with true by (symmetry; apply Z.ltb_lt; lia); reflexivity).
      rewrite R0 in IT, DI.
      pose proof (dn_iter_DNF 6 n _ _ ltac:(lia) ltac:(rewrite needf_6; lia) ltac:(rewrite needf_6; exact DI) IT) as DF.
      rewrite needf_6 in DF. destruct DF as (_ & _ & AZ & ZN & NZ' & _).
      unfold dn_ok. split; [lia|]. intros _. exact NZ'.
    - destruct (ZS1 NNEG) as [b1 [a1 [z1 ES1]]]. rewrite ES1 in IT. destruct n as [|n].
      + cbn in IT. injection IT as <- <- <- <-. lia.
      + cbn [dn_iter] in IT. change (0 <? 0) with false in IT. discriminate IT. }
  split. {
    intros p1 r0' bigD aD zD R i. destruct (RUN _ _ _ _ _ R) as (-> & -> & -> & -> & ->).
    destruct nz.
    - destruct (PN eq_refl) as (W & _). unfold W9, NB in W. apply W.
    - destruct (PZ eq_refl) as (-> & _). rewrite znth_zrepeat. destruct (_ && _); lia. }
  split. {
    intros p1 r0' bigD aD zD R e prefix pl bigR aR zR eR Ee ER. destruct (RUN _ _ _ _ _ R) as (-> & -> & -> & -> & ->).
    change (ffp_j CHR_f 6 e) with (6 - 0 * e - 0) in ER. replace (6 - 0 * e - 0) with 6 in ER by lia.
    destruct nz.
    - pose proof (PN eq_refl) as PO. pose proof PO as (W2 & _ & AZ2 & Z72 & _ & _ & Rr).
      assert (HR0 : r0 = 0 \/ r0 = 122) by (destruct Rr as [(-> & _)|(-> & _)]; lia).
      destruct (ffp_e_total r0 big2 a2 z2 W2 HR0 ltac:(lia)) as [e' (Ee' & Heb)]. rewrite Ee' in Ee. injection Ee as ->.
      destruct (R_total_f prefix pl r0 big2 a2 z2 e PO Heb) as [bigR' [aR' [zR' [eR' (ER' & _ & A0)]]]].
      rewrite ER' in ER. injection ER as <- <- <- <-. exact A0.
    - destruct (PZ eq_refl) as (-> & -> & ->). destruct (ZC eq_refl) as (E20 & _ & _).
      assert (R0 : r0 = 122) by (subst r0; rewrite E20; reflexivity). rewrite R0 in *.
      unfold ffp_R in ER. change (6 <? 9 * (123 - 122 - 1)) with false in ER. cbv iota in ER.
      injection ER as <- <- <- <-. lia. }
  split. {
    intros p1 r0' bigD aD zD R e prefix pl bigR aR zR eR zS Ee ER ES Ht HzS. exfalso. apply Ht. reflexivity. }
  intros p1 r0' bigD aD zD R k Hk. destruct (RUN _ _ _ _ _ R) as (-> & -> & -> & -> & ->).
  destruct nz.
  - destruct (PN eq_refl) as (_ & _ & _ & _ & _ & ZB & _). apply ZB. lia.
  - destruct (PZ eq_refl) as (-> & _). rewrite znth_zrepeat. destruct (_ && _); lia.
Qed.
