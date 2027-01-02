(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs, library module names changed. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/example_flush_fuzzer/proofs/lib/asan_ubsan_agrees_alloc_forced_only/A/ZA_kit.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Tac ImageA RzCPS.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import StoreFast.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.A Require Import Layout Shadow RT_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ZA_kit () := "C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3rtsI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00I47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface3ARTC46Stdlib5Lists4List2InI47Corelib4Init9Datatypes4prod00K47Corelib4Init9Datatypes4prod01C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface7rt_liveI47Corelib4Init5Logic2eq00C56Stdlib6ZArith6BinInt1Z6moduloK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums1Z01I47Corelib4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leC56Stdlib6ZArith6BinInt1Z2ltC56Stdlib6ZArith6BinInt1Z3addC47Corelib4Init5Logic5proj2C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem5wr_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib6ImageA5asegsC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3accC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A8RT_iface;af_acc_liveC56Stdlib6ZArith6BinInt1Z7div_modC47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z3mulC56Stdlib6ZArith6BinInt1Z3divC56Stdlib6ZArith6BinInt1Z=mod_pos_boundC56Stdlib6ZArith6BinInt1Z=mod_neg_boundC56Stdlib5omega8PreOmega1Z;div_0_r_extC56Stdlib5omega8PreOmega1Z;mod_0_r_extK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes:comparison00C56Stdlib6ZArith6BinInt1Z7compareK47Corelib4Init9Datatypes4list02I46Stdlib9micromega:ZMicromega;ZArithProof00K46Stdlib9micromega:ZMicromega;ZArithProof03K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega:ZMicromega;ZArithProof01K47Corelib4Init9Datatypes4list01I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op201K47Corelib4Init9Datatypes4unit01K47Corelib4Init9Datatypes6option02K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega7EnvRing5PExpr03K46Stdlib9micromega7EnvRing5PExpr05K47Corelib7Numbers7BinNums8positive01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega=RingMicromega3Op205C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00K46Stdlib9micromega=RingMicromega5Psatz05K46Stdlib9micromega=RingMicromega5Psatz07C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow7acc_subC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow3SHBC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow4shadC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only3Lib3Mem8bytes_atC99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow2z8C46Stdlib9micromega9SatDivModCZ_mod_nonneg_nonnegC46Stdlib9micromega9SatDivModCZ_div_nonneg_nonnegI47Corelib4Init5Logic2ex00C99OSSVerify6Proofs4zlibCexample_dict_fuzzer3libMasan_agrees_alloc_forced_only1A6Shadow5sh_okC47Corelib4Init5Logic8eq_ind_rI47Corelib7Numbers7BinNums1N00C45stdpp9bitvector;definitions;bv_unsignedC45stdpp9bitvector;definitions5bv_eqC45stdpp9bitvector;definitions7bv_wrapI47Corelib4Init5Logic2or00C45stdpp9bitvector;definitions7Z_to_bvC45stdpp9bitvector;definitions@Z_to_bv_unsigned".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Local Notation mem := (word -> option byte).
Local Notation wz := (Z_to_bv 64).

Record art_xfacts (RT : rt_sig) : Prop := mkAXF {
  xf_live_pos : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> 0 < n;
  xf_live_nodup : forall Σ m l1 p n l2, ART RT Σ m -> rt_live RT Σ = l1 ++ (p, n) :: l2 -> ~ In p (map fst (l1 ++ l2));
  xf_live_hi : forall Σ m p n, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p + n <= K_LOW_SHADOW_lo \/ K_HIGH_SHADOW_hi <= p
}.

Lemma live_remove_cons : forall p e l, live_remove p (e :: l) = if fst e =? p then live_remove p l else e :: live_remove p l.
Proof. intros p e l. unfold live_remove. cbn. destruct (fst e =? p); cbn; reflexivity. Qed.

Lemma live_remove_id : forall p l, ~ In p (map fst l) -> live_remove p l = l.
Proof.
  induction l as [|[q k] l IH]; intros H; [reflexivity|]. rewrite live_remove_cons. cbn [fst] in *.
  destruct (Z.eqb_spec q p) as [E|E]; [exfalso; apply H; left; exact E|]. rewrite IH; [reflexivity|]. intros Hin. apply H. right. exact Hin.
Qed.

Lemma live_remove_mid : forall p n l1 l2, ~ In p (map fst (l1 ++ l2)) -> live_remove p (l1 ++ (p, n) :: l2) = l1 ++ l2.
Proof.
  intros p n l1 l2 H. induction l1 as [|[q k] l1 IH].
  - cbn [app] in *. rewrite live_remove_cons. cbn [fst]. rewrite Z.eqb_refl. apply live_remove_id. exact H.
  - cbn [app map fst] in *. rewrite live_remove_cons. cbn [fst]. destruct (Z.eqb_spec q p) as [E|E]; [exfalso; apply H; left; exact E|].
    rewrite IH; [reflexivity|]. intros Hin. apply H. right. exact Hin.
Qed.
Lemma live_remove_hd : forall p n l, ~ In p (map fst l) -> live_remove p ((p, n) :: l) = l.
Proof. intros p n l H. exact (live_remove_mid p n [] l H). Qed.

Lemma in_live_of : forall p n l a, In (p, n) l -> p <= a < p + n -> in_live l a.
Proof. intros p n l a Hin H. exists p, n. exact (conj Hin H). Qed.

Lemma outside_dec : forall (W : list ivl) x, outside W x \/ exists lo hi, In (lo, hi) W /\ lo <= x < hi.
Proof.
  induction W as [|[lo hi] W IH]; intros x; [left; exact I|]. cbn [outside].
  destruct (Z.le_gt_cases lo x); [destruct (Z.lt_ge_cases x hi)|].
  - right. exists lo, hi. split; [left; reflexivity| lia].
  - destruct (IH x) as [O|(lo' & hi' & Hin & R)]; [left; split; [lia| exact O]| right; exists lo', hi'; split; [right; exact Hin| exact R]].
  - destruct (IH x) as [O|(lo' & hi' & Hin & R)]; [left; split; [lia| exact O]| right; exists lo', hi'; split; [right; exact Hin| exact R]].
Qed.

Definition wclient (W : list ivl) (live : list (Z * Z)) (frames : list (Z * nat)) (sp : Z) : Prop :=
  forall lo hi x, In (lo, hi) W -> lo <= x < hi -> aclient live frames sp x.

Lemma wclient_cons : forall lo hi W live frames sp,
  (forall x, lo <= x < hi -> aclient live frames sp x) -> wclient W live frames sp -> wclient ((lo, hi) :: W) live frames sp.
Proof.
  intros lo hi W live frames sp H HW lo' hi' x [E|Hin] Hx; [injection E as <- <-; apply H; exact Hx| exact (HW lo' hi' x Hin Hx)].
Qed.
Lemma wclient_nil : forall live frames sp, wclient [] live frames sp.
Proof. intros live frames sp lo hi x []. Qed.

Section RT.
Variable RT : rt_sig.
Hypothesis AF : art_facts RT.

Lemma ART_of_munch : forall Σ (m m' : mem) W lo,
  ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo -> munch W m m' -> wmono asegs m m' ->
  wclient W (rt_live RT Σ) (rt_frames RT Σ) lo -> ART RT Σ m'.
Proof using AF.
  intros Σ m m' W lo HA LO MU WM WC. apply (af_frame RT AF Σ m m' lo HA LO); [| exact WM].
  intros a Ha. apply MU. destruct (outside_dec W (bv_unsigned a)) as [O|(lo' & hi' & Hin & R)]; [exact O|].
  exfalso. apply Ha. exact (WC lo' hi' _ Hin R).
Qed.

Lemma fs_size_nonneg : forall k, 0 <= fs_size k.
Proof. intros k. unfold fs_size. apply Z.shiftl_nonneg. lia. Qed.

Lemma aclient_low : forall Σ (m : mem) usp lo a, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  aclient (rt_live RT Σ) (rt_frames RT Σ) usp a -> usp <= a \/ a < lo.
Proof using AF.
  intros Σ m usp lo a ART0 LOW H. pose proof (af_sp0_range RT AF Σ m ART0) as SP0R. pose proof (af_sp0_win RT AF Σ m ART0) as SP0W.
  destruct H as [H|[H|[H|[H|H]]]].
  - left. lia.
  - right. destruct H as ((l & h & Hin & Hx) & _). unfold CLIENT_STATIC in Hin. cbn [In] in Hin.
    unfold SEGTOP_A, STACK_WIN, USTACK_TOP in *.
    destruct Hin as [E|[E|[E|[E|[]]]]]; injection E as <- <-; lia.
  - right. destruct H as (p & n & Hin & Hx). pose proof (af_live_range RT AF Σ m p n ART0 Hin) as (_ & H1 & _). lia.
  - right. destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (_ & H1 & _).
    pose proof (fs_size_nonneg k). lia.
  - right. destruct H as (f & k & Hin & Hx). pose proof (af_frames_range RT AF Σ m f k ART0 Hin) as (H0 & H1 & _).
    pose proof (fs_size_nonneg k). unfold shad, SHB in Hx. unfold STACK_WIN, SEGTOP_A, USTACK_TOP in *. Z.div_mod_to_equations. lia.
Qed.

Lemma aclient_low' : forall Σ (m : mem) live frames usp lo a, ART RT Σ m -> rt_sp0 RT Σ - STACK_WIN <= lo ->
  (forall e, In e live -> In e (rt_live RT Σ)) -> (forall e, In e frames -> In e (rt_frames RT Σ)) ->
  aclient live frames usp a -> usp <= a \/ a < lo.
Proof using AF.
  intros Σ m live frames usp lo a ART0 LOW HL HF H. apply (aclient_low Σ m usp lo a ART0 LOW).
  destruct H as [H|[H|[H|[H|H]]]].
  - left. exact H.
  - right; left. exact H.
  - right; right; left. destruct H as (p & n & Hin & Hp). exists p, n. split; [apply HL; exact Hin| exact Hp].
  - right; right; right; left. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
  - right; right; right; right. destruct H as (f & k & Hin & Hf). exists f, k. split; [apply HF; exact Hin| exact Hf].
Qed.

Lemma shz_live : forall Σ (m : mem) p n E, ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> bytes_at asegs m (shad E) [z8].
Proof using AF.
  ltac2:(KReplay.run1 (kr_t_ZA_kit ()) [] "p%1p%2p%3p%4p'2g0000p,2RTO1g001MS10g0020S11g002NS12Q12Q12Q12Q12Q12g0033S13O1O1S14O1S15O1O1O1O1O1g003XQ10Q11Q15O1S16O1S17O1pB1000g004:S18Q18Q18g004Xp,2RTf4f3O3g0065g006LQ18Q18O2g006lQ18Q18f3f2O4g007Lp,2RTf5O2O3g008mS19Q18g009GS1:f4g009gS1;Q15O1S1<O2g00:ES1=O3S1>Q1>g00:cS1?g00;>S1@f6f4O2g00;ZS1Af4g00<6S1Bf6f5O2S1CO2O2g00<Sg00<ng00>JS1Df8f7f6O4g00?iS1EQ1Df8f7f6O4S1Fg00ADp,2RTp,2AFf9f8f7f6f4f3O8O3Q1Fg00BiS1Gf6Q1<O2g00CJQ19Q18Q1<Q1=O3S1HO1S1IQ19Q18f7Q1Bg00CcS1JQ1<g00D@S1Kf7Q1<O2S1LO2Q1:f7Q1<O2O2O3pB1000g00D]S1Mf7Q1<O2Q1AQ1=Q1<O2S1NQ1?Q1@Q1=Q1:f8Q1<O2S1OO2Q1AQ1OQ1<O2O2pB1000g00EDS1Pf8Q1<O2Q1AQ1<Q1=O2S1QQ1?Q1AQ1<Q1:f9Q1<O2S1RO2Q1@Q1RQ1=O2O2pB1000g00EkS1Sf9Q1<O2Q1HQ19Q18Q1Kf:Q1<O2S1TQ1=O3pB1000g00FQS1Uf:Q1<O2Q1HQ19Q18Q1:f;Q1<O2f;O3pB1000Q1Kf;Q1<O2S1VQ18Q1:f<Q1<O2S1WQ18Q1Gf>Q1<O2Q1IQ19Q18f?Q1BQ1JQ1<Q1Kf?Q1<O2S1XO2Q1:f?Q1<O2O2O3pB1000Q1Mf?Q1<O2Q1NQ1?Q1@Q1=Q1:f@Q1<O2S1YO2Q1AQ1YQ1<O2O2pB1000Q1Pf@Q1<O2Q1QQ1?Q1AQ1<Q1:fAQ1<O2S1ZO2Q1@Q1ZQ1=O2O2pB1000Q1SfAQ1<O2Q1HQ19Q18Q1KfBQ1<O2S1[Q1=O3pB1000Q1UfBQ1<O2Q1HQ19Q18Q1:fCQ1<O2S1\fCO3pB1000Q1KfCQ1<O2S1]Q18Q1:fDQ1<O2S1^Q18Q1GfFQ1<O2Q1IQ19Q18fGQ1BQ1JQ1<Q1KfGQ1<O2S1_O2Q1:fGQ1<O2O2O3pB1000Q1MfGQ1<O2Q1NQ1?Q1@Q1=Q1:fHQ1<O2S1`O2Q1AQ1`Q1<O2O2pB1000Q1PfHQ1<O2Q1QQ1?Q1AQ1<Q1:fIQ1<O2S1aO2Q1@Q1aQ1=O2O2pB1000Q1SfIQ1<O2Q1HQ19Q18Q1KfJQ1<O2S1bQ1=O3pB1000Q1UfJQ1<O2Q1HQ19Q18Q1:fKQ1<O2S1cfKO3pB1000Q1KfKQ1<O2S1dQ18Q1:fLQ1<O2S1eQ18f5g00G7S1fg00GQg00H7Q1=Q1<O2O2Q1NeS1gO1S1hQ1?Q1@Q1=f0O2Q1Af0Q1<O2O2S1if=Q1gO1S1jQ1?Q1@Q1=f8O2S1kQ1Af8Q1<O2O2S1lfEQ1gO1S1mQ1?Q1@Q1=f@O2Q1Af@Q1<O2O2S1np-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q18g00HXS1og00I8S1pg00IdS1qg00JPS1rQ18g00K9S1sQ18g00KbQ18g00LCQ13O1O2S1tg00LaS1uQ18g00MJS1vQ1vQ1vQ1vQ1vQ1vQ1vg00MiS1wO1O1S1xO1S1yO1S1zO1S1{O1S1|O1S1}O2S1~O3Q1rQ18Q1sQ18Q1tQ1uQ18Q1|O2S20O3S21Q1rQ18Q1sQ18Q1tQ1uQ18Q1xO2S22O3S23Q1rQ18Q1sQ18Q1tQ1uQ18Q1vQ1wO1O2S24O3S25Q1uQ18Q1wO2S26O3O3O3O3Q1qQ1rQ18Q1uQ18Q1vQ1}O1O2Q1rQ18Q1~Q1rQ18Q20Q1rQ18Q1sQ18Q1tQ1uQ18Q1{O2S27O3Q1rQ18Q1uQ18Q1zO2S28Q1rQ18Q1uQ18Q1yO2S29Q22O3S2:O3O3O3O3O3g00NHS2;Q1rQ18Q24Q26O3S2<g00O4S2=O2S2>O2O2g00O`S2?Q1pO1O3g00P@S2@Q1pO1g00P`S2AQ18Q2AQ18Q2AQ18g00Q>S2BQ18f8O2f4g00Q\S2CQ18O1O4f2Q2BQ18f6O2S2DO4f1Q2AQ18Q2AQ18Q2BQ18f9O2f5Q2CQ18O1O4f3Q2BQ18f7O2O4O4g00R:S2EQ18O1g00RXS2Fg00S<S2GQ18O1g00SgS2Hg00TFS2IQ2Ig00TfS2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2Jg00UFQ2GQ18O1Q2HQ2IQ2IQ2Jg00UjS2KQ2GQ18O1Q2HQ2IQ2IQ2Jg00VNS2LQ18g00W9S2MQ18Q1<O2S2Ng00W\S2OQ2MQ18Q1=O2S2PO4g00XCS2QO7O6S2Rg00XcS2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18g00YES2TQ18Q12Q13O1O2S2UQ2Og00YhS2VQ18g00ZKS2WQ18Q2NQ2TQ18g00ZnS2XQ14O1O2S2YO3S2ZQ2TQ18Q14O2S2[O3O4Q2QO7O8Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2RQ2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2TQ18Q2XQ13O1O2S2\Q2OQ2VQ18Q2WQ18Q2NQ2TQ18Q15O2O3Q2TQ18Q2XQ12Q13O1O1S2]O2S2^O3O4Q2QO7O8Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2Jg00[SS2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2Pg00\7S2`Q2TQ18Q2XQ2XQ13O1O1S2aO2S2bO4Q2QO7g00\^S2cQ2GQ18O1Q2HQ2IQ2IQ2Jf;O6O7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2RQ2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2TQ18Q12Q2XQ13O1O1O2S2dQ2OQ2VQ18Q2WQ18Q2NQ2TQ18Q13O2S2eO3S2fQ2bO3O4Q2QO7O8Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2cQ2GQ18O1Q2HQ2IQ2IQ2Jf<O6Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2dg00]BS2gQ2VQ18Q2UQ2\O3S2hO4Q2QO7O7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2^Q2OQ2PO4Q2QO7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2[Q2OQ2PO4Q2QO7Q2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2VQ18Q2WQ18Q2eQ2NO3Q2NO3Q2`Q2hO4Q2QO7O8O8O8O8O8O8O8g00]iQ2GQ18O1Q2JO2S2ig00^Kf0f2Q1fg00_=S2jg00_]S2kO2Q19Q2jg00`=f0f2O2Q2kO3dg00`iQ18Q1=f1O3O4S2li204__ffpB2120i218__varmappB2121i225__witpB2122i234__x1pB0123i244__x2pB0124i254__x3pB0125i264__x4pB0126i274__x5pB0127i284__x6pB0128i294__x7pB0129i2:4__x8pB012:i2;4__x9pB012;i2<4__p1pB012<i2=4__p2pB012=p-0p-0Q18Q18Q18Q18Q18Q18Q18Q18Q18Q1Hg00aHpB1000S2mQ19Q18f2Q1BQ1JQ1<f9O2S2nf4O2O3pB1000Q2mQ19Q18f4Q1BQ2nf6O2O3pB1000Q1?Q1kf;O2Q2mQ19Q18f9Q1BQ1JQ1<f4O2S2of:O2O3pB1000Q1?f>Q1Af9Q1Bf5f6O2O2O2Q19Q18f9Q1=O3S2pQ2pQ1@Q1BQ1Jf7Q1<O2S2qQ1<O2Q1Bf8f9O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1123pB1124pB1125pB1126pB1127pB1128pB1129pB112:pB112;pB112<pB112=f0Q1@fQfOO2Q1AfBQ1<O2f5f<fBfOf;f4fPfQfCf:fAf1fHfJfKfLOBi2>7__arithpB212>i2?2H0pB212?i2@2H5pB212@i2A3H10pB212Ai2B2r1pB212Bi2C2q1pB212Ci2D3H13pB212Di2E3H12pB212Ei2F3H11pB212FpB212Ai2G2H9pB212Gi2H2r0pB212Hi2I2q0pB212Ii2J2H8pB212Ji2K2H7pB212Ki2L2H6pB212LpB212@i2M2H4pB212Mi2N1rpB212Ni2O1qpB212Oi2P2H3pB212Pi2Q2H2pB212Qi2R2H1pB212RpB212?i2S1HpB212SQ1@Q1BQ1JQ1Kf6Q1<O2Q1<O2Q1<O2Q1Bf8f7O2O2Q1Gf7Q1<O2Q1IQ19Q18f8Q1BQ1JQ1<Q1Kf8Q1<O2S2rO2Q1OO2O3pB1000Q1Mf8Q1<O2Q1NQ1?Q1@Q1=Q1RO2Q1AQ1RQ1<O2O2pB1000Q1Pf9Q1<O2Q1QQ1?Q1AQ1<Q1:f:Q1<O2S2sO2Q1@Q2sQ1=O2O2pB1000Q1Sf:Q1<O2Q1HQ19Q18Q1VQ1=O3pB1000Q1Uf;Q1<O2Q1HQ19Q18Q1Wf<O3pB1000Q1Kf<Q1<O2S2tQ18Q1:f=Q1<O2Q18Q1Gf?Q1<O2Q1IQ19Q18f@Q1BQ1JQ1<Q1Kf@Q1<O2S2uO2Q1YO2O3pB1000Q1Mf@Q1<O2Q1NQ1?Q1@Q1=Q1ZO2Q1AQ1ZQ1<O2O2pB1000Q1PfAQ1<O2Q1QQ1?Q1AQ1<Q1:fBQ1<O2S2vO2Q1@Q2vQ1=O2O2pB1000Q1SfBQ1<O2Q1HQ19Q18Q1]Q1=O3pB1000Q1UfCQ1<O2Q1HQ19Q18Q1^fDO3pB1000Q1KfDQ1<O2S2wQ18Q1:fEQ1<O2S2xQ18Q1GfGQ1<O2Q1IQ19Q18fHQ1BQ1JQ1<Q1KfHQ1<O2S2yO2Q1`O2O3pB1000Q1MfHQ1<O2Q1NQ1?Q1@Q1=Q1aO2Q1AQ1aQ1<O2O2pB1000Q1PfIQ1<O2Q1QQ1?Q1AQ1<Q1:fJQ1<O2S2zO2Q1@Q2zQ1=O2O2pB1000Q1SfJQ1<O2Q1HQ19Q18Q1dQ1=O3pB1000Q1UfKQ1<O2Q1HQ19Q18Q1efLO3pB1000Q1KfLQ1<O2S2{Q18Q1:fMQ1<O2S2|Q18Q1hQ1iQ1jQ1lQ1mQ1np-0p-0Q18Q18Q18Q18Q18Q18Q1oQ1pQ1qQ1rQ18Q27Q2<O3Q2;Q1rQ18g00aeQ18g00bNQ18Q1<O2Q26O3S2}Q1rQ18Q21Q1rQ18Q27Q1rQ18Q28Q1rQ18Q29Q23O3O3O3O3O3Q2=O2O2Q2?Q1pO1O3Q2@Q1pO1Q2AQ18Q2BQ18f2O2S2~f1Q2AQ18Q2AQ18Q2Df4Q2CQ18O1O4f3Q2BQ18f5O2S30O4O4Q2EQ18O1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2RQ2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2eQ2OQ2VQ18Q2ZQ2\O3O4Q2QO7O8Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2cQ2GQ18O1Q2HQ2IQ2IQ2Jf8O6Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2bQ2gQ2NO4Q2QO7O7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2RQ2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2^Q2OQ2VQ18Q2WQ18Q2NQ2UO3Q2bO3O4Q2QO7O8Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2eQ2`Q2^O4Q2QO7Q2cQ2GQ18O1Q2HQ2IQ2IQ2Jf9O6O7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2\Q2OQ2PO4Q2QO7Q2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2eQ2`Q2WQ18Q2UQ2NO3O4Q2QO7O8O8O8O8O8Q2iQ2lpB2120pB2121pB2122pB0123pB0124pB0125pB0126pB0127pB0128pB012<pB012=p-0p-0Q18Q18Q18Q18Q18Q18Q2mQ19Q18f1Q1BQ1JQ1<f6O2f3O2O3pB1000Q1?f7Q1Af5Q1<O2S31O2Q2mQ19Q18f6Q1BQ2of7O2S32O3pB1000Q1?Q1@f3f6O2f:O2Q19Q18f6Q1=O3Q1@f5Q1Jf6Q1<O2S33O2pB1000pB1000pB1000pB1000pB1000pB1123pB1124pB1125pB1126pB1127pB1128pB112<pB112=f0Q1AfPQ1BfRfQO2O2Q1@Q1=fBO2f5fBfPf4fCfRf:f1fHfKfMO=pB212>pB212?pB212@pB212ApB212BpB212CpB212DpB212EpB212FpB212ApB212GpB212HpB212IpB212JpB212KpB212LpB212@pB212MpB212NpB212OpB212PpB212QpB212RpB212?pB212SQ1@f9Q1JQ1LQ1<O2O2g00c7Q1Df;f:f9Q1JQ2rQ1<O2S34Q1<f2f0f1O9Q1EQ1Df;Q34Q1<O4Q1GQ1JQ1Kf9Q1<O2Q1<O2S35Q1<O2Q1IQ19Q18Q1JQ1TQ1<O2S36Q1BQ1JQ1<Q1KQ36Q1<O2O2Q1:Q36Q1<O2O2O3pB1000Q1MQ36Q1<O2Q1NQ1?Q1@Q1=Q1:Q1JQ1VQ1<O2S37Q1<O2S38O2Q1AQ38Q1<O2O2pB1000Q1PQ37Q1<O2Q1QQ1?Q1AQ1<Q1:Q1JQ2tQ1<O2S39Q1<O2S3:O2Q1@Q3:Q1=O2O2pB1000Q1SQ39Q1<O2Q1HQ19Q18Q1KQ1JQ1Kf=Q1<O2Q1<O2S3;Q1<O2Q1=O3pB1000Q1UQ3;Q1<O2Q1HQ19Q18Q1:Q1JQ1Kf>Q1<O2S3<Q1<O2S3=Q1<O2Q3=O3pB1000Q1KQ3=Q1<O2Q18Q1:Q1JQ1XQ1<O2S3>Q1<O2Q18Q1Gf@Q1<O2Q1IQ19Q18fAQ1BQ1JQ1<Q1KfAQ1<O2S3?O2Q1ZO2O3pB1000Q1MfAQ1<O2Q1NQ1?Q1@Q1=Q2vO2Q1AQ2vQ1<O2O2pB1000Q1PfBQ1<O2Q1QQ1?Q1AQ1<Q1\O2Q1@Q1\Q1=O2O2pB1000Q1SfCQ1<O2Q1HQ19Q18Q2wQ1=O3pB1000Q1UfDQ1<O2Q1HQ19Q18Q2xfEO3pB1000Q1KfEQ1<O2S3@Q18Q1:fFQ1<O2Q18Q1GfHQ1<O2Q1IQ19Q18fIQ1BQ1JQ1<Q1KfIQ1<O2S3AO2Q1aO2O3pB1000Q1MfIQ1<O2Q1NQ1?Q1@Q1=Q2zO2Q1AQ2zQ1<O2O2pB1000Q1PfJQ1<O2Q1QQ1?Q1AQ1<Q1cO2Q1@Q1cQ1=O2O2pB1000Q1SfKQ1<O2Q1HQ19Q18Q2{Q1=O3pB1000Q1UfLQ1<O2Q1HQ19Q18Q2|fMO3pB1000Q1KfMQ1<O2S3BQ18Q1:fNQ1<O2S3CQ18Q1GfPQ1<O2Q1IQ19Q18fQQ1BQ1JQ1<Q1KfQQ1<O2S3DO2Q1:fQQ1<O2S3EO2O3pB1000Q1MfQQ1<O2Q1NQ1?Q1@Q1=Q1:fRQ1<O2S3FO2S3GQ1AQ3FQ1<O2O2pB1000Q1PfRQ1<O2Q1QQ1?Q1AQ1<Q1:fSQ1<O2S3HO2Q1@Q3HQ1=O2O2pB1000Q1SfSQ1<O2Q1HQ19Q18Q1KfTQ1<O2Q1=O3pB1000Q1UfTQ1<O2Q1HQ19Q18Q1:fUQ1<O2fUO3pB1000Q1KfUQ1<O2S3IQ18Q1:fVQ1<O2S3JQ18Q1hQ1iQ1jQ1lQ1mQ1nfMQ1gO1S3KQ1?Q1@Q1=fHO2Q1AfHQ1<O2O2S3LQ18Q18Q18Q18Q1oQ1pQ1qQ1rQ18Q22Q24O3S3MQ2;Q1rQ18Q26Q24O3Q2=O2O2Q1oQ1pQ2;Q1rQ18Q29Q1rQ18Q25Q2}O3O3S3NQ2=O2Q2?Q1pO1O3O3Q2@Q1pO1Q2AQ18Q2~f1Q2AQ18Q2AQ18Q2BQ18f4O2S3Of4Q2CQ18O1O4f3Q2CQ18O1O4O4Q2EQ18O1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2PQ2`Q2YO4Q2QO7Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2YQ2gQ2NO4Q2QO7O7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2RQ2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2WQ18Q2\Q2NO3Q2OQ2VQ18Q2fQ2YO3O4Q2QO7O8Q2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2VQ18Q2eQ2UO3Q2OQ2VQ18Q2\Q2UO3O4Q2QO7S3PO8O8Q2iQ2lpB2120pB2121pB2122pB0123pB0124pB0125pB0126Q18Q18Q18Q18Q1?Q1@Q1=f3O2Q1Af3Q1<O2O2Q2mQ19Q18Q1Jf4Q1<O2S3QQ1BQ1JQ1<f2O2f5O2O3pB1000Q19Q18Q1Bf2f3O2Q1Bf4f3O2O3pB1000pB1000pB1123pB1124pB1125pB1126f0fJfDg00dVS3RfKf1fPO6pB212>pB212?pB212@pB212Ai2T3H15pB212Ti2U2r2pB212Ui2V2q2pB212Vi2W3H18pB212Wi2X3H17pB212Xi2Y3H16pB212YpB212Ti2Z3H14pB212ZpB212BpB212CpB212DpB212EpB212FpB212ApB212GpB212HpB212IpB212JpB212KpB212LpB212@pB212MpB212NpB212OpB212PpB212QpB212RpB212?pB212SQ19Q18g00f1S3SQ35O1Q3Sf9O1O3S3TeQ3Tg00gMQ18Q3SQ36O1Q18g00giS3UQ1Df>f0Q1oQ17g00iHS3VQ2?Q17O1S3WO3S3XO4i2[1zpB012[f1Q1;Q2aO1S3Yg00jbS3Zf<Q1<O2S3[Q1@Q1=f<O2S3\Q1@Q1=Q1<O2S3]Q1@Q1=Q1:f>Q1<O2O2pB1000pB1000S3^Q3[Q3^g00kSS3_f<Q1<O2Q3\Q3]Q1@Q1=Q3<O2pB1000pB1000Q2?Q1pO1Q2@Q1pO1Q2CQ18O1Q2EQ18O1Q2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2PQ2`Q2MQ18Q3YO2S3`O4Q2QO7Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q3`Q2gQ2NO4Q2QO7O7Q2iQ2lpB2120pB2121pB2122Q1?Q1@Q1=Q3YO2Q1AQ3YQ1<O2O2f0pB212>i2\6__sat1pB212\i2]6__sat2pB212]i2^6__sat3pB212^O2g00lDS3aQ17Q17Q1?Q3UQ1Df>Q3SQ1BQ37Q3YO2S3bO1Q1oQ17f0Q3WO3S3cO4g00l^S3df0Q3bO2O2i2_1bpB012_O2Q3aQ17Q17Q1?Q3UQ1Df?Q3SQ1BQ39Q3YO2S3eO1Q3cO4Q3df0Q3eO2O2pB012_Q3UQ1Df?Q3SQ39O1Q3XO4f0Q17Q1?Q3UQ1DfAQ3SQ1BQ3=Q3YO2S3fO1Q3cO4Q3df0Q3fO2O2Q1?Q3UQ1DfBQ3SQ1BQ3>Q3YO2S3gO1Q1oQ17f1Q3WO3O4Q3df1Q3gO2Q3UQ1DfCQ3SQ1JQ2uQ1<O2O1Q3XO4f0Q3UQ1DfDQ3SQ1BQ1JQ3?Q1<O2Q3YO2O1Q1oQ17f3Q3WO3O4Q3df4Q1BQ1JQ1[Q1<O2Q3YO2O2Q1GQ1JQ1]Q1<O2S3hQ1<O2Q1IQ19Q18Q1JQ2wQ1<O2S3iQ1BQ1JQ1<Q1KQ3iQ1<O2O2Q1:Q3iQ1<O2O2O3pB1000Q1MQ3iQ1<O2Q1NQ1?Q1@Q1=Q1:Q1JQ3@Q1<O2S3jQ1<O2S3kO2Q1AQ3kQ1<O2O2pB1000Q1PQ3jQ1<O2Q1QQ1?Q1AQ1<Q1:Q1JQ1KfFQ1<O2Q1<O2S3lQ1<O2S3mO2Q1@Q3mQ1=O2O2pB1000Q1SQ3lQ1<O2Q1HQ19Q18Q1KQ1JQ1_Q1<O2S3nQ1<O2Q1=O3pB1000Q1UQ3nQ1<O2Q1HQ19Q18Q1:Q1JQ2yQ1<O2S3oQ1<O2Q3oO3pB1000Q1KQ3oQ1<O2Q18Q1:Q1JQ3AQ1<O2S3pQ1<O2Q18Q1GQ1BQ1JQ1bQ1<O2Q3YO2Q1<O2Q1IQ19Q18Q1BQ1JQ1dQ1<O2Q3YO2S3qQ1BQ1JQ1<Q1KQ3qQ1<O2O2Q1:Q3qQ1<O2S3rO2O3pB1000Q1MQ3qQ1<O2Q1NQ1?Q1@Q1=Q1:Q1BQ1JQ2{Q1<O2Q3YO2S3sQ1<O2S3tO2Q1AQ3tQ1<O2O2pB1000Q1PQ3sQ1<O2Q1QQ1?Q1AQ1<Q1:Q1BQ1JQ3BQ1<O2Q3YO2S3uQ1<O2S3vO2Q1@Q3vQ1=O2O2pB1000Q1SQ3uQ1<O2Q1HQ19Q18Q1KQ1BQ1JQ1KfNQ1<O2Q1<O2Q3YO2S3wQ1<O2Q1=O3pB1000Q1UQ3wQ1<O2Q1HQ19Q18Q1:Q1BQ1JQ1KfOQ1<O2Q1<O2Q3YO2S3xQ1<O2Q3xO3pB1000Q1KQ3xQ1<O2Q18Q1:Q1BQ1JQ1KfPQ1<O2S3yQ1<O2Q3YO2Q1<O2Q18Q1GfQQ1<O2Q1IQ19Q18fRQ1BQ1JQ1<Q1KfRQ1<O2S3zO2Q3FO2O3pB1000Q1MfRQ1<O2Q1NQ1?Q1@Q1=Q3HO2Q1AQ3HQ1<O2O2pB1000Q1PfSQ1<O2Q1QQ1?Q1AQ1<Q1:fTQ1<O2S3{O2Q1@Q3{Q1=O2O2pB1000Q1SfTQ1<O2Q1HQ19Q18Q3IQ1=O3pB1000Q1UfUQ1<O2Q1HQ19Q18Q3JfVO3pB1000Q1KfVQ1<O2Q18Q1:fWQ1<O2Q18Q1GfYQ1<O2Q1IQ19Q18fZQ1BQ1JQ1<Q1KfZQ1<O2O2Q1:fZQ1<O2O2O3pB1000Q1MfZQ1<O2Q1NQ1?Q1@Q1=Q1:f[Q1<O2S3|O2Q1AQ3|Q1<O2O2pB1000Q1Pf[Q1<O2Q1QQ1?Q1AQ1<Q1:f\Q1<O2S3}O2Q1@Q3}Q1=O2O2pB1000Q1Sf\Q1<O2Q1HQ19Q18Q1Kf]Q1<O2Q1=O3pB1000Q1Uf]Q1<O2Q1HQ19Q18Q1:f^Q1<O2S3~f^O3pB1000Q1Kf^Q1<O2Q18Q1:f_Q1<O2Q18Q1GfaQ1<O2Q1IQ19Q18fbQ1BQ1JQ1<Q1KfbQ1<O2O2Q1:fbQ1<O2O2O3pB1000Q1MfbQ1<O2Q1NQ1?Q1@Q1=Q1:fcQ1<O2S40O2Q1AQ40Q1<O2O2pB1000Q1PfcQ1<O2Q1QQ1?Q1AQ1<Q1:fdQ1<O2S41O2Q1@Q41Q1=O2O2pB1000Q1SfdQ1<O2Q1HQ19Q18Q1KfeQ1<O2Q1=O3pB1000Q1UfeQ1<O2Q1HQ19Q18Q1:ffQ1<O2S42ffO3pB1000Q1KffQ1<O2Q18Q1:fgQ1<O2Q18Q1hQ1iQ1jQ1lQ1mQ1nQ3KQ3LfUQ1gO1Q1?Q1@Q1=fPO2S43Q1AfPQ1<O2O2Q18Q18Q18Q18Q18Q18Q1oQ1pQ1qQ1rQ18Q20Q1sQ18Q1tQ28O3O3Q1qQ2:Q2;Q1rQ18Q24Q1rQ18Q26Q22O3O3Q2=O2O2O2Q1oQ1pQ2;Q1rQ18Q27Q1rQ18Q28Q3NO3O3Q2=O2Q2?Q1pO1O3O3Q2@Q1pO1Q2AQ18Q2AQ18Q2CQ18O1f2Q2AQ18Q30f6Q2CQ18O1O4O4f1Q2AQ18Q2AQ18Q3Of6Q2CQ18O1O4f3Q2AQ18Q2Df6Q2CQ18O1O4O4O4Q2EQ18O1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2PQ2`Q2TQ18Q2XQ2]O1O2S44O4Q2QO7Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q44Q2gQ2NO4Q2QO7O7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2RQ2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2VQ18Q2WQ18Q2YQ2NO3S45Q3`O3Q2OQ2VQ18Q2WQ18Q2NQ2\O3Q44O3O4Q2QO7O8Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2PQ2`Q2TQ18Q12Q2]O1O2S46O4Q2QO7Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q46Q2gQ2NO4Q2QO7O7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2RQ2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q45Q2OQ2VQ18Q2fQ46O3O4Q2QO7O8Q2SQ2IO1Q3PO8O8O8O8Q2iQ2lpB2120pB2121pB2122pB0123pB0124pB0125pB0126pB0127pB0128Q18Q18Q18Q18Q18Q18Q1?Q1@Q1=f5O2Q31O2Q2mQ19Q18Q1BQ1Jf5Q1<O2Q3YO2S47Q32O3pB1000Q1?Q1@Q1=f6O2Q1Af6Q1<O2O2Q2mQ19Q18Q2qQ1BQ2of8O2O3pB1000Q19Q18Q1Bf4f5O2Q1CO3pB1000pB1000pB1000pB1000pB1123pB1124pB1125pB1126pB1127pB1128f0fKfRfEfLQ3RfSf2fQf1fXO:pB212>pB212?pB212@pB212ApB212Ti2`3H20pB212`i2a2r3pB212ai2b2q3pB212bi2c3H23pB212ci2d3H22pB212di2e3H21pB212epB212`i2f3H19pB212fpB212UpB212VpB212WpB212XpB212YpB212TpB212ZpB212BpB212CpB212DpB212EpB212FpB212ApB212GpB212HpB212IpB212JpB212KpB212LpB212@pB212MpB212NpB212OpB212PpB212QpB212RpB212?pB212SQ19Q18Q3SQ3hO1Q3SQ1BQ3hQ3YO2O1O3S48eQ48g00n;S49Q18Q3SQ1BQ3iQ3YO2O1Q18Q3UQ1DfHf0Q1oQ17f7Q3WO3O4pB012[f2Q3SQ3iO1S4:f0O6Q3UQ1DfGQ4:Q1oQ17f6Q3WO3O4g00nYS4;Q10f0O1Q10f1O1Q1?Q19Q10f2O1f1f0O3Q19Q18g00o7S4<f3f2O2Q4<f3f1O2O3S4=pB1000Q19Q18Q4<f2f1O2Q4<f2f0O2O3Q19Q10f3O1f2f1O3pB1000S4>Q4=Q19Q10f4O1f3f2O3pB1000g00oaf2f1f0O3f0n2001000000120000000i2g2b2pB012gi2h2b1pB012hi2i1npB012iQ4;Q10f0O1Q10f1O1Q4>pB112gpB112hpB112if0Q16f8Q3VQ49Q18g010EQ16Q1=O2Q18Q19Q18Q4<Q16f9O2S4?f0O3pB012[g010kQ19Q18Q4<Q16f8O2S4@Q1=O3Q1?Q1?Q1AQ1=Q4@O2Q1AQ4@Q1<O2O2Q1AQ1:Q1BQ3lQ3YO2Q1<O2Q4@O2O2Q19Q18Q4?Q1=O3S4Af3Q4Af0pB012?f0O1Q1?Q1?Q1AQ1=Q4?O2Q1AQ4?Q1<O2O2Q1AQ1:Q1BQ3nQ3YO2S4BQ1<O2Q4?O2O2Q1?Q1?Q1AQ1=Q4<Q16f:O2S4CO2Q1AQ4CQ1<O2O2Q1AQ1:Q1BQ3oQ3YO2S4DQ1<O2Q4CO2Q19Q18Q4<Q16f;O2Q1=O3f0Q1?Q1AQ1=Q4<Q16f<O2S4EO2Q1AQ4EQ1<O2O2Q1AQ3rQ4<Q16f=O2O2Q1GfLQ1<O2Q1IQ19Q18fMQ1BQ1JQ1<Q3BO2Q2|O2O3pB1000Q1MfMQ1<O2Q1NQ1?Q1@Q1=Q3CO2Q1AQ3CQ1<O2O2pB1000Q1PfNQ1<O2Q1QQ1?Q1AQ1<Q1:fOQ1<O2S4FO2Q1@Q4FQ1=O2O2pB1000Q1SfOQ1<O2Q1HQ19Q18Q3yQ1=O3pB1000Q1UfPQ1<O2Q1HQ19Q18Q3EfQO3pB1000Q3DQ18Q3FQ18Q1GQ1BQ1Jf1Q1<O2Q3YO2Q1<O2Q1IQ19Q18Q1BQ1Jf2Q1<O2Q3YO2S4GQ1BQ1JQ1<Q1KQ4GQ1<O2O2Q1:Q4GQ1<O2O2O3pB1000Q1MQ4GQ1<O2Q1NQ1?Q1@Q1=Q1:Q1BQ1Jf3Q1<O2Q3YO2S4HQ1<O2S4IO2Q1AQ4IQ1<O2O2pB1000Q1PQ4HQ1<O2Q1QQ1?Q1AQ1<Q1:Q1BQ3QQ3YO2S4JQ1<O2S4KO2Q1@Q4KQ1=O2O2pB1000Q1SQ4JQ1<O2Q1HQ19Q18Q1KQ47Q1<O2Q1=O3pB1000Q1UQ47Q1<O2Q1HQ19Q18Q1:Q1BQ33Q3YO2S4LQ1<O2Q4LO3pB1000Q1KQ4LQ1<O2Q18Q1:Q1BQ2qQ3YO2Q1<O2Q18Q1Gf[Q1<O2Q1IQ19Q18f\Q1BQ1JQ1<Q1Kf\Q1<O2O2Q3}O2O3pB1000Q1Mf\Q1<O2Q1NQ1?Q1@Q1=Q1:f]Q1<O2S4MO2Q1AQ4MQ1<O2O2pB1000Q1Pf]Q1<O2Q1QQ1?Q1AQ1<Q3~O2Q1@Q3~Q1=O2O2pB1000Q1Sf^Q1<O2Q1HQ19Q18Q1Kf_Q1<O2Q1=O3pB1000Q1Uf_Q1<O2Q1HQ19Q18Q1:f`Q1<O2f`O3pB1000Q1Kf`Q1<O2Q18Q1:faQ1<O2Q18Q1GfcQ1<O2Q1IQ19Q18fdQ1BQ1JQ1<Q1KfdQ1<O2O2Q41O2O3pB1000Q1MfdQ1<O2Q1NQ1?Q1@Q1=Q1:feQ1<O2S4NO2Q1AQ4NQ1<O2O2pB1000Q1PfeQ1<O2Q1QQ1?Q1AQ1<Q42O2Q1@Q42Q1=O2O2pB1000Q1SffQ1<O2Q1HQ19Q18Q1KfgQ1<O2Q1=O3pB1000Q1UfgQ1<O2Q1HQ19Q18Q1:fhQ1<O2fhO3pB1000Q1KfhQ1<O2Q18Q1:fiQ1<O2Q18Q1hQ1iQ1jQ1lQ1mQ1nQ3KQ3LQ18Q18Q18Q1oQ1pQ1qQ1rQ18Q29Q25O3Q1qQ3MQ2>O2O2Q2?Q1pO1O3Q2@Q1pO1Q2AQ18Q2AQ18Q2CQ18O1f3Q2AQ18Q2BQ18f3O2f3Q2CQ18O1O4O4f1Q2AQ18Q2CQ18O1f3Q2~O4O4Q2EQ18O1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2PQ2`Q2eO4Q2QO7Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2eQ2gQ2NO4Q2QO7S4OO7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2RQ2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2VQ18Q2WQ18Q2bQ2NO3Q3`O3Q2OQ2VQ18Q2WQ18Q2NQ46O3Q2eO3O4Q2QO7O8Q2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q3`Q2OQ2eO4Q2QO7O8O8Q2iQ2lpB2120pB2121pB2122pB0123pB0124pB0125Q18Q18Q18Q1iQ2mQ19Q18Q4HQ1BQ2of2O2O3pB1000Q19Q18Q3Yf2O3pB1000pB1000pB1123pB1124pB1125f0fDfKfCf2fIO5pB212>pB212?pB212KpB212EpB212XpB212UpB212VpB212`pB212fpB212WpB212XpB212YpB212BpB212CpB212TpB212ZpB212DpB212EpB212FpB212HpB212IpB212ApB212GpB212JpB212KpB212LpB212NpB212OpB212@pB212MpB212PpB212?pB212SQ19Q18Q3YQ3tO3Q49Q18Q3vQ18Q1Af0Q4<Q16f@O2O2pB012[f1Q3Yf0O6Q1AQ3YQ4<Q16f?O2O2Q3ZfPQ1<O2S4PQ43Q3]Q3GpB1000pB1000S4QQ4PQ4QQ3_fPQ1<O2Q43Q3]Q1@Q1=Q3zO2pB1000pB1000Q18Q2?Q1pO1Q2@Q1pO1Q2BQ18f1O2Q2EQ18O1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q3`Q2gQ2eO4Q2QO7Q2SQ2IO1Q2FQ2GQ18O1Q2HQ2IQ2IQ2JQ2_Q2GQ18O1Q2HQ2IQ2IQ2JQ2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2PQ2gQ2eO4Q2QO7Q4OO7Q2SQ2IO1Q2KQ2GQ18O1Q2HQ2IQ2IQ2JQ2LQ18Q2eQ2OQ2PO4Q2QO7O8O8Q2iQ2lpB2120pB2121pB2122pB0123Q18Q1AQ3Yf0O2Q1?Q1AQ1=f1O2Q1Af1Q1<O2O2Q19Q18f2Q1=O3pB1000pB1000pB1123f0Q4<Q16fDO2f4f7O3pB212>pB212^i2j6__sat4pB212ji2k6__sat5pB212kpB212QpB212SpB012QpB012Rf1f0O2n2001000000121000000pB012Sf0O1n201100000021000011000Q4<Q16g011EQ16Q1=O2O2g011kQ16Q1=O2O6Q19Q18Q4@Q4<Q16Q3VO2O3eO4pB212SQ19Q17f7Q3VO3Q49Q17Q3VQ17Q3UQ1DfJQ3SQ3nO1Q3cO4Q3df1Q4DO2Q3UQ1DfLQ3SQ3pO1Q3XO4i2l2OKpB112li2m2HBpB112mpB012_Q3UQ1DfIQ3SQ3lO1Q3XO4Q3dQ3VQ4BO2f1pB012lpB012mf8f0f1f3O8i2n2EbpB212npB212mpB212SpB012lpB012mf1f0O2n2101000000121000000pB012SpB012_f1f0O2i2o1xn201100000012112o000i2p1epB212pQ3Sf:O1f0O6pB212Si2q2A8pB212qi2r2G0pB212ri2s1GpB212si2t3ACCpB212ti2u2HEpB012ui2v2HnpB012vi2w2HppB012wi2x3HinpB012xi2y2HApB012yi2z1EpB012zpB012ii2{1ppB012{i2|1mpB012|i2}2ΣpB012}o").
Qed.

Lemma shz_rd : forall Σ (m : mem) p n E (a : word), ART RT Σ m -> In (p, n) (rt_live RT Σ) -> p mod 8 = 0 -> n mod 8 = 0 ->
  p <= E < p + n -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes asegs m a 1 = Some [Z_to_bv 8 0].
Proof using AF.
  intros Σ m p n E a HA Hin Hp Hn HE ->. change (Z_to_bv 8 0) with z8.
  pose proof (af_live_range RT AF Σ m p n HA Hin) as (P0 & _).
  apply (u8ro_read asegs m (shad E) [z8] 0 z8); [exact (shz_live Σ m p n E HA Hin Hp Hn HE)| reflexivity| lia|].
  unfold wa, shad. rewrite Z.shiftr_div_pow2 by lia. f_equal. change (2 ^ 3) with 8. lia.
Qed.
End RT.

Definition zsh (segs : list Segment) (m : mem) (S : Z) (k : nat) : Prop := bytes_at segs m (shad S) (repeat z8 k).

Lemma shz_rdS : forall segs (m : mem) S k E (a : word), zsh segs m S k -> S mod 8 = 0 -> 0 <= S ->
  S <= E < S + 8 * Z.of_nat k -> a = wz (Z.shiftr E 3 + SHB) -> ov_read_bytes segs m a 1 = Some [Z_to_bv 8 0].
Proof.
  intros segs m S k E a ZS HS S0 HE ->. change (Z_to_bv 8 0) with z8. unfold zsh, shad in ZS. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  apply (u8ro_read segs m (S / 8 + SHB) (repeat z8 k) (E / 8 - S / 8) z8); [exact ZS| | Z.div_mod_to_equations; lia| unfold wa; f_equal; lia].
  apply nth_error_repeat. Z.div_mod_to_equations; lia.
Qed.

Lemma shad_mono : forall a b, a <= b -> shad a <= shad b.
Proof. intros a b H. unfold shad. Z.div_mod_to_equations. lia. Qed.
Lemma shad_add8 : forall S k, S mod 8 = 0 -> shad (S + 8 * k) = shad S + k.
Proof. intros S k H. unfold shad. Z.div_mod_to_equations. lia. Qed.

Lemma shad_range : forall S, 0 <= S < 2^47 -> SHB <= shad S < K_HIGH_SHADOW_hi.
Proof. intros S HS. unfold shad, SHB, K_HIGH_SHADOW_hi. Z.div_mod_to_equations. lia. Qed.

Lemma zsh_of_acc : forall (m : mem) B (k : nat), B mod 8 = 0 -> 0 <= B -> B + 8 * Z.of_nat k < 2^63 -> acc asegs m B (8 * Z.of_nat k) -> zsh asegs m B k.
Proof.
  intros m B k. unfold zsh. revert m B. induction k as [|k IH]; intros m B HS S0 SB ACC.
  - cbn [repeat]. split; [unfold shad, SHB; Z.div_mod_to_equations; lia|]. split; [cbn; unfold shad, SHB; Z.div_mod_to_equations; lia|]. intros i Hi. cbn in Hi. lia.
  - change (repeat z8 (S k)) with ([z8] ++ repeat z8 k). apply bytes_at_app. split.
    + destruct (ACC 7 ltac:(lia)) as (b & HB & OK).
      replace (shad (B + 7)) with (shad B) in HB by (unfold shad; Z.div_mod_to_equations; lia).
      assert (Eb : b = z8).
      { apply bv_eq. unfold z8. rewrite Z_to_bv_unsigned. change (bv_wrap 8 0) with 0. destruct OK as [H0|(H1 & H2)]; [exact H0|].
        replace ((B + 7) mod 8) with 7 in H2 by (Z.div_mod_to_equations; lia). lia. }
      subst b. exact HB.
    + cbn [length]. change (Z.of_nat 1) with 1. replace (shad B + 1) with (shad (B + 8)) by (unfold shad; Z.div_mod_to_equations; lia).
      apply IH; [Z.div_mod_to_equations; lia| lia| lia|]. apply (acc_sub asegs m B (8 * Z.of_nat (S k))); [exact ACC| lia| lia].
Qed.

Lemma acc_of_zsh : forall (m : mem) S (k : nat), S mod 8 = 0 -> 0 <= S -> zsh asegs m S k -> acc asegs m S (8 * Z.of_nat k).
Proof. intros m S k HS S0 ZS. exact (acc_zero_run asegs m S k HS S0 ZS). Qed.

Lemma zsh_frame_n : forall segs (m : mem) S k (a : Z) bs (n : Z),
  Z.of_nat (length bs) = n -> 0 <= a -> a + n <= 2^64 -> zsh segs m S k -> shad S + Z.of_nat k <= a \/ a + n <= shad S ->
  zsh segs (write_to_mem m (wa a) bs) S k.
Proof.
  intros segs m S k a bs n <- Ha Hl ZS D. unfold zsh in *. apply bytes_at_write_other; [exact ZS| exact Ha| exact Hl|].
  rewrite repeat_length. exact D.
Qed.
Lemma zsh_munch : forall segs W (m m' : mem) S k, zsh segs m S k -> munch W m m' -> disjoint_from W (shad S) (Z.of_nat k) -> zsh segs m' S k.
Proof. intros segs W m m' S k ZS MU D. unfold zsh in *. eapply bytes_at_transport; [exact ZS| exact MU|]. rewrite repeat_length. exact D. Qed.
Lemma zsh_agree : forall segs (m m' : mem) S k, zsh segs m S k -> (forall a, shad S <= a < shad S + Z.of_nat k -> m' (wa a) = m (wa a)) -> zsh segs m' S k.
Proof.
  intros segs m m' S k (H1 & H2 & H) AG. unfold zsh. rewrite repeat_length in H2. split; [exact H1|]. split; [rewrite repeat_length; exact H2|].
  intros i Hi. rewrite <- (H i Hi). unfold mrd. rewrite repeat_length in Hi. rewrite (AG (shad S + Z.of_nat i) ltac:(lia)). reflexivity.
Qed.

Ltac zsh_transport_store m a bs n Hn Ha Hl :=
  repeat match goal with
  | ZS : zsh ?segs m ?S ?k |- _ =>
      first [ apply (zsh_frame_n segs m S k a bs n Hn Ha Hl) in ZS; [| tslia ]
            | idtac "note: dropping zsh hypothesis (not provably disjoint from store):" ZS; clear ZS ]
  end.
Ltac zsh_transport_call segs W m m' MU WM :=
  repeat match goal with
  | ZS : zsh segs m ?S ?k |- _ =>
      first [ apply (zsh_munch segs W m m' S k) in ZS; [| exact MU| disjoint_goal ]
            | idtac "note: dropping zsh hypothesis (not provably disjoint from callee footprint):" ZS; clear ZS ]
  end.

Ltac shz_sc := first [ reflexivity | lia ].
Ltac solve_load_shz :=
  match goal with
  | |- context [ov_read_bytes asegs ?m (Z_to_bv 64 (Z.shiftr ?E 3 + SHB)) 1] =>
      first
      [ match goal with
        | ZS : zsh asegs m ?S ?k |- _ =>
            rewrite (shz_rdS asegs m S k E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) ZS) by shz_sc
        end
      | match goal with
        | AF : art_facts ?RT, AM : forall m', munch ?W ?m0 m' -> wmono asegs ?m0 m' -> ART ?RT ?Σ m', MU : munch ?W ?m0 m, WM : wmono asegs ?m0 m,
          IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) (AM m MU WM) IN) by shz_sc
        | AF : art_facts ?RT, HA : ART ?RT ?Σ m, IN : In (?p, ?n) (rt_live ?RT ?Σ) |- _ =>
            rewrite (shz_rd RT AF Σ m p n E (Z_to_bv 64 (Z.shiftr E 3 + SHB)) HA IN) by shz_sc
        end ]
  end; fold_lit_load; load_post.

Ltac solve_load_shlit :=
  match goal with
  | |- context [ov_read_bytes asegs ?m (Z_to_bv 64 (?c + SHB)) 1] =>
      match goal with
      | ZS : zsh asegs m ?S ?k |- _ =>
          rewrite (shz_rdS asegs m S k (c * 8) (Z_to_bv 64 (c + SHB)) ZS) by (first [ reflexivity | lia ])
      end
  end; fold_lit_load; load_post.

Lemma unwind_ok_low : forall (ra s0 sp : word), In (bv_unsigned ra) ALLOC_RAS -> bv_unsigned s0 < bv_unsigned sp -> unwind_ok ra s0 sp.
Proof. intros ra s0 sp H1 H2. split; [exact H1| left; exact H2]. Qed.
