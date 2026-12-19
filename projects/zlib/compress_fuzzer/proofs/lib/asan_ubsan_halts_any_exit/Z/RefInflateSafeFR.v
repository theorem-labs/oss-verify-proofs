(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/RefInflateSafeFR.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateFast.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefInflateCalleeSpec2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_RefInflateSafeFR () := "I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes7nat_indI99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast3ffx00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState=inflate_state00I47Corelib7Numbers7BinNums1Z00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast3ffs00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame2FRC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame3FRsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast6dodistK47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame6FRs_ifC47Corelib4Init9Datatypes4negbC56Stdlib6ZArith6BinInt1Z3eqbC56Stdlib6ZArith6BinInt1Z4landC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7code_opK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03K47Corelib7Numbers7BinNums1Z01I47Corelib4Init9Datatypes4bool00I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5fstep00C56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ZIface6wrap32C56Stdlib6ZArith6BinInt1Z3subC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5f_outC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5fdropC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast9fset_distC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast6f_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState9code_bitsC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8code_valK47Corelib7Numbers7BinNums8positive01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5fpullC56Stdlib6ZArith6BinInt1Z3addC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast6f_distC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast6f_holdC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5zmaskC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5x_begC47Corelib4Init9Datatypes4andbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_whaveC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast6x_saneK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5fstep02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7fset_opC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState3BADK47Corelib4Init9Datatypes6option01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFastTMSG_ff_invalid_distance_too_far_backK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5fstep01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast9copy_tailC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast;copy_while3C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_wnextC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast4f_opC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast9fset_fromK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7fromptr01C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7x_wsizeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast5f_lenC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7copy_opC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast8fset_lenK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast7fromptr02C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFast8copy_do3C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState7code_atC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState;is_distcodeC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z;InflateFastLMSG_ff_invalid_distance_codeC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame:FR_fset_opC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame8FR_fdropC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame<FR_fset_distC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame5FR_ifC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame8FR_fpullC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame<FR_copy_tailC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame>FR_copy_while3C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame<FR_fset_fromC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame:FR_copy_opC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame;FR_fset_lenC:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@RefInflateSafeFR5Frame;FR_copy_do3K47Corelib4Init9Datatypes3nat02".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Local Strategy 100 [dodist dolen fast_trip inflate_fast].

Lemma iterZ_ind2 : forall {A B} (P : A -> Prop) (Q : B -> Prop) (step : A -> A + B) (dflt : A -> B),
  (forall a, P a -> match step a with inl a' => P a' | inr b => Q b end) ->
  (forall a, P a -> Q (dflt a)) ->
  forall n a, P a -> Q (iterZ n step dflt a).
Proof.
  intros A B P Q step dflt Hs Hd n a Ha. rewrite iterZ_nat.
  revert a Ha. generalize (Z.to_nat n) as k. induction k as [|k IH]; intros a Ha; cbn [iterK_nat].
  - exact (Hd a Ha).
  - pose proof (Hs a Ha) as H. destruct (step a) as [a'|b]; [exact (IH a' H) | exact H].
Qed.

Lemma loopZ_ind : forall {A} (P : A -> Prop) (step : A -> bool * A),
  (forall a, P a -> P (snd (step a))) ->
  forall n a, P a -> P (loopZ n step a).
Proof.
  intros A P step Hs n a Ha. unfold loopZ.
  apply (iterZ_ind2 P P); [|intros a0 H0; exact H0|exact Ha].
  intros a0 H0. pose proof (Hs a0 H0) as H1. destruct (step a0) as [c a1]. cbn [snd] in H1. destruct c; exact H1.
Qed.

Section Frame.
  Variable o0 : Z.
Variable ob0 : arr.

  Definition FR (f : ffs) : Prop :=
    o0 <= f_out f /\ arr_len (f_ob f) = arr_len ob0 /\
    (forall i, (i < o0 \/ f_out f <= i) -> arr_get (f_ob f) i = arr_get ob0 i).

  Definition FRs (st : fstep) : Prop :=
    match st with FCont f => FR f | FBreak f _ _ => FR f end.

  Lemma FR_scal : forall f g, f_out g = f_out f -> f_ob g = f_ob f -> FR f -> FR g.
  Proof. intros f g E1 E2 H. unfold FR in *. rewrite E1, E2. exact H. Qed.

  Lemma FR_if : forall (c : bool) a b, FR a -> FR b -> FR (if c then a else b).
  Proof. intros [] a b Ha Hb; assumption. Qed.
  Lemma FRs_if : forall (c : bool) a b, FRs a -> FRs b -> FRs (if c then a else b).
  Proof. intros [] a b Ha Hb; assumption. Qed.

  Lemma FR_cp1 : forall x f, FR f -> FR (cp1 x f).
  Proof.
    intros x f (H1 & H2 & H3). unfold cp1. destruct f as [fi fo fh fb fl fd fop ff fob]. unfold FR.
    cbn [f_out f_ob f_from fset_ob fset_out fset_from]. cbn [f_out f_ob] in H1, H2, H3.
    split; [lia|]. split; [rewrite arr_len_set; exact H2|].
    intros i Hi. rewrite arr_get_set_other by lia. apply H3. lia.
  Qed.

  Lemma FR_fpull : forall x f, FR f -> FR (fpull x f).
  Proof. intros x f H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fpull2_if : forall x f, FR f -> FR (fpull2_if x f).
  Proof. intros x f H. unfold fpull2_if. apply FR_if; [apply FR_fpull, FR_fpull, H|exact H]. Qed.
  Lemma FR_fdrop : forall f op, FR f -> FR (fdrop f op).
  Proof. intros f op H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_in : forall f v, FR f -> FR (fset_in f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_hold : forall f v, FR f -> FR (fset_hold f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_bits : forall f v, FR f -> FR (fset_bits f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_len : forall f v, FR f -> FR (fset_len f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_dist : forall f v, FR f -> FR (fset_dist f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_op : forall f v, FR f -> FR (fset_op f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.
  Lemma FR_fset_from : forall f v, FR f -> FR (fset_from f v).
  Proof. intros f v H. apply (FR_scal f); [destruct f; reflexivity|destruct f; reflexivity|exact H]. Qed.

  Lemma FR_copy_op : forall x f, FR f -> FR (copy_op x f).
  Proof.
    intros x f H. unfold copy_op. apply loopZ_ind; [|exact H].
    intros a Ha. cbn [snd]. apply FR_fset_op, FR_cp1, Ha.
  Qed.

  Lemma FR_copy_while3 : forall x f, FR f -> FR (copy_while3 x f).
  Proof.
    intros x f H. unfold copy_while3. apply loopZ_ind; [|exact H].
    intros a Ha. destruct (2 <? f_len a); cbn [snd]; [|exact Ha].
    apply FR_fset_len. apply FR_cp1, FR_cp1, FR_cp1, Ha.
  Qed.

  Lemma FR_copy_do3 : forall x f, FR f -> FR (copy_do3 x f).
  Proof.
    intros x f H. unfold copy_do3. apply loopZ_ind; [|exact H].
    intros a Ha. cbn [snd]. apply FR_fset_len. apply FR_cp1, FR_cp1, FR_cp1, Ha.
  Qed.

  Lemma FR_copy_tail : forall x f, FR f -> FR (copy_tail x f).
  Proof.
    intros x f H. unfold copy_tail.
    apply FR_if; [|exact H]. apply FR_if; [apply FR_cp1|]; apply FR_cp1, H.
  Qed.

  Ltac frgo :=
    lazymatch goal with
    | |- FRs (if _ then _ else _) => apply FRs_if; frgo
    | |- FR (if _ then _ else _) => apply FR_if; frgo
    | |- FRs (FCont _) => cbn [FRs]; frgo
    | |- FRs (FBreak _ _ _) => cbn [FRs]; frgo
    | |- FR (fpull _ _) => apply FR_fpull; frgo
    | |- FR (fpull2_if _ _) => apply FR_fpull2_if; frgo
    | |- FR (fdrop _ _) => apply FR_fdrop; frgo
    | |- FR (fset_in _ _) => apply FR_fset_in; frgo
    | |- FR (fset_hold _ _) => apply FR_fset_hold; frgo
    | |- FR (fset_bits _ _) => apply FR_fset_bits; frgo
    | |- FR (fset_len _ _) => apply FR_fset_len; frgo
    | |- FR (fset_dist _ _) => apply FR_fset_dist; frgo
    | |- FR (fset_op _ _) => apply FR_fset_op; frgo
    | |- FR (fset_from _ _) => apply FR_fset_from; frgo
    | |- FR (cp1 _ _) => apply FR_cp1; frgo
    | |- FR (copy_op _ _) => apply FR_copy_op; frgo
    | |- FR (copy_while3 _ _) => apply FR_copy_while3; frgo
    | |- FR (copy_do3 _ _) => apply FR_copy_do3; frgo
    | |- FR (copy_tail _ _) => apply FR_copy_tail; frgo
    | |- _ => idtac
    end.

  Lemma FR_dodist : forall k x s here f, FR f -> FRs (dodist k x s here f).
  Proof.
    ltac2:(KReplay.run1 (kr_t_RefInflateSafeFR ()) [] "p%1p%2p'2g0000S10g000OQ10g0010S11g002JS12g003oS13g004MS14g005gS15f0O1g007IS16g008lS17f5f4f3f2f1O5O1pB1000i201fpB1120i214herepB1121i221spB1122i231xpB1123S18i241kpB0124Q11Q12Q13Q14Q15f0O1f0Q16Q17g00:Gf4f3f2f1O5O1ei251HpB0125pB0120pB0121pB0122pB0123Q10Q18Q11Q12Q13Q14Q15f0O1g00:fS19g00<LS1:g00<jS1;g00=GS1<g00=eS1=f2O1g00?BS1>g00?`S1?Q1?Q1?Q1?g00@ES1@O1O1O1O1S1AO1O2g00@jS1BO2O1S1Cg00AHS1Dg00AhS1Eg00CDS1Fg00CaS1Gg00E7S1Hg00ETS1Ig00FnS1Jg00HHS1KQ1DQ14Q1Fg00IfS1LQ1KQ1Jf1g00KAS1Mf2O1O2S1Ng00L`S1Of2O1O2S1PO1Q1<Q1=f2O1Q1>g00N>S1QQ1QQ1QQ1@O1O1O1O1O2S1RO2S1SQ1DQ14Q1FQ1Lg00NcS1Tf4Q1PO2S1UO1Q1RO2S1VQ1Tf4Q1UO2S1WQ1Un0100000020000S1XQ1Pn0100000020100S1YQ1Gg00P=S1Zg00PZS1[Q1YO1Q1<Q1Gg00R5S1\Q1YO1O1g00SPS1]Q1RO1O2O2O1S1^O2S1_Q1RO2S1`O1S1ag00Tjf4O1O2O1S1bQ1[Q1`O1S1cO2S1dQ1DQ1Eg00VDQ1Fg00Vbf4O1Q1GQ1HQ1cQ1bO2O1S1eO2Q1:Q1;g00X>f4O1Q1BO2O1O2S1fg00YYS1gg00[5S1hQ1`Q1eO2S1ig00\QS1jg00]jS1kQ13g00^LO2O3S1lg00`ES1mg00aaS1nf4g00c?f4Q1DQ14Q1;g00d_S1of4O1Q1BO2S1pQ1DQ14Q1Fg00f;S1qg00gTS1rQ1ig00i2S1sQ1Hg00jPS1tf4O1Q1qQ1iO1S1uO2O1S1vO2S1wO1S1xg00klS1yQ1wO1S1zO2S1{Q1rg00mFS1|f4g00nbS1}Q1wQ1GQ1HQ1zQ1xO2O1S1~O2S20O2S21g010?S22Q1HQ1IQ21O1Q1[Q21O1O2O1S23O2S24Q1wn0100000020101S25Q1DQ14Q1FQ1of4O1Q1uO2S26Q1DQ14Q1FQ1qQ1hQ1rQ1iQ1sQ1HQ1ZQ1tf4O1Q1of4O1O2Q1uO2O1S27O2S28Q1GQ1HQ1qQ28O1Q1of4O1O2O1S29O2S2:O1S2;Q1yQ2:O1S2<O2S2=Q1DQ14Q1FQ1of4O1Q1yQ1rQ1|f4Q1}Q2:Q1GQ1HQ2<Q2;O2O1S2>O2S2?O2S2@Q1sQ1BO1O2S2AO1O2S2BQ1rQ1|f4Q1}Q1hQ2AQ1of4O1O2S2CQ1GQ1HQ1yQ2CO1Q1qQ2CO1O2O1S2DO2S2EO2S2FQ22Q1HQ1IQ2FO1Q1[Q2FO1O2O1S2GO2S2HQ2An0100000020101S2IQ2:n0100000020101S2JQ1DQ14Q1FQ1qQ1rQ1iQ1sQ1HQ1of4O1Q1uO2O1S2KO2S2LO1S2MQ1yQ2LO1S2NO2S2OQ1rQ1|f4Q1}Q2LQ1GQ1HQ2NQ2MO2O1S2PO2S2QO2S2RQ22Q1HQ1IQ2RO1Q1[Q2RO1O2O1S2SO2S2TQ2Ln0100000020101S2Un0100000020101S2Vn0100000020101S2WO2S2XO2O1S2Yn0100000020101S2ZQ1mQ1nf4g011]f4Q1rQ1`Q22Q1HQ1aQ1cO2O1S2[O2S2\O2S2]O2O1S2^n0100000020101S2_Q1DQ1EQ1;Q1<Q1=f2O1Q1>Q1?Q1?Q1AO1O1O1O2Q1BO2S2`Q17f6f4f3g013:f3g014Wf3O1Q1ZQ1Of2O1Q1<Q1\Q1NO1Q1]Q1=f2O1O1O2O2O3S2aQ1NO5S2bQ1gQ1NQ1jQ1kQ13g0168O2O3S2cn0100000020000S2dQ19Q1dQ2ZQ2^Q19Q1fQ1lQ2Yg017iS2eQ1`Q1eg019SS2fQ1_Q1Rg01;;S2gQ1YQ1^g01<gS2hQ1SQ1XQ1PQ2hQ1VQ1WQ1Ug01>LS2if4Q1UQ2if4Q1PQ2gQ1NQ1Of2O1Q2ff1Q1Mf2O1f0O3S2jO3S2kO3S2lO3Q2lO5Q2kO5O3O3S2mO3S2nQ16Q1lO1eg01@4S2of4Q2Xg01A`f4Q2WQ2hQ1pQ25Q2VQ2hQ1{Q24Q1wg01CNS2pQ21Q23g01E:S2qf4Q20g01FdS2rQ1wQ1~Q2pQ1iQ1vQ2nO3S2sO3O3O3Q2sO5Q2hQ26Q2JQ2UQ2hQ2=Q2IQ2:Q2hQ2BQ2HQ2AQ2pQ2FQ2GQ2qf4Q2EQ2rQ2CQ2DQ2eQ2AQ1of4O1Q2pQ2@Q1sQ1BO1Q2qf4Q2?Q2rQ2:Q2>Q2eQ28Q29Q2pQ1iQ27Q2nO3O3S2tO3O3O3S2uO3O3O3O3Q2uO5Q2tO5Q2hQ2OQ2TQ2LQ2pQ2RQ2SQ2qf4Q2QQ2rQ2LQ2PQ2pQ1iQ2KQ2nO3S2vO3O3O3Q2vO5O5O5O3O3Q16Q2YO1eO5Q2of4Q2]g01HOf4Q2\Q2pQ1`Q2[Q2mO3O3O3Q16Q2^O1eO5Q19Q2`Q2bQ2cf5f4f3Q2aQ1NQ2jO5Q2jQ16Q2cO1eO5O5Q16Q1DQ1EQ1CQ2_Q2dn0100000020101O1eQ16Q17g01J:f6O1f4f3f2f1O5O1epB0125pB0120pB0121pB0122pB0123i262IHpB0126pB0124f0O4pB0124o").
Qed.

  Lemma FR_literal : forall f v, FR f -> FR (fset_out (fset_ob f (arr_set (f_ob f) (f_out f) v)) (f_out (fset_ob f (arr_set (f_ob f) (f_out f) v)) + 1)).
  Proof.
    intros f v (H1 & H2 & H3). destruct f as [fi fo fh fb fl fd fop ff fob]. unfold FR.
    cbn [f_out f_ob fset_ob fset_out]. cbn [f_out f_ob] in H1, H2, H3.
    split; [lia|]. split; [rewrite arr_len_set; exact H2|].
    intros i Hi. rewrite arr_get_set_other by lia. apply H3. lia.
  Qed.

  Lemma FR_dolen : forall k x s here f, FR f -> FRs (dolen k x s here f).
  Proof.
    induction k as [|k IH]; intros x s here f H.
    - cbn [dolen FRs]. exact H.
    - cbn [dolen]. cbv zeta. frgo; try exact H.
      + apply FR_literal. frgo. exact H.
      + apply FR_dodist. frgo; exact H.
      + apply IH. frgo. exact H.
  Qed.

  Lemma FR_fast_trip : forall x s f, FR f -> FRs (fast_trip x s f).
  Proof. intros x s f H. unfold fast_trip. apply FR_dolen. apply FR_fpull2_if. exact H. Qed.
End Frame.

Theorem inflate_fast_frame_proof : inflate_fast_frame_stmt.
Proof.
  intros s c r. cbv zeta. unfold inflate_fast. cbn [w_s w_c w_r]. cbv zeta.
  set (o0 := ic_next_out c). set (ob0 := ic_outbuf c).
  lazymatch goal with |- context [iterZ ?n ?st ?d ?a] =>
    assert (HL : FR o0 ob0 (fst (iterZ n st d a)));
    [ apply (iterZ_ind2 (FR o0 ob0) (fun p => FR o0 ob0 (fst p)));
      [ intros f Hf; pose proof (FR_fast_trip o0 ob0 (mkFX (ic_input c) (ic_next_in c + wrap32 (ic_avail_in c - 5))
          (o0 - wrap32 (ir_out r - ic_avail_out c)) (o0 + wrap32 (ic_avail_out c - 257)) (is_wsize s) (is_whave s) (is_wnext s) (is_window s)
          (zmask (is_lenbits s)) (zmask (is_distbits s)) (is_sane s)) s f Hf) as T;
        lazymatch goal with |- context [fast_trip ?x ?s ?f] => destruct (fast_trip x s f) as [f'|f' md mg] end;
        cbn [FRs] in T; [destruct (_ && _); cbn [fst]; exact T | cbn [fst]; exact T]
      | intros f Hf; cbn [fst]; exact Hf
      | split; [cbn [f_out]; lia|]; split; [reflexivity|]; intros i _; reflexivity ]
    | generalize dependent (iterZ n st d a); intros [f mm] HL ]
  end.
  cbn [fst] in HL.
  assert (HL2 : forall g, f_out g = f_out f -> f_ob g = f_ob f ->
    forall c', ic_next_out c' = f_out g -> ic_outbuf c' = f_ob g ->
    o0 <= ic_next_out c' /\ arr_len (ic_outbuf c') = arr_len ob0 /\
    (forall i, i < o0 \/ ic_next_out c' <= i -> arr_get (ic_outbuf c') i = arr_get ob0 i)).
  { intros g E1 E2 c' E3 E4. rewrite E3, E4, E1, E2. exact HL. }
  destruct mm as [[md [mg|]]|]; cbn [w_c];
    lazymatch goal with |- context [icset_outbuf c (f_ob ?G)] =>
      apply (HL2 G); [destruct f; reflexivity | destruct f; reflexivity | destruct c; reflexivity | destruct c; reflexivity] end.
Qed.
