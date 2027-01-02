(* SPDX-License-Identifier: MIT *)


From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Inftrees InflateFast.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_GtUsedBits () := "I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4ztblC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees:it_findmaxK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees8it_countC56Stdlib6ZArith6BinInt1Z6to_natK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base5zzeroI47Corelib4Init9Datatypes4bool00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4tsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base7mkCodeTK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees8it_kraftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees=it_incompleteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees9it_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees:it_findminK:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5ItPre04K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx01C56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees7it_sortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees7it_offsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5lbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees5dbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees4lextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees4dextK47Corelib7Numbers7BinNums8positive01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees4ItSt01I47Corelib4Init5Logic4True00I47Corelib4Init5Logic2eq00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees6s_usedC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees6x_rootK47Corelib4Init5Logic4True01K47Corelib4Init5Logic2eq01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel:GtUsedBits9PreUsedOkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libDubsan_halts_any_exit4Spec8PngModel8Inftrees6it_pre".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ######################################################################### *)
(* 1.  [s_used] STARTS AT THE ROOT BLOCK                                      *)
(* ######################################################################### *)

(** Forward form, and TYPE-GENERIC — the initialisation does not look at [ty], so this
    serves the DISTS build too.  Same direction as [PreLensOk]: a predicate on the
    result, with a consumer rewriting its own equation in, rather than an inversion. *)
Definition PreUsedOk (r : ItPre) : Prop :=
  match r with
  | PreGo c st => s_used st = Z.shiftl 1 (x_root c)
  | _ => True
  end.

Lemma pre_used_ok : forall ty lens codes root0 t0,
  PreUsedOk (it_pre ty lens codes root0 t0).
Proof.
  ltac2:(KReplay.run1 (kr_t_GtUsedBits ()) [] "p%1p%2p'2g0000S10g000NS11Q10Q10g001gg003@S12g003]S13g005@S14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14Q14g005_O1O1O1O1O1O1O1O1O1O1O1O1O1O1S15O1S16g006>S17g007^S18g009?S19f2O1g009_S1:f3g00:=S1;O4S1<O3Q1:O2S1=g00;WS1>Q1>g00<7S1?p-0Q1>Q1?f0g00=WS1@g00?7S1AQ1Af2Q1:g00@Pg00AlS1Bg00BJS1CQ1CQ1CQ1CQ1CQ1Cg00BoS1DO1O1O1O1O1O1S1EO1Q1BQ1DO1Q1:O3S1FO3Q1BQ1DO1Q1FO3O1g00CTS1GQ10Q1?g00D6S1HQ16Q1BQ1DO1Q1BQ1DO1Q18Q19f4O1Q1:f5Q1;O4O4Q1>Q1?g00EWS1If7f0Q13Q16Q17Q18Q19f5O1Q1:f6Q1;O4S1JO3S1KO3g00G=S1LQ1>Q1?g00H]S1Mf7g00J?S1NQ1BQ1DO1Q1>Q10g00J_S1OQ1>Q10Q1OQ1Kf4O2Q1Kf4n0100000020000S1Pg00K<S1QQ14Q16O1S1RQ1BQ1DO1Q1KQ1JO4S1SO2Q1SQ1Pn0100000020101S1TO2S1UO2g00L_S1Vg00N?S1Wg00O_S1Xf7f5f6Q1TQ1Kg00Q?S1YQ1UQ1BQ1DO1O2g00Q\S1ZQ11Q11g00R9S1[Q19f5O1Q1:f6g00SYS1\Q15Q1BQ1DO1Q1Jg00U9Q1;Q1BQ1DO1Q1:O3S1]O4Q1;O5O3S1^Q1>Q11Q12f7g00VRS1_O2S1`g00X2S1aQ1>Q11Q12f7g00YPS1bO2S1cg00[1S1dQ1^n0100000020000n0100000020001Q1>Q11Q1`g00\OS1eQ1>Q11Q1cg00]lS1fQ1^n0100000020000n0100000020001Q1>Q10Q1`Q1Bg00_IS1gQ1CQ1EO1O1O1S1hQ1>Q10Q1cQ1:Q1BQ1CQ1CQ1gQ1CQ1DO1O1O1O1O1S1in0100000020000n0100000020000O:g00_nS1jQ1:Q1:Q1SQ1:Q1TQ1:Q1BQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1gQ1DO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1kQ1UQ1SQ1Jf3O;O2n0100000020001n0100000020001Q1Li201xi213lftn10112000021112100n0100000020001g00aMS1lQ1lQ1lg00aiS1mQ10g00bCS1nf0O1Q1NQ1BQ1DO1g00cbS1of1O1O2O3S1pi221ri231ti241ci252stn01122000400101230020124125f0g00eAS1qQ1HQ16Q1BQ1DO1Q1BQ1DO1Q18Q19f3O1Q1:f4Q1;O4S1rO4Q1GQ10O1Q1GQ10Q1?p-0Q1GQ10Q1?f0Q1>Q1?Q1If8f0Q13Q16Q17Q18Q19f6O1Q1:f7Q1;O4S1sO3S1tO3S1uQ1LQ1>Q1?Q1Mf8Q1NQ1BQ1DO1Q1>Q10Q1OQ1>Q10Q1OQ1tf5O2Q1tf5n0100000020000S1vQ1QQ1RQ1BQ1DO1Q1tQ1sO4S1wO2Q1wQ1vn0100000020101S1xO2S1yO2Q1VQ1WQ1Xf8f6f7Q1xQ1tQ1YQ1yQ1BQ1DO1O2Q1ZQ11Q11Q1[Q19f6O1Q1:f7Q1\Q15Q1BQ1DO1Q1sQ1]O4Q1;O5O3S1zQ1>Q11Q12f8Q1_O2S1{Q1aQ1>Q11Q12f8Q1bO2S1|Q1dQ1zn0100000020000n0100000020001Q1>Q11Q1{Q1eQ1>Q11Q1|Q1fQ1zn0100000020000n0100000020001Q1>Q10Q1{Q1hQ1>Q10Q1|Q1:Q1in0100000020000n0100000020000O:Q1jQ1:Q1:Q1wQ1:Q1xQ1:Q1kQ1yQ1wQ1sf4O;O2n0100000020001n0100000020001Q1Ln10112000021112100Q1lQ1lQ1lQ1pn01122000400101230020124125f0Q10Q1uQ1>Q1>Q1?p-0Q1>Q1?f0Q1LQ1>Q1?Q1Mf:Q1NQ1BQ1DO1Q1>Q10Q1OQ1>Q10Q1OQ13Q16Q17Q18Q19f8O1Q1:f9Q1;O4S1}O3S1~f7O2Q1~f7n0100000020000S20Q1QQ1RQ1BQ1DO1Q1~Q1}O4S21O2Q21Q20n0100000020101S22O2S23O2Q1VQ1WQ1Xf:f8f9Q22Q1~Q1YQ23Q1BQ1DO1O2Q1ZQ11Q11Q1[Q19f8O1Q1:f9Q1\Q15Q1BQ1DO1Q1}Q1]O4Q1;O5O3S24Q1>Q11Q12f:Q1_O2S25Q1aQ1>Q11Q12f:Q1bO2S26Q1dQ24n0100000020000n0100000020001Q1>Q11Q25Q1eQ1>Q11Q26Q1fQ24n0100000020000n0100000020001Q1>Q10Q25Q1hQ1>Q10Q26Q1:Q1in0100000020000n0100000020000O:S27Q1jQ1:Q1:Q21Q1:Q22Q1:Q1kQ23Q21Q1}f6O;S28O2n0100000020001n0100000020001Q1lQ1lQ1lQ1pn01122000400101230020124125f0Q1qQ1Mf9Q1NQ1BQ1DO1Q1>Q10Q1OQ1>Q10Q1OQ13Q16Q17Q18Q19f7O1Q1:f8Q1;O4S29O3S2:f6O2Q2:f6n0100000020000S2;Q1QQ1RQ1BQ1DO1Q2:Q29O4S2<O2Q2<Q2;n0100000020101O2O2Q1>Q1>Q1?p-0Q1>Q1?f0Q1VQ1WQ1Xf;f9f:Q1>Q10Q1OQ1>Q10Q1OQ13Q16Q17Q18Q19f9O1Q1:f:Q1;O4S2=O3S2>f8O2Q2>f8n0100000020000S2?Q1QQ1RQ1BQ1DO1Q2>Q2=O4S2@O2Q2@Q2?n0100000020101S2AQ2>Q1YQ1NQ1BQ1DO1Q2AO2S2BQ1BQ1DO1O2Q1ZQ11Q11Q1[Q19f9O1Q1:f:Q1\Q15Q1BQ1DO1Q2=Q1]O4Q1;O5O3S2CQ1>Q11Q12f;Q1_O2S2DQ1aQ1>Q11Q12f;Q1bO2S2EQ1dQ2Cn0100000020000n0100000020001Q1>Q11Q2DQ1eQ1>Q11Q2EQ1fQ2Cn0100000020000n0100000020001Q1>Q10Q2DQ1hQ1>Q10Q2EQ1:Q1in0100000020000n0100000020000O:Q1jQ1:Q1:Q2@Q1:Q2AQ1:Q1kQ2BQ2@Q2=f7O;O2n0100000020001Q1lQ1lQ1lQ1pn01122000400101230020124125f0Q1qg00e]Q10Q23O2Q1mQ10Q1nQ28O1Q1NQ1BQ1DO1Q1oQ27O1O2O3ei261bn0112601020001pB2126n0112601020001pB2126pB0121f0O1Q1qi271oi281zn10112701021112800pB2127n0112601020001pB2126Q1?p-0Q1>Q1?Q1=Q1@Q1AQ1Af0Q1:Q1FO3Q1BQ1DO1Q1FO3O1Q1GQ10Q1?Q1HQ16Q1BQ1DO1Q1BQ1DO1Q1<O4Q1>Q1?Q1If5f0Q13Q16Q17Q1rO3S2FO3Q1LQ1>Q1?Q1Mf5Q1NQ1BQ1DO1Q1>Q10Q1OQ1>Q10Q1OQ2Ff2O2Q2Ff2n0100000020000S2GQ1QQ1RQ1BQ1DO1Q2FQ1rO4S2HO2Q2HQ2Gn0100000020101S2IO2S2JO2Q1VQ1WQ1Xf5f3f4Q2IQ2FQ1YQ2JQ1BQ1DO1O2Q1ZQ11Q11Q1[Q19f3O1Q1:f4Q1\Q15Q1BQ1DO1Q1rQ1]O4Q1;O5O3S2KQ1>Q11Q12f5Q1_O2S2LQ1aQ1>Q11Q12f5Q1bO2S2MQ1dQ2Kn0100000020000n0100000020001Q1>Q11Q2LQ1eQ1>Q11Q2MQ1fQ2Kn0100000020000n0100000020001Q1>Q10Q2LQ1hQ1>Q10Q2MQ1:Q1in0100000020000n0100000020000O:Q1jQ1:Q1:Q2HQ1:Q2IQ1:Q1kQ2JQ2HQ1rf1O;O2n0100000020001n0100000020001Q1Ln10112000021112100n0100000020001Q1lQ1lQ1lQ1pn01122000400101230020124125eg00f7g00g[f4f3f2f1f0O5O1ei292t0pB0129i2:5root0pB012:i2;5codespB012;i2<4lenspB012<i2=2typB012=o").
Qed.

Lemma pre_used_go : forall ty lens codes root0 t0 c st,
  it_pre ty lens codes root0 t0 = PreGo c st ->
  s_used st = Z.shiftl 1 (x_root c).
Proof.
  intros ty lens codes root0 t0 c st H.
  pose proof (pre_used_ok ty lens codes root0 t0) as HP. rewrite H in HP. exact HP.
Qed.

(* ######################################################################### *)
(* 2.  AND NEVER DECREASES                                                    *)
(* ######################################################################### *)

(** The state a step carries, FORWARD, because [injection] on an [ItStep]
    equality is very slow — the record's fields carry whole
    [it_fill] and [it_subsz] calls.  Nothing below inverts a step result. *)
Definition step_st (r : ItStep) (d : ItSt) : ItSt :=
  match r with ItCont s => s | ItBreak s => s | ItOverflow _ => d end.

(** [it_step] either keeps [s_used] or adds [2 ^ curr'] to it, and a shift of 1 is
    never negative — so monotonicity needs NO side condition at all, not even a bound
    on the sub-table width.  That is the one place in this loop where the arbitrary
    width is harmless. *)
Lemma used_mono_step : forall c st, s_used st <= s_used (step_st (it_step c st) st).
Proof.
  intros c st. unfold it_step. cbv zeta.
  destruct (Z.eqb (zset (s_count st) (s_len st) (s_count st (s_len st) - 1) (s_len st)) 0
            && Z.eqb (s_len st) (x_max c)) eqn:Ebrk;
    [cbn [step_st s_used]; lia|].
  destruct ((Z.ltb (x_root c) _) && negb (Z.eqb _ (s_low st))) eqn:Esub.
  - destruct (it_enough (x_type c) _) eqn:Eover; [cbn [step_st s_used]; lia|].
    cbn [step_st s_used].
    (* the added term is [Z.shiftl 1 curr'] whatever [curr'] is; pull it out of the
       GOAL rather than spelling the [it_subsz] application, which no placeholder can
       infer and which would go stale if the let-order changed *)
    match goal with
    | |- _ <= _ + ?x => assert (0 <= x) by (apply Z.shiftl_nonneg; lia)
    end.
    lia.
  - cbn [step_st s_used]. lia.
Qed.

Lemma used_mono_loop_break : forall n c st st',
  it_loop n c st = Some (ItBreak st') -> s_used st <= s_used st'.
Proof.
  induction n as [|n IH]; intros c st st' H; cbn [it_loop] in H; [discriminate|].
  (* [destruct ... eqn:] already substitutes in any hypothesis mentioning the term, so
     the monotonicity fact is posed AFTER the case split and rewritten there — posing it
     first and rewriting fails with "found no subterm", which reads as a missing fact
     rather than as an already-applied substitution. *)
  destruct (it_step c st) as [s|s|t] eqn:E.
  - assert (Hm : s_used st <= s_used s).
    { pose proof (used_mono_step c st) as H0.
      rewrite E in H0. cbn [step_st] in H0. exact H0. }
    apply (Z.le_trans _ (s_used s) _); [exact Hm | exact (IH c s st' H)].
  - assert (Hm : s_used st <= s_used s).
    { pose proof (used_mono_step c st) as H0.
      rewrite E in H0. cbn [step_st] in H0. exact H0. }
    injection H as H. subst s. exact Hm.
  - discriminate H.
Qed.

(* ######################################################################### *)
(* 3.  THE ANSWER TO (a)                                                      *)
(* ######################################################################### *)

(** THE ROOT BLOCK FITS INSIDE THE USED EXTENT, on every accepted call, for every
    table type, with no well-formedness premise.

    [o_bits] is [x_root c] on the loop-exit arm and [1] on the [max = 0] arm (where
    [o_used = 2] and [2 ^ 1 = 2]), so both accepted arms satisfy it and the error arms
    are excluded by [o_ret = 0]. *)
Theorem used_ge_root_block : forall ty lens codes root0 t0 out,
  it_model ty lens codes root0 t0 = Some out ->
  o_ret out = 0 ->
  2 ^ o_bits out <= o_used out.
Proof.
  intros ty lens codes root0 t0 out Hm Hret. unfold it_model in Hm.
  destruct (it_pre ty lens codes root0 t0) as [|t| |c st] eqn:E.
  - injection Hm as <-. cbn in Hret. lia.
  - injection Hm as <-. cbn. lia.
  - injection Hm as <-. cbn in Hret. lia.
  - destruct (it_loop (S (Z.to_nat codes)) c st) as [r|] eqn:Hl; [|discriminate].
    destruct r as [s|s|tt].
    + discriminate Hm.
    + injection Hm as <-. cbn [o_bits o_used].
      pose proof (pre_used_go ty lens codes root0 t0 c st E) as Hu.
      pose proof (used_mono_loop_break (S (Z.to_nat codes)) c st s Hl) as Hmono.
      rewrite Hu in Hmono. rewrite Z.shiftl_1_l in Hmono. exact Hmono.
    + injection Hm as <-. cbn in Hret. lia.
Qed.

(** Restated in the consumer's shape: the window needs an [n] with
    [2 ^ lenbits <= n <= nx].  For the LENS build the write-back offset is 0, so
    [nx = o_used], and this says the interval is non-empty with [2 ^ o_bits] itself as
    a witness. *)
Corollary window_interval_is_nonempty : forall ty lens codes root0 t0 out,
  it_model ty lens codes root0 t0 = Some out ->
  o_ret out = 0 ->
  exists n, 2 ^ o_bits out <= n <= o_used out.
Proof.
  intros ty lens codes root0 t0 out Hm Hret.
  exists (2 ^ o_bits out). split; [lia|].
  exact (used_ge_root_block ty lens codes root0 t0 out Hm Hret).
Qed.

(* ######################################################################### *)
(* 4.  THE ANSWER TO (b) IS NO, AND HERE IS THE CLAUSE                        *)
(* ######################################################################### *)

(** The consumer's second index-range clause, in [Inftrees] vocabulary and stated as a
    **Prop-former so it cannot be accidentally true**.  A sub-table pointer is an entry
    that [InflateFast.lc_chains] classifies as a chain (op nonzero, bit 4 clear, bit 6
    clear); its [c_val] is the index the decode jumps to.

    **NOT PROVED HERE.**  What it needs is the "next points into the
    allocated region" clause of the fill-loop invariant — [s_next st + 2 ^ s_curr st <=
    s_used st] or similar.  [ItGTblCover.CovInv] carries
    [2 ^ x_root c <= s_next st] in its phase-2 disjunct, which is a LOWER bound on
    [s_next] and says nothing about [s_used] in either direction; and the two clauses
    proved for the width bound are about widths, not
    positions.  **So this is a third clause of the same invariant, not a corollary of
    anything proved here.** *)
Definition SubTblPointersBelowUsed : Prop :=
  forall ty lens codes root0 t0 out,
    it_model ty lens codes root0 t0 = Some out ->
    o_ret out = 0 ->
    forall i, 0 <= i < o_used out ->
      lc_chains (c_op (o_tbl out i)) = true ->
      0 <= c_val (o_tbl out i) < o_used out.

(** And the shape of the composition it would enable, so the consumer can see exactly
    what the missing clause buys and can cite this rather than re-deriving it.  Note
    the [n = o_used] instantiation: at [n = 2 ^ o_bits] the clause would be FALSE, since
    a pointer's target deliberately points ABOVE the root block — which is the reason
    the consumer's [n] cannot be the root size. *)
Theorem pointers_below_used_gives_the_clause :
  SubTblPointersBelowUsed ->
  forall ty lens codes root0 t0 out,
    it_model ty lens codes root0 t0 = Some out ->
    o_ret out = 0 ->
    forall i, 0 <= i < o_used out ->
      lc_chains (c_op (o_tbl out i)) = true ->
      0 <= c_val (o_tbl out i) < o_used out.
Proof. intros H ty lens codes root0 t0 out. apply H. Qed.

Print Assumptions pre_used_ok.
Print Assumptions pre_used_go.
Print Assumptions used_mono_step.
Print Assumptions used_mono_loop_break.
Print Assumptions used_ge_root_block.
Print Assumptions window_interval_is_nonempty.
Print Assumptions pointers_below_used_gives_the_clause.
