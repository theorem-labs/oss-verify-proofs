(* SPDX-License-Identifier: MIT *)
(** * OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.GtItTotal — [it_model] never hits
      its fuel

    [Inftrees.v]'s own note on the fuel bound states the split: [it_step_decreases]
    gives "every fall-through trip does [sym++], so [S codes] bounds the trip
    count", and names the OPEN half — "[sym] cannot reach [codes] without the
    loop having taken [ItBreak]" — as needing the Kraft/count facts, with no
    home.  This file is that home.

    The count facts are Qed in [ItGTblSortWin]:
    [sw_places] (each offs-window of the sorted work array holds
    exactly the symbols of its length), [sw_window_exists] (the windows tile
    [[0, N)]), the offs step/monotonicity algebra, and the findmax/findmin
    scan specs.  What this file adds is the LOOP-side invariant: the trip
    cursor [s_sym] walks the windows left to right, [s_count] is the suffix
    histogram, and the walk's last trip — position [N-1], which sits in
    [max]'s window because the windows above [max] are empty — fires the
    [ItBreak] condition.  Fuel [S (Z.to_nat codes)] then suffices because
    [N <= codes] (each counted symbol is one of the [codes] inputs).

    PREMISE: [0 <= lens i <= 15] on the [codes] inputs — [sw_places]'s own
    premise.  Every caller has it structurally: [inflate.c]'s three call
    sites build [lens] from 3-bit reads (LENLENS), decoded code-lengths
    clamped at 15 (CODELENS), or fixed tables.  No [it_wf] is needed. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import Base Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require Import ItGTblSortWin.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_GtItTotal () := "I47Corelib7Numbers7BinNums1Z00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zarrC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4ztblC56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal;LensBoundedC56Stdlib6ZArith6BinInt1Z3eqbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findmaxK47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7MAXBITSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_countC56Stdlib6ZArith6BinInt1Z6to_natC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base5zzeroI47Corelib4Init9Datatypes4bool00K47Corelib4Init5Logic2eq01I47Corelib4Init5Logic2eq00I:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre00K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre02C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4tsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base7mkCodeTK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init9Datatypes6option00C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8it_kraftC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees=it_incompleteK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees9it_enoughC56Stdlib6ZArith6BinInt1Z6shiftlC56Stdlib6ZArith6BinInt1Z3ltbC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees:it_findminK:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre03K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItPre04K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5ItCtx01C56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init9Datatypes3sndC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_sortC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7it_offsC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel4Base4zsetC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7CT_LENSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5lbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees8CT_DISTSC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5dbaseC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4lextC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4dextK47Corelib7Numbers7BinNums8positive01K:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees4ItSt01I47Corelib4Init5Logic4True00I89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal6TotInv00K47Corelib4Init9Datatypes4bool01K47Corelib4Init5Logic4True01K47Corelib4Init9Datatypes4bool02I47Corelib4Init5Logic3and00C47Corelib4Init5Logic3notC56Stdlib6ZArith6BinInt1Z7eqb_neqC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin6sw_cntC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin=sw_cnt_nonnegC47Corelib4Init5Logic8eq_ind_rC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin=sw_findmax_15C56Stdlib6ZArith6BinInt1Z2ltI47Corelib4Init5Logic2or00C47Corelib4Init5Logic9False_indK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op205K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op203K47Corelib4Init9Datatypes6option02K46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundC46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic5False00C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin=sw_findmin_16K46Stdlib9micromega5Tauto8GFormula03C56Stdlib6ZArith6BinInt1Z3maxC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal>findmin_resultK47Corelib4Init5Logic3and01K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t01C89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotalCsw_offs_zero_prefixC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin7sw_offsK89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal6TotInv01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_lensC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit=ItGTblSortWin7sw_workC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6x_workC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5x_maxC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_symC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees5s_lenC47Corelib4Init5Logic6eq_indC56Stdlib6ZArith6BinInt1Z3addK46Stdlib9micromega7EnvRing5PExpr03C56Stdlib6ZArith6BinInt1Z8ltb_specI47Corelib4Init9Datatypes8BoolSpec00C56Stdlib6ZArith6BinInt1Z8eqb_specI47Corelib4Init9Datatypes7reflect00K46Stdlib9micromega7EnvRing5PExpr04C:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees7s_countC89OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit9GtItTotal8PreTotOkC:9OSSVerify6Proofs4zlib?compress_fuzzer3libCasan_halts_any_exit4Spec8PngModel8Inftrees6it_pre".
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

Definition LensBounded (lens : zarr) (codes : Z) : Prop :=
  forall i, 0 <= i < codes -> 0 <= lens i <= 15.

(* ######################################################################### *)
(* 1.  The histogram sums to at most [codes]                                  *)
(* ######################################################################### *)

Definition sumc (cnt : zarr) : Z :=
  cnt 1 + cnt 2 + cnt 3 + cnt 4 + cnt 5 + cnt 6 + cnt 7 + cnt 8
  + cnt 9 + cnt 10 + cnt 11 + cnt 12 + cnt 13 + cnt 14 + cnt 15.

Lemma sumc_zset_out : forall cnt k v,
  ~ (1 <= k <= 15) -> sumc (zset cnt k v) = sumc cnt.
Proof.
  intros cnt k v Hk. unfold sumc, zset.
  repeat match goal with
         | |- context[if Z.eqb ?a k then _ else _] =>
             destruct (Z.eqb_spec a k); [lia|]
         end.
  reflexivity.
Qed.

Lemma sumc_zset_in : forall cnt k v,
  1 <= k <= 15 -> sumc (zset cnt k v) = sumc cnt + (v - cnt k).
Proof.
  intros cnt k v Hk. unfold sumc, zset.
  assert (H : k = 1 \/ k = 2 \/ k = 3 \/ k = 4 \/ k = 5 \/ k = 6 \/ k = 7
              \/ k = 8 \/ k = 9 \/ k = 10 \/ k = 11 \/ k = 12 \/ k = 13
              \/ k = 14 \/ k = 15) by lia.
  clear Hk.
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  destruct H as [H|H]. { subst k. cbn [Z.eqb Pos.eqb]. lia. }
  subst k. cbn [Z.eqb Pos.eqb]. lia.
Qed.

Lemma sumc_zzero : sumc zzero = 0.
Proof. reflexivity. Qed.

Lemma sumc_le_codes_nat : forall n lens,
  (forall i, 0 <= i < Z.of_nat n -> 0 <= lens i <= 15) ->
  sumc (it_count n 0 lens zzero) <= Z.of_nat n.
Proof.
  induction n as [|n IH]; intros lens Hb.
  - cbn [it_count]. rewrite sumc_zzero. lia.
  - rewrite (count_snoc0 n lens zzero).
    assert (Hbn : 0 <= lens (Z.of_nat n) <= 15) by (apply Hb; lia).
    assert (Hprev : sumc (it_count n 0 lens zzero) <= Z.of_nat n)
      by (apply IH; intros i Hi; apply Hb; lia).
    destruct (Z.le_gt_cases 1 (lens (Z.of_nat n))) as [Hge1|Hlt1].
    + rewrite sumc_zset_in by lia. lia.
    + rewrite sumc_zset_out by lia. lia.
Qed.

Lemma sw_N_is_sumc : forall cnt, sw_offs cnt 15 + cnt 15 = sumc cnt.
Proof.
  intros cnt.
  pose proof (sw_offs_1 cnt) as O1.
  pose proof (sw_offs_step' cnt 1 2 ltac:(lia) eq_refl) as S1.
  pose proof (sw_offs_step' cnt 2 3 ltac:(lia) eq_refl) as S2.
  pose proof (sw_offs_step' cnt 3 4 ltac:(lia) eq_refl) as S3.
  pose proof (sw_offs_step' cnt 4 5 ltac:(lia) eq_refl) as S4.
  pose proof (sw_offs_step' cnt 5 6 ltac:(lia) eq_refl) as S5.
  pose proof (sw_offs_step' cnt 6 7 ltac:(lia) eq_refl) as S6.
  pose proof (sw_offs_step' cnt 7 8 ltac:(lia) eq_refl) as S7.
  pose proof (sw_offs_step' cnt 8 9 ltac:(lia) eq_refl) as S8.
  pose proof (sw_offs_step' cnt 9 10 ltac:(lia) eq_refl) as S9.
  pose proof (sw_offs_step' cnt 10 11 ltac:(lia) eq_refl) as S10.
  pose proof (sw_offs_step' cnt 11 12 ltac:(lia) eq_refl) as S11.
  pose proof (sw_offs_step' cnt 12 13 ltac:(lia) eq_refl) as S12.
  pose proof (sw_offs_step' cnt 13 14 ltac:(lia) eq_refl) as S13.
  pose proof (sw_offs_step' cnt 14 15 ltac:(lia) eq_refl) as S14.
  unfold sumc. lia.
Qed.

(** The tiled extent, and its bound. *)
Definition sw_N (lens : zarr) (codes : Z) : Z :=
  sw_offs (sw_cnt lens codes) 15 + sw_cnt lens codes 15.

Lemma sw_N_le_codes : forall lens codes,
  0 <= codes -> LensBounded lens codes -> sw_N lens codes <= codes.
Proof.
  intros lens codes Hc Hb. unfold sw_N. rewrite sw_N_is_sumc.
  unfold sw_cnt.
  pose proof (sumc_le_codes_nat (Z.to_nat codes) lens) as H.
  rewrite Z2Nat.id in H by lia.
  apply H. intros i Hi. apply Hb. lia.
Qed.

(* ######################################################################### *)
(* 2.  findmin characterisation, and the zero prefix of the offsets           *)
(* ######################################################################### *)

Lemma findmin_result : forall n m mx cnt,
  it_findmin n m mx cnt = mx
  \/ (m <= it_findmin n m mx cnt < mx /\ cnt (it_findmin n m mx cnt) <> 0).
Proof.
  induction n as [|n IH]; intros m mx cnt; cbn [it_findmin].
  - now left.
  - destruct (Z.geb m mx) eqn:Hge; [now left|].
    rewrite Z.geb_leb in Hge. apply Z.leb_gt in Hge.
    destruct (Z.eqb (cnt m) 0) eqn:Hz.
    + destruct (IH (m + 1) mx cnt) as [H|[H1 H2]]; [now left|].
      right. split; [lia | exact H2].
    + apply Z.eqb_neq in Hz. right. split; [lia | exact Hz].
Qed.

Lemma sw_offs_zero_prefix_nat : forall k cnt,
  1 + Z.of_nat k <= 15 ->
  (forall j, 1 <= j < 1 + Z.of_nat k -> cnt j = 0) ->
  sw_offs cnt (1 + Z.of_nat k) = 0.
Proof.
  induction k as [|k IH]; intros cnt Hle Hz.
  - apply sw_offs_1.
  - replace (1 + Z.of_nat (S k)) with ((1 + Z.of_nat k) + 1) by lia.
    rewrite (sw_offs_step' cnt (1 + Z.of_nat k) _ ltac:(lia) eq_refl).
    rewrite IH by (try lia; intros j Hj; apply Hz; lia).
    rewrite (Hz (1 + Z.of_nat k)) by lia. lia.
Qed.

Lemma sw_offs_zero_prefix : forall cnt l,
  1 <= l <= 15 ->
  (forall j, 1 <= j < l -> cnt j = 0) ->
  sw_offs cnt l = 0.
Proof.
  intros cnt l Hl Hz.
  replace l with (1 + Z.of_nat (Z.to_nat (l - 1))) by lia.
  apply sw_offs_zero_prefix_nat; [lia|].
  intros j Hj. apply Hz. lia.
Qed.

(* ######################################################################### *)
(* 3.  Window geometry: what sits just past a finished window                 *)
(* ######################################################################### *)

(** When the cursor steps off the end of [len]'s window and lands in some
    window [l'], that window starts EXACTLY there, is strictly to the right,
    and every window in between is empty. *)
Lemma window_after : forall cnt len s l',
  (forall i, 1 <= i <= 15 -> 0 <= cnt i) ->
  1 <= len <= 15 -> 1 <= l' <= 15 ->
  s = sw_offs cnt len + cnt len ->
  sw_offs cnt l' <= s < sw_offs cnt l' + cnt l' ->
  len < l' /\ sw_offs cnt l' = s /\ (forall l, len < l < l' -> cnt l = 0).
Proof.
  intros cnt len s l' Hnn Hlen Hl' Hs Hw.
  assert (Hlt : len < l').
  { destruct (Z.lt_ge_cases len l') as [H|H]; [exact H|]. exfalso.
    destruct (Z.eqb_spec l' 15) as [->|Hne].
    - (* l' = 15 <= len <= 15, so len = 15 and s = off 15 + cnt 15 *)
      assert (len = 15) by lia. subst len. lia.
    - destruct (Z.eqb_spec l' len) as [->|Hne2]; [lia|].
      pose proof (sw_offs_step' cnt l' (l' + 1) ltac:(lia) eq_refl) as St.
      pose proof (sw_offs_mono cnt (l' + 1) len Hnn ltac:(lia) ltac:(lia)) as Hm.
      pose proof (Hnn len Hlen). lia. }
  assert (Hlen14 : len <= 14) by lia.
  pose proof (sw_offs_step' cnt len (len + 1) ltac:(lia) eq_refl) as Snext.
  assert (Heq : sw_offs cnt l' = s).
  { pose proof (sw_offs_mono cnt (len + 1) l' Hnn ltac:(lia) ltac:(lia)) as Hm.
    lia. }
  split; [exact Hlt|]. split; [exact Heq|].
  intros l Hl.
  pose proof (sw_offs_step' cnt l (l + 1) ltac:(lia) eq_refl) as Sl.
  pose proof (sw_offs_mono cnt (len + 1) l Hnn ltac:(lia) ltac:(lia)) as Hm1.
  pose proof (sw_offs_mono cnt (l + 1) l' Hnn ltac:(lia) ltac:(lia)) as Hm2.
  pose proof (Hnn l ltac:(lia)). lia.
Qed.

(* ######################################################################### *)
(* 4.  The loop invariant                                                     *)
(* ######################################################################### *)

(** The trip cursor [s_sym] sits inside [s_len]'s window of the sorted work
    array, and [s_count] is the SUFFIX histogram: exhausted below the cursor's
    window, partially consumed at it, untouched above. *)
Record TotInv (lens : zarr) (codes : Z) (c : ItCtx) (st : ItSt) : Prop := mkTotInv {
  ti_lens : x_lens c = lens;
  ti_work : x_work c = sw_work lens codes;
  ti_max  : x_max c = it_findmax 15%nat MAXBITS (sw_cnt lens codes);
  ti_mx   : 1 <= x_max c <= 15;
  ti_sym  : 0 <= s_sym st;
  ti_len  : 1 <= s_len st <= 15;
  ti_cur  : sw_offs (sw_cnt lens codes) (s_len st) <= s_sym st
            < sw_offs (sw_cnt lens codes) (s_len st) + sw_cnt lens codes (s_len st);
  ti_cnt  : forall l, 1 <= l <= 15 ->
            s_count st l
            = (if Z.ltb l (s_len st) then 0
               else if Z.eqb l (s_len st)
                    then sw_cnt lens codes l
                         - (s_sym st - sw_offs (sw_cnt lens codes) l)
                    else sw_cnt lens codes l)
}.

Lemma ti_sym_lt_N : forall lens codes c st,
  TotInv lens codes c st -> s_sym st < sw_N lens codes.
Proof.
  intros lens codes c st [Hl Hw Hm HmR Hs Hlen Hcur Hcnt]. unfold sw_N.
  pose proof (sw_cnt_nonneg lens codes) as Hnn0.
  assert (Hnn : forall i, 1 <= i <= 15 -> 0 <= sw_cnt lens codes i)
    by (intros; apply Hnn0).
  destruct (Z.eqb_spec (s_len st) 15) as [Heq|Hne]; [rewrite Heq in Hcur; lia|].
  pose proof (sw_offs_step' (sw_cnt lens codes) (s_len st) (s_len st + 1)
                ltac:(lia) eq_refl) as St.
  pose proof (sw_offs_mono (sw_cnt lens codes) (s_len st + 1) 15 Hnn
                ltac:(lia) ltac:(lia)) as Hm15.
  pose proof (Hnn 15 ltac:(lia)). lia.
Qed.

(** The current length never exceeds the scan's max: its window is nonempty,
    and the counts above [max] are all zero. *)
Lemma ti_len_le_max : forall lens codes c st,
  TotInv lens codes c st -> s_len st <= x_max c.
Proof.
  intros lens codes c st INV.
  destruct INV as [Hl Hw Hm HmR Hs Hlen Hcur Hcnt].
  destruct (Z.le_gt_cases (s_len st) (x_max c)) as [H|H]; [exact H|]. exfalso.
  pose proof (proj1 (sw_findmax_15 (sw_cnt lens codes))) as Hz.
  rewrite <- Hm in Hz.
  assert (Hz0 : sw_cnt lens codes (s_len st) = 0)
    by (apply Hz; unfold MAXBITS; lia).
  lia.
Qed.

(** The max window is nonempty. *)
Lemma ti_cnt_max_pos : forall lens codes c st,
  TotInv lens codes c st -> 1 <= sw_cnt lens codes (x_max c).
Proof.
  intros lens codes c st INV.
  pose proof (ti_max _ _ _ _ INV) as Hm.
  pose proof (ti_mx _ _ _ _ INV) as HmR.
  pose proof (sw_cnt_nonneg lens codes (x_max c)) as Hnn.
  destruct (proj2 (sw_findmax_15 (sw_cnt lens codes))) as [H0|[_ Hne]];
    rewrite <- Hm in *; lia.
Qed.

(* ######################################################################### *)
(* 5.  One trip preserves it                                                  *)
(* ######################################################################### *)

(** All the arithmetic of a fall-through trip, over the three fields the
    invariant reads.  [st'] is abstract so both [ItCont] records of
    [it_step] (sub-table and plain) discharge with the same lemma. *)
Lemma tot_advance : forall lens codes c st st',
  0 <= codes -> LensBounded lens codes ->
  TotInv lens codes c st ->
  (Z.eqb (s_count st (s_len st) - 1) 0 && Z.eqb (s_len st) (x_max c)) = false ->
  s_sym st' = s_sym st + 1 ->
  s_len st' = (if Z.eqb (s_count st (s_len st) - 1) 0
               then x_lens c (x_work c (s_sym st + 1)) else s_len st) ->
  s_count st' = zset (s_count st) (s_len st) (s_count st (s_len st) - 1) ->
  TotInv lens codes c st'.
Proof.
  intros lens codes c st st' Hc Hb INV Ebrk Hsym' Hlen' Hcnt'.
  pose proof (ti_len_le_max _ _ _ _ INV) as Hlemax.
  pose proof (ti_cnt_max_pos _ _ _ _ INV) as Hmaxpos.
  destruct INV as [Hl Hw Hm HmR Hs Hlen Hcur Hcnt].
  set (cnt := sw_cnt lens codes) in *.
  pose proof (sw_cnt_nonneg lens codes) as Hnn0.
  assert (Hnn : forall i, 1 <= i <= 15 -> 0 <= cnt i) by (intros; apply Hnn0).
  assert (Hself : s_count st (s_len st)
                  = cnt (s_len st) - (s_sym st - sw_offs cnt (s_len st))).
  { rewrite (Hcnt (s_len st) Hlen).
    rewrite Z.ltb_irrefl, Z.eqb_refl. reflexivity. }
  destruct (Z.eqb_spec (s_count st (s_len st) - 1) 0) as [Hhit|Hmiss].
  - (* window exhausted; the break case is excluded, so s_len < max *)
    assert (Hnmax : s_len st <> x_max c).
    { intros Habs. rewrite Habs in Ebrk.
      rewrite (proj2 (Z.eqb_eq _ _) eq_refl) in Ebrk.
      cbn in Ebrk. discriminate Ebrk. }
    assert (Hsymend : s_sym st = sw_offs cnt (s_len st) + cnt (s_len st) - 1)
      by lia.
    assert (Hltmax : s_len st < x_max c) by lia.
    (* sym+1 lands at off (s_len + 1), which is inside [0, N) *)
    assert (Hs1 : s_sym st + 1 = sw_offs cnt (s_len st) + cnt (s_len st)) by lia.
    assert (HsltN : s_sym st + 1 < sw_N lens codes).
    { unfold sw_N. fold cnt.
      destruct (Z.eqb_spec (x_max c) 15) as [Hmx15|Hmxne].
      - (* off(len+1) <= off(max) < off(max)+cnt(max) = N *)
        pose proof (sw_offs_step' cnt (s_len st) (s_len st + 1)
                      ltac:(lia) eq_refl) as St.
        pose proof (sw_offs_mono cnt (s_len st + 1) 15 Hnn
                      ltac:(lia) ltac:(lia)) as Hm15.
        rewrite Hmx15 in Hmaxpos. lia.
      - pose proof (sw_offs_step' cnt (s_len st) (s_len st + 1)
                      ltac:(lia) eq_refl) as St.
        pose proof (sw_offs_mono cnt (s_len st + 1) (x_max c) Hnn
                      ltac:(lia) ltac:(lia)) as HmA.
        pose proof (sw_offs_step' cnt (x_max c) (x_max c + 1)
                      ltac:(lia) eq_refl) as Stm.
        pose proof (sw_offs_mono cnt (x_max c + 1) 15 Hnn
                      ltac:(lia) ltac:(lia)) as HmB.
        pose proof (Hnn 15 ltac:(lia)). lia. }
    (* which window holds sym+1 *)
    destruct (sw_window_exists lens codes (s_sym st + 1) Hc Hb
                ltac:(unfold sw_N in HsltN; lia)) as (l' & Hl'r & Hl'w).
    fold cnt in Hl'w.
    assert (Hplace : lens (sw_work lens codes (s_sym st + 1)) = l')
      by (apply sw_places; try assumption; lia).
    destruct (window_after cnt (s_len st) (s_sym st + 1) l' Hnn Hlen Hl'r
                Hs1 Hl'w) as (Hgt & Hoff' & Hmid).
    constructor; try assumption.
    + lia.
    + (* ti_len *)
      rewrite Hlen'. cbv iota.
      rewrite Hl, Hw, Hplace. lia.
    + (* ti_cur *)
      rewrite Hlen', Hsym'. cbv iota.
      rewrite Hl, Hw, Hplace. fold cnt. lia.
    + (* ti_cnt *)
      intros l Hlr. rewrite Hcnt', Hlen', Hsym'. cbv iota.
      rewrite Hl, Hw, Hplace.
      destruct (Z.eqb_spec l (s_len st)) as [->|Hne].
      * rewrite zset_same. fold cnt.
        rewrite (proj2 (Z.ltb_lt _ _) Hgt). lia.
      * rewrite (zset_other _ _ _ _ Hne). rewrite (Hcnt l Hlr). fold cnt.
        destruct (Z.ltb_spec l (s_len st)) as [Hlt|Hge].
        { rewrite (proj2 (Z.ltb_lt l l') ltac:(lia)). reflexivity. }
        destruct (Z.ltb_spec l l') as [Hlt'|Hge'].
        { (* s_len < l < l': the empty middle *)
          assert (Hz : cnt l = 0) by (apply Hmid; lia).
          rewrite (proj2 (Z.eqb_neq l (s_len st)) Hne).
          destruct (Z.eqb_spec l l') as [->|_]; lia. }
        destruct (Z.eqb_spec l l') as [->|Hne'].
        { rewrite (proj2 (Z.eqb_neq l' (s_len st)) ltac:(lia)). lia. }
        { rewrite (proj2 (Z.eqb_neq l (s_len st)) Hne). lia. }
  - (* same window, one more consumed *)
    constructor; try assumption.
    + lia.
    + rewrite Hlen'. cbv iota. exact Hlen.
    + rewrite Hlen', Hsym'. cbv iota. fold cnt.
      lia.
    + intros l Hlr. rewrite Hcnt', Hlen', Hsym'. cbv iota.
      destruct (Z.eqb_spec l (s_len st)) as [->|Hne].
      * rewrite zset_same. rewrite Z.ltb_irrefl. fold cnt. lia.
      * rewrite (zset_other _ _ _ _ Hne). rewrite (Hcnt l Hlr). fold cnt.
        destruct (Z.ltb_spec l (s_len st)) as [_|_]; [reflexivity|].
        rewrite (proj2 (Z.eqb_neq l (s_len st)) Hne). reflexivity.
Qed.

(** Wiring [tot_advance] to [it_step]'s two [ItCont] shapes ([GtUsedBits.
    used_mono_step]'s destruct style: underscores, never [injection]). *)
Lemma tot_step : forall lens codes c st,
  0 <= codes -> LensBounded lens codes ->
  TotInv lens codes c st ->
  match it_step c st with
  | ItCont st' => TotInv lens codes c st' /\ s_sym st' = s_sym st + 1
  | _ => True
  end.
Proof.
  intros lens codes c st Hc Hb INV.
  unfold it_step. cbv zeta.
  destruct (Z.eqb (zset (s_count st) (s_len st) (s_count st (s_len st) - 1) (s_len st)) 0
            && Z.eqb (s_len st) (x_max c)) eqn:Ebrk; [exact I|].
  rewrite zset_same in Ebrk.
  destruct ((Z.ltb (x_root c) _) && negb (Z.eqb _ (s_low st))) eqn:Esub.
  - destruct (it_enough (x_type c) _) eqn:Eov; [exact I|].
    rewrite !zset_same.
    split.
    + apply (tot_advance lens codes c st _ Hc Hb INV Ebrk); reflexivity.
    + reflexivity.
  - rewrite !zset_same.
    split.
    + apply (tot_advance lens codes c st _ Hc Hb INV Ebrk); reflexivity.
    + reflexivity.
Qed.

(* ######################################################################### *)
(* 6.  The loop exits within its fuel                                         *)
(* ######################################################################### *)

Lemma tot_loop : forall f lens codes c st,
  0 <= codes -> LensBounded lens codes ->
  TotInv lens codes c st ->
  sw_N lens codes - s_sym st <= Z.of_nat f ->
  exists r, it_loop f c st = Some r
            /\ match r with ItCont _ => False | _ => True end.
Proof.
  induction f as [|f IH]; intros lens codes c st Hc Hb INV Hfuel.
  - exfalso. pose proof (ti_sym_lt_N _ _ _ _ INV). cbn [Z.of_nat] in Hfuel. lia.
  - cbn [it_loop].
    pose proof (tot_step lens codes c st Hc Hb INV) as HS.
    destruct (it_step c st) as [st'|st'|t] eqn:E.
    + destruct HS as [INV' Hsym'].
      apply (IH lens codes c st' Hc Hb INV').
      rewrite Hsym'. rewrite Nat2Z.inj_succ in Hfuel. lia.
    + exists (ItBreak st'). split; [reflexivity | exact I].
    + exists (ItOverflow t). split; [reflexivity | exact I].
Qed.

(* ######################################################################### *)
(* 7.  The entry state satisfies the invariant                                *)
(* ######################################################################### *)

Definition PreTotOk (lens : zarr) (codes : Z) (r : ItPre) : Prop :=
  match r with PreGo c st => TotInv lens codes c st | _ => True end.

Lemma pre_tot_ok : forall ty lens codes root0 t0,
  0 <= codes -> LensBounded lens codes ->
  PreTotOk lens codes (it_pre ty lens codes root0 t0).
Proof.
  ltac2:(KReplay.run1 (kr_t_GtItTotal ()) [] "p%1p%2p%3p%4p%5p'2g0000S10g000NS11Q10Q10g001fg003>S12g003ZS13f2O2g0048f4f3O2g005NS14g005kS15g007MS16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16Q16g007lS17O1O1O1S18O1S19O1S1:O1O1O1O1O1O1O1O1O1S1;O1S1<g008KS1=g009jS1>g00;JS1?f4O1Q13f5g00;jS1@O4S1AO3Q13O2S1Bg00=CS1Cg00=cS1DQ1Cf0O2g00>=S1EQ1CQ14Q15Q1<Q1=Q1>Q1?f5O1Q13f6Q1@O4S1FO3S1GQ13O2f0O3Q1CQ1EQ1CQ14Q15Q1<Q1=Q1>Q1?f7O1Q13f8Q1@O4S1HO3Q13O2f0O3g00>WS1Ip-0Q1CQ1If1g00@6S1Jg00AUS1KQ1Kf6Q13g00Bmg00DHS1Lg00DfS1MQ1MQ1MQ1MQ1MQ1Mg00EKS1NO1O1S1OO1S1PO1O1O1S1QO1Q1LQ1NO1Q13O3S1RO3Q1LQ1NO1Q1RO3O1g00F0S1SQ10Q1Ig00FRS1TQ1<Q1LQ1NO1Q1LQ1NO1Q1>Q1?f8O1Q13f9Q1@O4O4Q1CQ1Ig00H2S1Uf;f0Q15Q1<Q1=Q1>Q1?f9O1Q13f:Q1@O4S1VO3S1WO3g00IWS1XQ1CQ1Ig00K6S1Yf;g00LWS1ZQ1LQ1NO1Q1CQ10g00M7S1[Q1CQ10Q1[Q1Wf8O2Q1Wf8n0100000020000S1\g00MTS1]Q16Q1<O1S1^Q1LQ1NO1Q1WQ1VO4S1_O2Q1_Q1\n0100000020101S1`O2S1aO2g00O6S1bg00PUS1cg00R4S1df;f9f:Q1`Q1Wg00SSS1eQ1aQ1LQ1NO1O2g00T0S1fQ11Q11g00TMS1gQ1?f9O1Q13f:g00UlS1hQ1;Q1LQ1NO1Q1Vg00WKQ1@Q1LQ1NO1Q13O3S1iO4Q1@O5O3S1jQ1CQ11Q14f;g00XcS1kO2S1lg00ZBS1mQ1CQ11Q14f;g00[_S1nO2S1og00]?S1pQ1jn0100000020000n0100000020001Q1CQ11Q1lg00^\S1qQ1CQ11Q1og00`8S1rQ1jn0100000020000n0100000020001Q1CQ10Q1lQ1Lg00aTS1sQ1MQ1QO1O1O1S1tQ1CQ10Q1oQ13Q1LQ1MQ1MQ1sQ1MQ1NO1O1O1O1O1S1un0100000020000n0100000020000O:g00b9S1vQ13Q13Q1_Q13Q1`Q13Q1LQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1sQ1NO1O1O1S1wO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1xQ1aQ1_Q1Vf7O;O2n0100000020001n0100000020001Q1Xi201xi213lftn10112000021112100n0100000020001g00cWS1yQ1yQ1yg00d3S1zf;f:f1f0O4i221ri231ti241ci252stn01122000400101230020124125i263EmxpB1126f1Q1EQ1CQ14Q15Q1<Q1=Q1>Q1?f6O1Q13f7Q1@O4O3Q13O2S1{g00eFS1|O3g00efS1}pB0126Q1EQ1CQ1{g00fBS1~O3Q1TQ1<Q1LQ1NO1Q1LQ1NO1Q1HO4Q1SQ10O1Q1SQ10Q1Ip-0Q1SQ10Q1If0Q1CQ1IQ1Uf<f0Q15Q1<Q1=Q1>Q1?f:O1Q13f;Q1@O4S20O3S21O3S22Q1XQ1CQ1IQ1Yf<Q1ZQ1LQ1NO1Q1CQ10Q1[Q1CQ10Q1[Q21f9O2Q21f9n0100000020000S23Q1]Q1^Q1LQ1NO1Q21Q20O4S24O2Q24Q23n0100000020101S25O2S26O2Q1bQ1cQ1df<f:f;Q25Q21Q1eQ26Q1LQ1NO1O2Q1fQ11Q11Q1gQ1?f:O1Q13f;Q1hQ1;Q1LQ1NO1Q20Q1iO4Q1@O5O3S27Q1CQ11Q14f<Q1kO2S28Q1mQ1CQ11Q14f<Q1nO2S29Q1pQ27n0100000020000n0100000020001Q1CQ11Q28Q1qQ1CQ11Q29Q1rQ27n0100000020000n0100000020001Q1CQ10Q28Q1tQ1CQ10Q29Q13Q1un0100000020000n0100000020000O:Q1vQ13Q13Q24Q13Q25Q13Q1xQ26Q24Q20f8O;O2n0100000020001n0100000020001Q1Xn10112000021112100Q1yQ1yQ1yQ1zf<f;f1f0O4n01122000400101230020124125f0Q10Q22Q1CQ1CQ1Ip-0Q1CQ1If0Q1XQ1CQ1IQ1Yf>Q1ZQ1LQ1NO1Q1CQ10Q1[Q1CQ10Q1[Q15Q1<Q1=Q1>Q1?f<O1Q13f=Q1@O4S2:O3S2;f;O2Q2;f;n0100000020000S2<Q1]Q1^Q1LQ1NO1Q2;Q2:O4S2=O2Q2=Q2<n0100000020101S2>O2S2?O2Q1bQ1cQ1df>f<f=Q2>Q2;Q1eQ2?Q1LQ1NO1O2Q1fQ11Q11Q1gQ1?f<O1Q13f=Q1hQ1;Q1LQ1NO1Q2:Q1iO4Q1@O5O3S2@Q1CQ11Q14f>Q1kO2S2AQ1mQ1CQ11Q14f>Q1nO2S2BQ1pQ2@n0100000020000n0100000020001Q1CQ11Q2AQ1qQ1CQ11Q2BQ1rQ2@n0100000020000n0100000020001Q1CQ10Q2AQ1tQ1CQ10Q2BQ13Q1un0100000020000n0100000020000O:Q1vQ13Q13Q2=Q13Q2>Q13Q1xQ2?Q2=Q2:f:O;O2n0100000020001n0100000020001Q1yQ1yQ1yQ1zf?f>f1f0O4n01122000400101230020124125f0Q1}Q1Yf=Q1ZQ1LQ1NO1Q1CQ10Q1[Q1CQ10Q1[Q15Q1<Q1=Q1>Q1?f;O1Q13f<Q1@O4S2CO3S2Df:O2Q2Df:n0100000020000S2EQ1]Q1^Q1LQ1NO1Q2DQ2CO4S2FO2Q2FQ2En0100000020101O2O2Q1CQ1CQ1Ip-0Q1CQ1If0Q1bQ1cQ1df?f=f>Q1CQ10Q1[Q1CQ10Q1[Q15Q1<Q1=Q1>Q1?f=O1Q13f>Q1@O4S2GO3S2Hf<O2Q2Hf<n0100000020000S2IQ1]Q1^Q1LQ1NO1Q2HQ2GO4S2JO2Q2JQ2In0100000020101S2KQ2HQ1eQ1ZQ1LQ1NO1Q2KO2S2LQ1LQ1NO1O2Q1fQ11Q11Q1gQ1?f=O1Q13f>Q1hQ1;Q1LQ1NO1Q2GQ1iO4Q1@O5O3S2MQ1CQ11Q14f?Q1kO2S2NQ1mQ1CQ11Q14f?Q1nO2S2OQ1pQ2Mn0100000020000n0100000020001Q1CQ11Q2NQ1qQ1CQ11Q2OQ1rQ2Mn0100000020000n0100000020001Q1CQ10Q2NQ1tQ1CQ10Q2OQ13Q1un0100000020000n0100000020000O:Q1vQ13Q13Q2JQ13Q2KQ13Q1xQ2LQ2JQ2Gf;O;O2n0100000020001Q1yQ1yQ1yQ1zf@f?f1f0O4n01122000400101230020124125f0Q1}Q10Q10g00fbS2PQ1EQ1CQ14f1f0O2Q1~O3g00g=S2QQ1EQ10f2f1O3O1pB1000S2RQ2QQ1EQ10f1f0O3O1Q1EQ1CQ14f2f1O2Q1~O3S2SpB1000Q2SQ2QQ1EQ10f3f2O3O1pB1000g00gVf1f0O2f1n2001000000120000000i271ypB0127pB0120Q10Q10Q2RpB1127pB1120f0Q2HQ13f6O3Q2QQ1EQ10Q2HQ13O3O1Q1>Q1?f>O1Q13f?Q1@O4Q11Q1DQ11g00h7S2Tf@f?O2S2UO2Q1EQ11f0Q2UO3Q15Q1<Q1=f1O3Q10Q1]Q1^Q1LQ1NO1f0f2O4Q10g00iLfCfBO2Q10Q12Q13Q2TfDfCf0O3O2i281lpB1128Q10g00jhS2VQ11Q2TfEfDO2Q11Q12Q13f0f1O1O2i293cntpB0129f1f0O1f5f4O6pB0128Q10Q12Q13f5f0O1O2pB1128g00kFf5O1Q2PQ10Q2Pg00lbS2WQ15Q1<Q1=f6O3S2Xf0O2Q12f0Q1=O2S2YO2Q1EQ10f7f1O1Q13O3pB1000pB1128g00m>S2ZQ1EQ10Q15Q1<Q1=f5O3S2[Q13O3Q2PQ2PQ2WQ13Q2[O2Q12Q2[Q1=O2O2Q2QQ1EQ10f5Q2[O1Q13O3O1O2O2O2Q2PQ10Q2PQ2WQ15Q1<Q1=f7O3f0O2Q2YO2Q1EQ10f8f1O1Q13O3pB1000pB1128Q2ZQ1EQ10Q2XQ13O3Q2PQ2PQ2WQ13Q2XO2Q12Q2XQ1=O2O2Q2QQ1EQ10f6Q2XO1Q13O3O1O2O2Q1zfGfFQ1dfHfFfGQ1CQ10Q1[Q1CQ10Q1[f5fEO2f5fEn0100000020000S2\f4O2f4Q2\n0100000020000S2]f5Q1eQ1ZQ1LQ1NO1Q2]O2S2^Q1LQ1NO1O2Q1fQ11Q11Q1gQ1?fFO1Q13fGQ1hQ1;Q1LQ1NO1f7Q1iO4Q1@O5O3S2_Q1CQ11Q14fHQ1kO2S2`Q1mQ1CQ11Q14fHQ1nO2S2aQ1pQ2_n0100000020000n0100000020000Q1CQ11Q2`Q1qQ1CQ11Q2aQ1rQ2_n0100000020000n0100000020000Q1CQ10Q2`Q1tQ1CQ10Q2aQ13Q1un0100000020000n0100000020000O:Q1vQ13Q13f4Q13Q2]Q13Q1xQ2^f4f7fDO;O4f0Q10Q2PQ2WQ15Q1<Q1=f9O3S2bf0O2Q2YO2Q1EQ10f:f1O1Q13O3pB1000pB1128Q2ZQ1EQ10Q2bQ13O3Q2PQ2PQ2WQ13Q2bO2Q12Q2bQ1=O2O2Q2QQ1EQ10f9Q2bO1Q13O3O1O2O2Q2ZQ1EQ10f8Q13O3Q2PQ2PQ2WQ13f8O2Q12f8Q1=O2O2Q2QQ1EQ10f:f8O1Q13O3O1O2Q1zfKfJQ1dfLfJfKQ1CQ10Q1[Q1CQ10Q1[f9fIO2f9fIn0100000020000S2cf8O2f8Q2cn0100000020000S2df9Q1eQ1ZQ1LQ1NO1Q2dO2S2eQ1LQ1NO1O2Q1fQ11Q11Q1gQ1?fJO1Q13fKQ1hQ1;Q1LQ1NO1f;Q1iO4Q1@O5O3S2fQ1CQ11Q14fLQ1kO2S2gQ1mQ1CQ11Q14fLQ1nO2S2hQ1pQ2fn0100000020000n0100000020000Q1CQ11Q2gQ1qQ1CQ11Q2hQ1rQ2fn0100000020000n0100000020000Q1CQ10Q2gQ1tQ1CQ10Q2hQ13Q1un0100000020000n0100000020000O:Q1vQ13Q13f8Q13Q2dQ13Q1xQ2ef8f;fHO;O4f0Q1EQ10f9Q13O3g00mXQ1zfLfKQ1dfMfKfLQ1CQ10Q1[Q1CQ10Q1[f:fJO2f:fJn0100000020000S2if9O2f9Q2in0100000020000S2jf:Q1eQ1ZQ1LQ1NO1Q2jO2S2kQ1LQ1NO1O2Q1fQ11Q11Q1gQ1?fKO1Q13fLQ1hQ1;Q1LQ1NO1f<Q1iO4Q1@O5O3S2lQ1CQ11Q14fMQ1kO2S2mQ1mQ1CQ11Q14fMQ1nO2S2nQ1pQ2ln0100000020000n0100000020000Q1CQ11Q2mQ1qQ1CQ11Q2nQ1rQ2ln0100000020000n0100000020000Q1CQ10Q2mQ1tQ1CQ10Q2nQ13Q1un0100000020000n0100000020000O:Q1vQ13Q13f9Q13Q2jQ13Q1xQ2kf9f<fIO;O4f=f0O1O2i2:2H0pB012:f0O1Q2PQ2PQ2WQ13f9O2Q12f9Q1=O2O2Q2QQ1EQ10f;f9O1Q13O3O1O2Q2PQ2PQ2WQ13f:O2Q12f:Q1=O2O2Q2QQ1EQ10f<f:O1Q13O3O1Q1zfMfLQ1dfNfLfMQ1CQ10Q1[Q1CQ10Q1[f;fKO2f;fKn0100000020000S2of:O2f:Q2on0100000020000S2pf;Q1eQ1ZQ1LQ1NO1Q2pO2S2qQ1LQ1NO1O2Q1fQ11Q11Q1gQ1?fLO1Q13fMQ1hQ1;Q1LQ1NO1f=Q1iO4Q1@O5O3S2rQ1CQ11Q14fNQ1kO2S2sQ1mQ1CQ11Q14fNQ1nO2S2tQ1pQ2rn0100000020000n0100000020000Q1CQ11Q2sQ1qQ1CQ11Q2tQ1rQ2rn0100000020000n0100000020000Q1CQ10Q2sQ1tQ1CQ10Q2tQ13Q1un0100000020000n0100000020000O:Q1vQ13Q13f:Q13Q2pQ13Q1xQ2qf:f=fJO;O4f0Q2PQ2WQ13f<O2Q12f<Q1=O2O2Q2QQ1EQ10f?f=O1Q13O3O1Q1DQ10Q1]Q1^Q1LQ1NO1f>f@O4S2uO2Q1EQ10f=Q2uO3S2veQ2vQ1DQ10Q15Q1<Q1=fAO3S2wO2Q1EQ10f?Q2wO3S2xeQ2xQ10g00n7S2yg00nWS2zO1g00oCS2{Q2zO1g00ocS2|Q10f1O2S2}g010AS2~Q10O1g010_S30g011CS31Q10O1g011nS32g012MS33Q33g012mS34g013MS35Q31Q10O1Q32Q33Q33Q34g0141S36Q31Q10O1Q32Q33Q33Q34g014US37Q10g015@S38Q10Q13O2S39g015cS3:g016JS3;Q10Q1NO2S3<O4g016mS3=O7Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3<g017MS3>Q38Q10Q1LQ1wO1S3?O2S3@O4Q3=O7S3AO7g0184S3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34g018VS3CQ31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3<g019:S3DQ39O4Q3=O7O6S3EQ3BQ33O1Q35Q31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q38Q10Q1LQ1NO1O2S3FQ3>Q3<O4Q3=O7S3GQ3AO7S3HO8O8g019aQ31Q10O1Q34O2S3Ig01:Cf0f2Q1DQ1CQ1|O2Q1EQ1Cg01;5f0f2O2Q1|O3dg01;aQ10Q13f1O3O4S3Ji2;4__ffpB212;i2<8__varmappB212<i2=5__witpB212=i2>4__x1pB012>Q10Q2PQ2WQ13f0O2Q12f0Q3?O2S3KO2Q1EQ10f1Q13O3g01<@S3LpB1000S3MQ2PQ12Q1LQ1NO1f2O2Q12f2Q3?O2S3NO2S3OpB1000pB1000pB112>f0fAf4fDO3i2?7__arithpB212?i2@6heq_mxpB212@i2A6heq_mnpB212AQ2PQ12Q1LQ1NO1f>O2Q12f>Q3?O2O2g01<]f?fAQ1DQ10Q1]Q1^Q1LQ1NO1f?fAO4S3PO2Q1EQ10f>Q3PO3S3QeQ3QQ1DQ10Q15Q1<Q1=fBO3S3RO2Q1EQ10f@Q3RO3S3SeQ3Sp-0Q10Q2yQ2zO1Q2{Q2zO1Q2}Q2~Q10O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34g01>9S3TQ31Q10O1Q32Q33Q33Q34f3O6Q3AO7Q3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q3EQ3BQ33O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3<Q3>Q38Q10Q1LQ1sQ1PO1O1S3UO2O4Q3=O7O8O8Q3IQ3JpB212;pB212<pB212=pB012>i2B4__p1pB012Bp-0Q10Q2Pf1Q3KO2Q3MQ12f2Q3UO2pB1000pB1000pB112>pB112Bf0Q12Q1LQ1NO1fBO2fBf3fEO4pB212?pB212@pB212AO3Q2PQ10Q2PQ12Q1LQ1NO1f0O2S3VQ2Wf0Q1]Q1^Q1LQ1NO1f@fBO4S3WO2O2Q1EQ10fCf1O1Q13O3pB1000pB1128Q12Q3Pg01>]S3XQ1LQ1NO1f?O2O2O2Q2PQ10Q2PQ3VQ2Wf0Q1]Q1^Q1LQ1NO1fAfCO4O2O2Q1EQ10fDf1O1Q13O3pB1000pB1128Q12Q3WQ3XQ1LQ1NO1f@O2O2Q1zfSfRQ1dfTfRfSQ1CQ10Q1[Q1CQ10Q1[fAfQO2fAfQn0100000020000S3Yf@O2f@Q3Yn0100000020000S3ZfAQ1eQ1ZQ1LQ1NO1Q3ZO2S3[Q1LQ1NO1O2Q1fQ11Q11Q1gQ1?fRO1Q13fSQ1hQ1;Q1LQ1NO1fCQ1iO4Q1@O5O3S3\Q1CQ11Q14fTQ1kO2S3]Q1mQ1CQ11Q14fTQ1nO2S3^Q1pQ3\n0100000020000n0100000020000Q1CQ11Q3]Q1qQ1CQ11Q3^Q1rQ3\n0100000020000n0100000020000Q1CQ10Q3]Q1tQ1CQ10Q3^Q13Q1un0100000020000n0100000020000O:Q1vQ13Q13f@Q13Q3ZQ13Q1xQ3[f@fCfPO;O4f0Q10Q2PQ3VQ2Wf0Q1]Q1^Q1LQ1NO1fCfEO4S3_O2O2Q1EQ10fFf1O1Q13O3pB1000pB1128Q12Q3_Q3XQ1LQ1NO1fCO2O2g01?:Q1^Q1LQ1NO1fDfFO4Q2ZQ1EQ10Q1]Q1^Q1LQ1NO1fDfFO4S3`fDO3Q2PQ2PQ12Q1LQ1NO1Q3`O2Q2WQ3`fDO2O2Q2QQ1EQ10fFQ3`O1Q13O3O1O2O2Q2ZQ1EQ10Q1]Q1^Q1LQ1NO1fEfGO4S3afEO3Q2PQ2PQ12Q1LQ1NO1Q3aO2Q2WQ3afEO2O2Q2QQ1EQ10fGQ3aO1Q13O3O1O2Q2PQ2PQ12Q1LQ1NO1fEO2Q12fEQ3?O2O2Q12Q1LQ1NO1fHfEO1O2O2f0Q1EQ10Q1]Q1^Q1LQ1NO1fFfHO4S3bfFO3g01@SS3cQ2PQ12Q1LQ1NO1fFO2Q12fFQ3?O2O2S3dQ12Q1LQ1NO1fIfFO1O2Q1DQ10Q1]Q1^Q1LQ1NO1fGfIO4S3eO2Q1EQ10fFQ3eO3S3feQ3fQ1DQ10Q15Q1<Q1=fJO3S3gO2Q1EQ10fHQ3gO3S3heQ3hp-0Q10Q10g01@nS3iQ2zg01ANS3jg01B:S3kQ10g01BcS3lQ10Q1:O2S3mQ3kQ10Q3lQ10Q18O2Q3lQ10Q17O2S3nO3S3oO3g01CLS3pO2Q3iQ2zQ3jQ3kQ10g01D8Q10g01DaQ10g01EBQ1NO1O2Q3mO3Q3kQ10Q3lQ10Q16Q17O1O2Q3nO3O3Q3pO2Q2yQ2zO1O3O3Q2{Q2zO1g01E`S3qQ10g01F>S3rQ10O1f1Q2|Q10f2O2O4S3sQ2~Q10O1Q30Q31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3<Q3DQ3;Q10Q1sQ1NO1O2S3tO4Q3=O7Q3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3FQ3>Q3tO4Q3=O7Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3tQ3>Q3@O4Q3=O7S3uO7Q3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q39Q3:Q3tO4Q3=O7S3vQ3TQ31Q10O1Q32Q33Q33Q34f4O6S3wO7S3xQ3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q3CQ31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3tQ3DQ39O4Q3=O7O6S3yQ3BQ33O1Q3HO8S3zO8S3{O8O8Q3IQ3JpB212;pB212<pB212=pB012>i2C4__x2pB012CpB012Bp-0Q10Q10Q1EQ10f0f1O3Q3OQ2PQ2WQ13f3O2S3|f4O2S3}Q1EQ10f4Q13O3Q3LpB1000S3~Q2PQ12Q1LQ1NO1f4O2S40Q12f4Q3?O2O2pB1000S41pB1000pB1000pB1000pB112>pB112CpB112Bf0Q12fJQ1=O2fJfIf3f;f=fMO7pB212?pB212@pB212AQ2VQ10fGQ10Q12Q1LQ1NO1fJf0O1O2i2D2mnpB012DfDfGO1Q12Q13fIfGO1O2Q1DQ10Q1]Q1^Q1LQ1NO1fHfJO4S42O2Q1EQ10fGQ42O3S43eQ43Q1DQ10Q15Q1<Q1=fKO3S44O2Q1EQ10fIQ44O3S45eQ45p-0Q10Q10Q2yQ2zO1Q2{Q2zO1Q3sQ2~Q10O1Q30Q31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q39Q3>Q3<O4Q3=O7Q3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q3EQ3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q3xQ3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q3yQ3BQ33O1Q3GO8O8O8O8Q3IQ3JpB212;pB212<pB212=pB012>pB012CpB012BS46p-0Q10Q10Q12Q13f0O2Q3MQ3}Q3~Q40pB1000pB1000pB1000pB1000pB112>pB112CpB112BS47f0Q12fKQ1=O2fKfMfKO1f3f=f>fNO7pB212?pB212@pB212Ai2E1HpB212EfFf0O6O4i2F3HeqpB012Ff0O1Q2PQ2PQ12Q1LQ1NO1Q3bO2Q2WQ3bfFO2O2Q2QQ1EQ10fHQ3bO1Q13O3O1O2Q2PQ2PQ12Q1LQ1NO1Q3eO2Q2WQ3efGO2O2Q2QQ1EQ10fIQ3eO1Q13O3O1Q2PQ2PQ12Q1LQ1NO1fGO2Q12fGQ3?O2O2Q12Q1LQ1NO1fJfGO1O2S48O2f0Q2PQ12Q1LQ1NO1Q1]Q1^Q1LQ1NO1fIfKO4S49O2Q2WQ49fIO2O2Q2QQ1EQ10fLQ1]Q1^Q1LQ1NO1fJfLO4S4:O1Q13O3O1Q3cQ2PQ12Q1LQ1NO1fJO2Q12fJQ3?O2O2Q12Q1LQ1NO1fMfJO1O2Q1DQ10Q1]Q1^Q1LQ1NO1fKfMO4S4;O2Q1EQ10fJQ4;O3S4<eS4=Q4<Q1DQ10Q15Q1<Q1=fNO3S4>O2Q1EQ10fLQ4>O3S4?eS4@Q4?p-0p-0Q10Q10Q3iQ2zQ3jQ3kQ10Q3lQ10Q19O2Q3oO3Q3pO2Q2yQ2zO1O3Q2{Q2zO1Q3sQ2~Q10O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q3GQ36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3<Q3:Q3tO4Q3=O7O7Q3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q3wQ3uO7Q3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q3vQ3TQ31Q10O1Q32Q33Q33Q34f5O6S4AO7Q3BQ33O1Q3zO8O8O8Q3IQ3JpB212;pB212<pB212=pB012>pB012CpB012Bi2G4__p2pB012Gp-0p-0Q10Q10Q2PQ3VQ2Wf0f1O2S4BO2S4CQ2Pf3Q3NO2Q2PQ3|f5O2Q41pB1000pB1000pB1000pB112>pB112CpB112BpB112Gf0Q12fNQ1=O2S4DQ12Q1LQ1NO1fNO2fNfMf4f?fAfQO8pB212?pB212@pB212AfHfJO1Q12Q13fMfJO1O2Q1DQ10Q1]Q1^Q1LQ1NO1fLfNO4S4EO2Q1EQ10fKQ4EO3S4FeQ4FQ1DQ10Q15Q1<Q1=fOO3S4GO2Q1EQ10fMQ4GO3S4HeQ4HQ46Q47f0Q12fOQ1=O2fOfQfNO1f3f4fBfRO7pB212?pB212@pB212ApB212EO4i2H3HnzpB012Hi2I2HRpB012If1f0O2n2101000000121000000pB012Ef0O1n201100000021100011000i2J1opB212JQ2PQ2PQ12Q1LQ1NO1fCO2Q12fCQ3?O2O2Q12Q1LQ1NO1fFfCO1O2O2Q2PQ2PQ12Q1LQ1NO1fDO2Q12fDQ3?O2O2Q12Q1LQ1NO1fGfDO1O2Q1zfXfWQ1dfYfWfXQ1CQ10Q1[Q1CQ10Q1[fFfVO2fFfVn0100000020000S4IfEO2fEQ4In0100000020000S4JfFQ1eQ1ZQ1LQ1NO1Q4JO2S4KQ1LQ1NO1O2Q1fQ11Q11Q1gQ1?fWO1Q13fXQ1hQ1;Q1LQ1NO1fHQ1iO4Q1@O5O3S4LQ1CQ11Q14fYQ1kO2S4MQ1mQ1CQ11Q14fYQ1nO2S4NQ1pQ4Ln0100000020000n0100000020000Q1CQ11Q4MQ1qQ1CQ11Q4NQ1rQ4Ln0100000020000n0100000020000Q1CQ10Q4MQ1tQ1CQ10Q4NQ13Q1un0100000020000n0100000020000O:Q1vQ13Q13fEQ13Q4JQ13Q1xQ4KfEfHfUO;O4f0Q3dQ48g01F\fKfHQ1DQ10Q49O2Q1EQ10fHQ49O3S4OeQ4OQ1DQ10Q15Q1<Q1=fLO3S4PO2Q1EQ10fJQ4PO3S4QeQ4Qp-0Q10Q10Q2yQ2zO1Q2{Q2zO1Q3sQ2~Q10O1Q30Q31Q10O1Q32Q33Q33Q34Q3HQ3BQ33O1Q3{O8Q3IQ3JpB212;pB212<pB212=pB012>pB012CpB012Bp-0Q10Q10Q2PQ3VQ3KO2S4RQ2PQ2WQ13f2O2f3O2S4SQ1EQ10f3Q13O3Q3LpB1000S4TQ2PQ12Q1LQ1NO1f3O2S4UQ12f3Q3?O2O2pB1000pB1000pB1000pB112>pB112CpB112Bf0Q12fLQ1=O2fLfKf4f?fOO6pB212?pB212@pB212AQ10Q2PQ3VQ2Wf0fIO2O2f8f1Q4=Q4<Q4@Q4?p-0Q10Q10Q10Q2yQ2zO1Q2{Q2zO1Q3qQ10Q3qQ10Q2|Q10f3O2f2Q3rQ10O1O4f1Q3rQ10O1O4S4VQ2~Q10O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q3GQ36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3<Q3:Q3;Q10Q1MQ1NO1O2O4Q3=O7S4WO7S4XQ3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q39Q3:Q3;Q10Q1OO2S4YO4Q3=O7S4ZQ4AO7Q3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q3CQ31Q10O1Q32Q33Q33Q34Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q4YQ3DQ39O4Q3=O7O6Q3BQ33O1Q4XO8S4[O8O8Q3IQ3JpB212;pB212<pB212=pB012>pB012Ci2K4__x3pB012KpB012Bp-0Q10Q10Q10Q4CQ3}Q3~Q2PQ4UQ2Wf3f4O2O2pB1000pB1000pB1000pB112>pB112CpB112KpB112Bf0Q4DfNfMf4f3fAfQO7pB212?pB212@pB212AO2i2L2HjpB012Li2M1jpB012MO4Q1EQ10g01H:S4\fKfHO2Q13O3g01IPf\f[Q1df]f[f\Q1CQ10Q1[Q1CQ10Q1[fJfZO2fJfZn0100000020000S4]fIO2fIQ4]n0100000020000S4^fJQ1eQ1ZQ1LQ1NO1Q4^O2S4_Q1LQ1NO1O2Q1fQ11Q11Q1gQ1?f[O1Q13f\Q1hQ1;Q1LQ1NO1fLQ1iO4Q1@O5O3S4`Q1CQ11Q14f]Q1kO2S4aQ1mQ1CQ11Q14f]Q1nO2S4bQ1pQ4`n0100000020000n0100000020000Q1CQ11Q4aQ1qQ1CQ11Q4bQ1rQ4`n0100000020000n0100000020000Q1CQ10Q4aQ1tQ1CQ10Q4bQ13Q1un0100000020000n0100000020000O:S4cQ1vQ13Q13fIQ13Q4^Q13Q1xQ4_fIfLfYO;S4dQ1DQ11f\O2Q1EQ11g01JcQ4cO1f\O3eQ1DQ11g01LAf\f[O2S4eO2Q1EQ11g01MWQ4cO1Q4eO3eQ1DQ10Q15Q1<Q1=Q2Tf\f[O2S4fO3S4gO2Q1EQ10g01O5Q4cO1S4hQ4gO3ef;Q2PQ12Q1LQ1NO1Q4hO2Q12Q4hQ3?O2O2eQ1DQ10Q4:O2Q1EQ10fIQ4:O3S4ieS4jQ4iQ1DQ10Q15Q1<Q1=fMO3S4kO2Q1EQ10fKQ4kO3S4leS4mQ4lQ2yQ2zO1Q2{Q2zO1Q3rQ10O1Q2~Q10O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q39Q3>Q39O4Q3=O7S4nQ3IQ3JpB212;pB212<pB212=Q12Q13Q13O2S4of0pB212?pB212@pB212AQ12Q13g01PRS4pQ4dO1S4qO2ef2Q2PQ12Q1LQ1NO1g01QoS4rQ4dO1S4sO2Q12Q4sQ3?O2O2eg01SLS4tQ11fLQ11Q2PQ12Q4\f0fJO2S4uQ13O2Q2WQ13g01ShS4vQ4uf0fJO1O2O2O2i2N1zpB012NQ2VQ10Q13Q10Q2PQ12f0Q13O2Q2WQ13Q4vf0fMfJO1O2O2O2pB012NQ4jQ4iQ4mQ4lp-0Q10Q10Q2yQ2zO1Q2{Q2zO1Q3sQ2~Q10O1Q30Q31Q10O1Q32Q33Q33Q34Q3GQ3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q3xQ3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q3yQ3BQ33O1Q35Q31Q10O1Q32Q33Q33Q34Q4nQ36Q31Q10O1Q32Q33Q33Q34Q37Q10Q39Q3:g01TEQ10Q39Q3<O3O4Q3=O7O7O8O8O8Q3IQ3JpB212;pB212<pB212=pB012>pB012CpB012Bp-0Q10Q10Q3VQ4SQ4TQ2PQ4oQ2WQ13Q4vQ13f3O2O2O2pB1000pB1000pB1000pB112>pB112CpB112Bf0Q12fMQ1=O2fMfOfLO1f4f@fPO6pB212?pB212@pB212AQ4\fLfIO2f0O6Q4ffKO6Q2PQ12Q4\Q4fQ4sO2S4wQ4qO2Q2WQ4qQ4vQ4wQ2Tf\f[Q4sO3O2O2O2eQ10Q4RQ4tQ11fNQ11Q1EQ10fOf2O1Q1CQ10Q1[f2fLO2S4xQ13Q1CQ10Q14f2fLO2Q1ef0f2O1Q1eQ13Q4\f0f2O2O2O2f0f2O1n0100000020000n0100000020000O3pB012Ng01Thf1fKO2g01UJS4yQ2Wf1fKO2Q12fKf1O2Q1[f1fKO2O3Q4xQ1CQ4yQ2Wf3fMO2Q12fMf3O2Q1EQ10fRf5O1Q1CQ10f1Q13Q1CQ10Q14f5fOO2S4zQ1efRf5O1Q1eQ13Q4\fRf5O2O2O2fRf5O1n0100000020000n0100000020000O3f1Q2Wf4fNO2f=f5Q1DQ10Q1]Q1^Q1LQ1NO1fPfRO4S4{O2Q1EQ10fOQ4{O3S4|eQ4|Q1DQ10Q15Q1<Q1=fSO3S4}O2Q1EQ10fQQ4}O3S4~eQ4~p-0p-0Q10Q10Q10Q2yQ2zO1Q2{Q2zO1Q4VQ2~Q10O1Q30Q31Q10O1Q32Q33Q33Q34Q4WQ3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q3GQ4AO7Q3BQ33O1Q30Q31Q10O1Q32Q33Q33Q34Q35Q31Q10O1Q32Q33Q33Q34Q4ZQ3TQ31Q10O1Q32Q33Q33Q34f6O6O7Q3BQ33O1Q4[O8O8O8Q3IQ3JpB212;pB212<pB212=pB012>pB012CpB012KpB012BpB012Gp-0p-0Q10Q10Q10Q4BQ2PQ12Q1LQ1NO1f1O2f4O2Q2PQ2WQ13f4O2f6O2Q1EQ10f5Q13O3Q3LpB1000Q2PQ40Q2Wf4f5O2O2pB1000pB1000pB1000pB1000pB112>pB112CpB112KpB112BpB112Gf0Q12fSQ1=O2Q12f8Q3?O2fSfRf8f3f7fFfVO9pB212?pB212@pB212AO2i2O3HltpB012Of0O1Q12fNf4O2g01Unf5fOO2g01VPS50Q1EQ10f5fOO3Q4zO2Q14f6fPO2Q1CQ50Q1EQ10f7fQO3Q1EQ10fVf9O1Q1CQ10f1Q1efVf9O1Q1eQ13Q4\fVf9O2O2O2fVf9O1n0100000020000O3f1Q1EQ10f8fRO3S51Q2VQ10fSQ10Q4RQ12fUf1O2Q1EQ10fYf2O1Q1efYf2O1Q1eQ13Q4\fYf2O2O2O2O3i2P3HgepB112Pi2Q2HlpB112QpB0128Q2PQ12Q1LQ1NO1fSO2Q12fSQ3?O2O2Q12fTfTO2Q2VQ10Q13Q10Q1EQ10fYfVO1Q1efYfVO1Q1eQ13f0O2O2O3pB012NQ1DQ10Q1]Q1^Q1LQ1NO1fVfXO4S52O2Q1EQ10fUQ52O3S53eQ53Q1DQ10Q15Q1<Q1=fYO3S54O2Q1EQ10fWQ54O3S55eQ55Q10Q2yQ2zO1Q2{Q2zO1Q2}Q2~Q10O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3<Q3Dg01W3S56Q10Q3<Q56Q10Q39Q39O3O3O4Q3=O7Q3IQ3JpB212;pB212<pB212=pB012>Q10Q1EQ10f0Q1ef0Q1eQ13Q13O2O2O3pB112>f0f[fXO1O1pB212?pB212@pB212AQ4\fXfUO2f<O6pB012PpB012Qf9f0f8f4O8i2R1epB012Rf0O1Q2QQ51O1Q1DQ10Q1]Q1^Q1LQ1NO1fTfVO4S57O2Q1EQ10fSQ57O3S58eQ58Q1DQ10Q15Q1<Q1=fWO3S59O2Q1EQ10fUQ59O3S5:eQ5:Q10Q2yQ2zO1Q2{Q2zO1Q2}Q2~Q10O1Q36Q31Q10O1Q32Q33Q33Q34Q37Q10Q3<Q3DQ3<O4Q3=O7Q3IQ3JpB212;pB212<pB212=pB012>Q10Q1EQ10f0f0O3pB112>f0fYf<O1O1pB212?pB212@pB212Ai2S3HnepB012Sf0O1i2T1bi2U1nn10212T12200021112R1112UpB212TpB2122pB012Pf0O1n200212T00000021100011000i2V2b0pB212VpB212TQ2Tf^f]O2S5;fMO6pB012QpB0128Q10Q4RQ1EQ10g01WVQ1vQ13Q13fKQ13Q1CQ10Q1[Q1CQ10Q1[fLf\O2fLf\n0100000020000S5<fKO2fKQ5<n0100000020000S5=Q13Q1xQ1ZQ1LQ1NO1Q5=O2fKfNf[O;S5>f1O2Q1CQ10Q1[f1Q4rQ5>O1S5?O2Q13Q1CQ10Q14f1Q5?O2Q1eQ2Tf^f]f1O3S5@Q1eQ4pQ5>O1Q4\Q5;f1O2O2O2Q5@n0100000020100n0100000020001O3pB1000pB1128eO<i2W6HoffmnpB212Wi2X6HmnpospB012Xi2Y4HmnRpB012Yf1f0O2n2001000010121000000pB212Yi2Z2_HpB012Zi2[4HzlopB012[f1f0O2n2001000010121000000pB212Ei2\5HmxR'pB212\i2]5HmxnzpB012]i2^4HmxRpB012^f1f0O2n2001000010121000000pB012Ef0O1n200100001021100011000i2_5HdisjpB012_i2`4HzhipB012`f1f0O2n2011000010121000000pB212Ei2a3HnnpB212ai2b4Hnn0pB212bpB212Di2c2mxpB212ci2d4HcntpB212dpB2129pB2126pB212En0112T01020001pB212Tn0112T01020001pB212TpB0121f0O1Q1}n10112J01021112N00pB212JpB0126n0112T01020001f0O1pB2126pB212TQ1Ip-0Q1CQ1IQ1BQ1JQ1KQ1Kf2Q13Q1RO3Q1LQ1NO1Q1RO3O1Q1SQ10Q1IQ1TQ1<Q1LQ1NO1Q1LQ1NO1Q1AO4Q1CQ1IQ1Uf7f0Q1GO3Q1XQ1CQ1IQ1Yf7Q1ZQ1LQ1NO1Q1CQ10Q1[Q1CQ10Q1[Q1Gf4O2Q1Gf4n0100000020000S5AQ1]Q1^Q1LQ1NO1Q1GQ1FO4S5BO2Q5BQ5An0100000020101S5CO2S5DO2Q1bQ1cQ1df7f5f6Q5CQ1GQ1eQ5DQ1LQ1NO1O2Q1fQ11Q11Q1gQ1?f5O1Q13f6Q1hQ1;Q1LQ1NO1Q1FQ1iO4Q1@O5O3S5EQ1CQ11Q14f7Q1kO2S5FQ1mQ1CQ11Q14f7Q1nO2S5GQ1pQ5En0100000020000n0100000020001Q1CQ11Q5FQ1qQ1CQ11Q5GQ1rQ5En0100000020000n0100000020001Q1CQ10Q5FQ1tQ1CQ10Q5GQ13Q1un0100000020000n0100000020000O:Q1vQ13Q13Q5BQ13Q5CQ13Q1xQ5DQ5BQ1Ff3O;O2n0100000020001n0100000020001Q1Xn10112000021112100n0100000020001Q1yQ1yQ1yQ1zf7f6f1f0O4n01122000400101230020124125eg01Y5f5f4g01ZHf6f5f4f3f2O5O3ei2e2HbpB012ei2f2HcpB012fi2g2t0pB012gi2h5root0pB012hi2i5codespB012ii2j4lenspB012ji2k2typB012ko").
Qed.

(* ######################################################################### *)
(* 8.  T5: the model always answers                                           *)
(* ######################################################################### *)

(** [it_model]'s only [None]s are [it_loop] fuel exhaustion ([Inftrees.v]'s
    own note): with the invariant, the loop exits by trip [sw_N <= codes],
    so fuel [S (Z.to_nat codes)] always suffices.  The premise is
    [sw_places]'s own: length values within [0, 15] on the [codes] inputs
    (every caller builds [lens] from reads bounded by construction). *)
Theorem it_model_total : forall ty lens codes root0 t0,
  0 <= codes -> LensBounded lens codes ->
  it_model ty lens codes root0 t0 <> None.
Proof.
  intros ty lens codes root0 t0 Hc Hb. unfold it_model.
  pose proof (pre_tot_ok ty lens codes root0 t0 Hc Hb) as HP.
  destruct (it_pre ty lens codes root0 t0) as [|t| |c st]; try discriminate.
  cbn [PreTotOk] in HP.
  assert (Hfuel : sw_N lens codes - s_sym st <= Z.of_nat (S (Z.to_nat codes))).
  { pose proof (sw_N_le_codes lens codes Hc Hb).
    pose proof (ti_sym _ _ _ _ HP).
    rewrite Nat2Z.inj_succ, Z2Nat.id by lia. lia. }
  destruct (tot_loop (S (Z.to_nat codes)) lens codes c st Hc Hb HP Hfuel)
    as (r & Hr & Hnc).
  rewrite Hr. destruct r as [st'|st'|t']; [case Hnc | discriminate | discriminate].
Qed.

Print Assumptions it_model_total.
