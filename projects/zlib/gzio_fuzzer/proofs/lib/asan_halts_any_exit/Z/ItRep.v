(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItRep.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItSort.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItCover.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItShape.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItTable.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit.Z Require Import ItProof.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItRep () := KReplay.lz_vm "##sKI47Corelib4Init9Datatypes4prod00!sF,7Numbers7BinNums1Z00C46Stdlib5Lists4List2InC99OSSVerify6Proofs4zlib;gzio_fuzzer3libCasan_halts_any_exit1Z6ItDefs<trips_writes!sxh2NZ!ue25Logic3an!u`0!sA-2ex00C5!u\&6ZArith6BinInt1Z2leK!v>?1!s`>t!uIh;trip!vBh7ItCover?In_!w@0!xQ'9micromega;ZifyClasses7rew_iff!v\:q!vv4!yx,3nat00C!sE;6lengthK!se@2!sEA!wG=6of_nat!x,@2!sD=8positive!sKI3!vdB5mkrelC!vb77iff_sym!u@34Znat5Nat2Z7inj_iffK!wJ;1!sc>9is_nonneg!vJ<>pow_po!sN+!zwg4MAXL!t@<3pow!yh84True!}H>:pow!tu&!y0<4list01I!wY5:ZM!wd,!t#$!uU$!{&>!sr%0K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#32<!ur%1!sF<6option02!v{<8B!uI&C!yl@CZ!sT$Checker_sou!wX?bool00K!sFA1!t@A=!t@0C!zH<4f!y35!#3G%or00!#:Khfill!#=gn;link!sw&!#5S9x!xE4!#>2,1!#;yh>!#;y%!tX9!#B12!#:2<3add!t`a<InflateState7code_op!syn8!sy$val!#<F<modulo!tBn9!tB$bitsC:!s{_5ItRep3Rep8!yM$pos!wP=sub!z`h8newtable!sth6islon!#<oh3rev!soiPfx!x]tpack!#?Nhcurr!spinoff!yH=mul!t5h2GR!t}iApo!#6ddMath7lay_inv!#9359SatDivModCZ_mod!#BY%!#B`H2K!#:X?!#B`/2!#>DC5Psatz06!sOK4!#>o=3Pol!#9--!#J:53!t6K!u\O1!#Dv?3!sD@!#BxF1!#KrF!#BOI!#CAE3!spI5!u0F!sJG3!#A`A2!|fiused!#7thlen_a!#U^h2TM!~Jh9used_mono!xME4!t@iMAXL_spec!v#h1W!#SL78eq_ind_!#8YbZIface5wrap8!sqa5ItGen;!sp$_small!svg<!#Cz%!#</f!ub%6wrap16!tkh!sq%!udm=!#Ee&!ue%!xg76!xg%!#Dij!#Ia&s_case!#Ehk=fill_long_!#=LfDefs4here!#@=<di!#D+h2hf!~eh5Anext!#?IBdiv!#?I0!wGk:!wB$group!v5h3lay!#c`;3fst!sC=s!zlmD!uG$_unique_by_cel!#E|h4drop!tuk9her!#OH%!tj`!#T>'in_progression!}[lIn_!}^$!~_$!tyj!sz'!#V9&!#<cB5!#5<79False!#5?o!td$short_pos!#[`75!tD$00".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Section Rep.
  Variable wl : list Z.
Variable ll : list Z.
Variable root : Z.
Variable ty : codetype.
Variable table : Z.
  Hypothesis HW : forall l, 0 <= W wl l.
  Hypothesis HL : length wl = 16%nat.
  Hypothesis Hroot : MINL wl <= root <= MAXL wl.
  Hypothesis HM1 : 1 <= MAXL wl.
  Hypothesis HK : TM wl (MAXL wl) <= 2 ^ MAXL wl.
  #[local] Set Default Proof Using "HW HL Hroot HM1 HK".

  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation TM := (TM wl).
  Local Notation len_at := (len_at wl).
  Local Notation Apos := (Apos wl).
  Local Notation Anext := (Anext wl).
  Local Notation code := (code wl).
  Local Notation hf := (hf wl).
  Local Notation GR := (GR wl root).
  Local Notation Pfx := (Pfx wl root).
  Local Notation islong := (islong wl root).
  Local Notation newtable := (newtable wl root).
  Local Notation noff := (noff wl root).
  Local Notation curr := (curr wl root).
  Local Notation used := (used wl root).
  Local Notation drop := (drop wl root).
  Local Notation lay := (lay wl root).
  Local Notation fill_writes := (fill_writes wl ll root ty table).
  Local Notation link_writes := (link_writes wl root ty table).
  Local Notation trip_writes := (trip_writes wl ll root ty table).
  Local Notation trips_writes := (trips_writes wl ll root ty table).
  Local Notation here := (here wl ll root ty).

  Let RR := root_range wl HW HL root Hroot HM1.
  Let GP := GR_pos wl HW HL root Hroot HM1.
  Let NP := NZ_pos wl HW HL HM1.

  Lemma fill_short_pos : forall k i v, 0 <= k < NZ -> islong k = false -> In (i, v) (fill_writes k) ->
    let x := i - table in
    0 <= x < 2 ^ root /\ v = here k /\ x mod 2 ^ len_at k = hf k /\ 0 <= hf k < 2 ^ len_at k /\ 1 <= len_at k <= root
    /\ Apos k <= rev root x * GR < Anext k.
  Proof.
    intros k i v Hk HS Hin.
    pose proof (lay_inv wl HW HL root Hroot HM1 k Hk) as [LI _]. destruct (LI HS) as (En & Ec & Eu).
    pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as (C1 & C2 & C3).
    assert (Ed : drop k = 0) by (unfold ItDefs.drop; rewrite HS; reflexivity).
    apply (In_fill_writes wl ll root ty table HW HL Hroot HM1 HK k i v ltac:(lia)) in Hin as [-> [j [Hj Ei]]].
    rewrite Ed, En, Ec in *. rewrite Z.sub_0_r in *. change (2 ^ 0) with 1 in *. rewrite Z.div_1_r in *.
    pose proof HS as HS'. unfold ItDefs.islong in HS'. apply Z.ltb_ge in HS'.
    pose proof (len_at_spec wl HW HL k Hk) as [L _].
    pose proof (hf_spec wl HW HL HK k Hk) as Ehf.
    pose proof (code_nonneg wl HW HL k Hk) as CN. pose proof (code_bound wl HW HL HK k Hk) as CB.
    assert (Hh : 0 <= hf k < 2 ^ len_at k) by (rewrite Ehf; apply rev_bound; lia).
    cbv zeta. set (x := i - table). assert (Ex : x = hf k + j * 2 ^ len_at k) by lia.
    pose proof (pow2_pos (len_at k) ltac:(lia)) as PL. pose proof (pow2_pos (root - len_at k) ltac:(lia)) as PRL.
    assert (Hx : 0 <= x < 2 ^ root).
    { rewrite Ex. split; [nia|]. replace root with (len_at k + (root - len_at k)) by lia. rewrite Z.pow_add_r by lia. nia. }
    assert (Hm : x mod 2 ^ len_at k = hf k).
    { rewrite Ex. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    split; [exact Hx|]. split; [reflexivity|]. split; [exact Hm|]. split; [exact Hh|]. split; [lia|].

    pose proof (proj1 (fillset root (len_at k) x (code k) ltac:(lia) Hx ltac:(lia)) ltac:(rewrite Hm, Ehf; reflexivity)) as Hq.
    pose proof (rev_bound root x ltac:(lia)) as RB.
    pose proof (Z.div_mod (rev root x) (2 ^ (root - len_at k)) ltac:(lia)) as DM.
    pose proof (Z.mod_pos_bound (rev root x) (2 ^ (root - len_at k)) ltac:(lia)) as MB.
    rewrite Hq in DM.
    pose proof (code_mul wl HW HL k Hk) as CM. unfold Anext.
    assert (E2 : 2 ^ (MAXL - len_at k) = 2 ^ (root - len_at k) * GR).
    { unfold ItDefs.GR. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    rewrite E2 in CM |- *. nia.
  Qed.

  Lemma long_group : forall k, 0 <= k < NZ -> islong k = true ->
    exists g, 0 <= g <= k /\ newtable g = true /\ Pfx g = Pfx k /\ lay k = lay g /\ islong g = true.
  Proof.
    intros k Hk HLg. destruct (group_of wl HW HL root Hroot HM1 k Hk HLg) as [g (Hg & N & P & G4)].
    destruct (G4 k ltac:(lia)) as (E1 & E2 & E3). exists g. repeat split; try assumption; try lia.
    apply (newtable_long wl HW HL root Hroot HM1). exact N.
  Qed.

  Lemma noff_new : forall g, 1 <= g < NZ -> newtable g = true -> noff g = used (g - 1).
  Proof.
    intros g Hg N. pose proof (lay_S_new wl HW HL root Hroot HM1 (g - 1) ltac:(lia)) as LS.
    replace (g - 1 + 1) with g in LS by lia. destruct (LS N) as (E1 & _ & _).
    rewrite E1. symmetry. apply (used_eq wl HW HL root Hroot HM1). lia.
  Qed.

  Lemma group_unique_by_cell : forall g g' x, 0 <= g < NZ -> 0 <= g' < NZ ->
    newtable g = true -> newtable g' = true ->
    noff g <= x < noff g + 2 ^ curr g -> noff g' <= x < noff g' + 2 ^ curr g' -> g = g'.
  Proof.
    intros g g' x Hg Hg' N N' R R'.
    assert (GEN : forall a b, 0 <= a < b -> b < NZ -> newtable a = true -> newtable b = true ->
                  noff a + 2 ^ curr a <= noff b).
    { intros a b Hab Hb Na Nb.
      assert (Hb1 : 1 <= b).
      { destruct (Z.eq_dec b 0) as [->|]; [|lia]. lia. }
      rewrite (noff_new b ltac:(lia) Nb).
      rewrite <- (used_eq wl HW HL root Hroot HM1 a ltac:(lia)).
      apply (used_mono wl HW HL root Hroot HM1); lia. }
    destruct (Z.lt_trichotomy g g') as [LT|[EQ|GT]]; [|exact EQ|].
    - pose proof (GEN g g' ltac:(lia) ltac:(lia) N N'). lia.
    - pose proof (GEN g' g ltac:(lia) ltac:(lia) N' N). lia.
  Qed.

  Lemma fill_long_pos : forall k i v, 0 <= k < NZ -> islong k = true -> In (i, v) (fill_writes k) ->
    let x := i - table in let l := len_at k - root in let y := x - noff k in
    2 ^ root <= noff k /\ noff k <= x < noff k + 2 ^ curr k /\ v = here k
    /\ 1 <= l <= curr k /\ root + curr k <= MAXL
    /\ y mod 2 ^ l = hf k / 2 ^ root /\ 0 <= hf k / 2 ^ root < 2 ^ l
    /\ Apos k <= Pfx k * GR + rev (curr k) y * 2 ^ (MAXL - root - curr k) < Anext k.
  Proof.
    intros k i v Hk HLg Hin.
    pose proof (lay_inv wl HW HL root Hroot HM1 k Hk) as [_ LI]. destruct (LI HLg) as (J1 & J2 & J3 & J4 & J5).
    assert (Ed : drop k = root) by (unfold ItDefs.drop; rewrite HLg; reflexivity).
    pose proof (fill_writes_range wl ll root ty table HW HL Hroot HM1 HK k i v Hk Hin) as FR.
    apply (In_fill_writes wl ll root ty table HW HL Hroot HM1 HK k i v ltac:(rewrite Ed; lia)) in Hin as [-> [j [Hj Ei]]].
    rewrite Ed in *.
    pose proof HLg as HL'. unfold ItDefs.islong in HL'. apply Z.ltb_lt in HL'.
    pose proof (len_at_spec wl HW HL k Hk) as [L _]. pose proof (len_at_range wl HW HL k Hk) as LR.
    pose proof (hf_spec wl HW HL HK k Hk) as Ehf.
    pose proof (code_nonneg wl HW HL k Hk) as CN. pose proof (code_bound wl HW HL HK k Hk) as CB.
    cbv zeta. set (x := i - table). set (l := len_at k - root) in *. set (y := x - noff k).
    pose proof (pow2_pos l ltac:(lia)) as PL. pose proof (pow2_pos (curr k - l) ltac:(lia)) as PCL.

    set (sfx := code k mod 2 ^ l).
    assert (Hsfx : 0 <= sfx < 2 ^ l) by (subst sfx; apply Z.mod_pos_bound; lia).
    assert (Ehd : hf k / 2 ^ root = rev l sfx).
    { rewrite Ehf. subst l sfx. rewrite rev_div by lia. reflexivity. }
    assert (Hhd : 0 <= hf k / 2 ^ root < 2 ^ l) by (rewrite Ehd; apply rev_bound; lia).
    assert (Ey : y = hf k / 2 ^ root + j * 2 ^ l) by (subst y x; lia).
    assert (Hy : 0 <= y < 2 ^ curr k).
    { rewrite Ey. split; [nia|]. replace (curr k) with (l + (curr k - l)) by lia. rewrite Z.pow_add_r by lia. nia. }
    assert (Hm : y mod 2 ^ l = hf k / 2 ^ root).
    { rewrite Ey. rewrite Z.mod_add by lia. apply Z.mod_small. lia. }
    split; [exact J1|]. split; [subst y; lia|]. split; [reflexivity|]. split; [lia|]. split; [lia|].
    split; [exact Hm|]. split; [exact Hhd|].
    pose proof (proj1 (fillset (curr k) l y sfx ltac:(lia) Hy Hsfx) ltac:(rewrite Hm, Ehd; reflexivity)) as Hq.
    pose proof (rev_bound (curr k) y ltac:(lia)) as RB.
    pose proof (Z.div_mod (rev (curr k) y) (2 ^ (curr k - l)) ltac:(lia)) as DM.
    pose proof (Z.mod_pos_bound (rev (curr k) y) (2 ^ (curr k - l)) ltac:(lia)) as MB.
    rewrite Hq in DM.
    pose proof (Apos_decomp wl HW HL root Hroot HM1 k Hk HLg) as (D1 & D2 & D3). fold l sfx in D1, D2, D3.
    unfold Anext.
    pose proof (pow2_pos (MAXL - root - curr k) ltac:(lia)) as PQ.
    assert (E3 : 2 ^ (MAXL - len_at k) = 2 ^ (curr k - l) * 2 ^ (MAXL - root - curr k)).
    { rewrite <- Z.pow_add_r by lia. f_equal. lia. }
    rewrite E3 in D1 |- *. nia.
  Qed.

  Lemma link_pos : forall k i v, 0 <= k < NZ -> In (i, v) (link_writes k) ->
    let g := k + 1 in let x := i - table in
    g < NZ /\ newtable g = true /\ islong g = true /\ x = rev root (Pfx g) /\ 0 <= Pfx g < 2 ^ root /\ 0 <= x < 2 ^ root
    /\ v = code_pack (curr g) root (noff g) /\ rev root x * GR = Apos g.
  Proof.
    intros k i v Hk Hin. cbv zeta.
    apply (In_link_writes wl root ty table HW HL Hroot HM1 HK k i v) in Hin as (Hk1 & N & _ & Ei & ->).
    pose proof (newtable_long wl HW HL root Hroot HM1 (k + 1) N) as Lg.
    pose proof (Pfx_nonneg wl HW HL root Hroot HM1 (k + 1) ltac:(lia)) as P0.
    pose proof (Pfx_bound wl HW HL root Hroot HM1 HK (k + 1) ltac:(lia)) as P1.
    assert (Ex : i - table = rev root (Pfx (k + 1))) by lia.
    rewrite Ex. rewrite rev_rev by lia.
    repeat (split; [first [assumption | reflexivity | lia | apply rev_bound; lia] |]).
    symmetry. apply (group_start wl HW HL root Hroot HM1); [lia | exact N].
  Qed.

  Lemma short_before_long : forall k g, 0 <= k < NZ -> 0 <= g < NZ -> islong k = false -> islong g = true -> k < g.
  Proof.
    intros k g Hk Hg HS HLg. destruct (Z.lt_ge_cases k g) as [X|X]; [exact X|]. exfalso.
    rewrite (islong_mono wl HW HL root Hroot HM1 g k ltac:(lia) ltac:(lia) HLg) in HS. discriminate HS.
  Qed.

  Lemma interval_unique : forall k k' t, 0 <= k < NZ -> 0 <= k' < NZ ->
    Apos k <= t < Anext k -> Apos k' <= t < Anext k' -> k = k'.
  Proof.
    intros k k' t Hk Hk' A B.
    destruct (Z.lt_trichotomy k k') as [LT|[EQ|GT]]; [|exact EQ|]; exfalso.
    - pose proof (Apos_lt wl HW HL k k' ltac:(lia) ltac:(lia)). lia.
    - pose proof (Apos_lt wl HW HL k' k ltac:(lia) ltac:(lia)). lia.
  Qed.

  Lemma fill_fill_unique : forall k k' i v v', 0 <= k < NZ -> 0 <= k' < NZ ->
    In (i, v) (fill_writes k) -> In (i, v') (fill_writes k') -> k = k'.
  Proof.
    intros k k' i v v' Hk Hk' Hin Hin'.
    destruct (islong k) eqn:E; destruct (islong k') eqn:E'.
    -
      pose proof (fill_long_pos k i v Hk E Hin) as A. pose proof (fill_long_pos k' i v' Hk' E' Hin') as B.
      cbv zeta in A, B. destruct A as (A1 & A2 & _ & A4 & A5 & _ & _ & A8). destruct B as (B1 & B2 & _ & B4 & B5 & _ & _ & B8).
      destruct (long_group k Hk E) as (g & Hg & N & P & Lk & Lg).
      destruct (long_group k' Hk' E') as (g' & Hg' & N' & P' & Lk' & Lg').
      assert (En : noff k = noff g /\ curr k = curr g) by (unfold ItDefs.noff, ItDefs.curr; rewrite Lk; split; reflexivity).
      assert (En' : noff k' = noff g' /\ curr k' = curr g') by (unfold ItDefs.noff, ItDefs.curr; rewrite Lk'; split; reflexivity).
      destruct En as [En Ec]. destruct En' as [En' Ec'].
      pose proof (group_unique_by_cell g g' (i - table) ltac:(lia) ltac:(lia) N N' ltac:(rewrite <- En, <- Ec; exact A2) ltac:(rewrite <- En', <- Ec'; exact B2)) as <-.
      rewrite <- P', P in B8. rewrite En', <- En in B8. rewrite Ec', <- Ec in B8.
      exact (interval_unique k k' _ Hk Hk' A8 B8).
    - exfalso. pose proof (fill_long_pos k i v Hk E Hin) as A. pose proof (fill_short_pos k' i v' Hk' E' Hin') as B.
      cbv zeta in A, B. destruct A as (A1 & A2 & _). destruct B as (B1 & _). lia.
    - exfalso. pose proof (fill_short_pos k i v Hk E Hin) as A. pose proof (fill_long_pos k' i v' Hk' E' Hin') as B.
      cbv zeta in A, B. destruct A as (A1 & _). destruct B as (B1 & B2 & _). lia.
    - pose proof (fill_short_pos k i v Hk E Hin) as A. pose proof (fill_short_pos k' i v' Hk' E' Hin') as B.
      cbv zeta in A, B. destruct A as (_ & _ & _ & _ & _ & A6). destruct B as (_ & _ & _ & _ & _ & B6).
      exact (interval_unique k k' _ Hk Hk' A6 B6).
  Qed.

  Lemma fill_link_disjoint : forall k k' i v v', 0 <= k < NZ -> 0 <= k' < NZ ->
    In (i, v) (fill_writes k) -> In (i, v') (link_writes k') -> False.
  Proof.
    intros k k' i v v' Hk Hk' Hin Hin'.
    pose proof (link_pos k' i v' Hk' Hin') as B. cbv zeta in B. destruct B as (G1 & N & Lg & Ex & HP & Hx & _ & Et).
    destruct (islong k) eqn:E.
    - pose proof (fill_long_pos k i v Hk E Hin) as A. cbv zeta in A. destruct A as (A1 & A2 & _). lia.
    - pose proof (fill_short_pos k i v Hk E Hin) as A. cbv zeta in A. destruct A as (_ & _ & _ & _ & _ & A6).
      rewrite Et in A6.
      pose proof (short_before_long k (k' + 1) Hk ltac:(lia) E Lg) as LT.
      pose proof (Apos_lt wl HW HL k (k' + 1) ltac:(lia) ltac:(lia)). lia.
  Qed.

  Lemma link_link_unique : forall k k' i v v', 0 <= k < NZ -> 0 <= k' < NZ ->
    In (i, v) (link_writes k) -> In (i, v') (link_writes k') -> k = k'.
  Proof.
    intros k k' i v v' Hk Hk' Hin Hin'.
    pose proof (link_pos k i v Hk Hin) as A. pose proof (link_pos k' i v' Hk' Hin') as B. cbv zeta in A, B.
    destruct A as (G1 & N & _ & Ex & HP & _). destruct B as (G1' & N' & _ & Ex' & HP' & _).
    assert (EP : Pfx (k + 1) = Pfx (k' + 1)).
    { apply (rev_inj root); lia. }
    pose proof (newtable_unique wl root HW HL Hroot HM1 HK (k + 1) (k' + 1) ltac:(lia) ltac:(lia) N N' EP). lia.
  Qed.

  Theorem writes_unique : forall n i v v', 0 <= n <= NZ ->
    In (i, v) (trips_writes n) -> In (i, v') (trips_writes n) -> v = v'.
  Proof.
    intros n i v v' Hn Hin Hin'.
    apply (In_trips_writes wl ll root ty table HW HL Hroot HM1 HK n (i, v) ltac:(lia)) in Hin as [k [Hk Hin]].
    apply (In_trips_writes wl ll root ty table HW HL Hroot HM1 HK n (i, v') ltac:(lia)) in Hin' as [k' [Hk' Hin']].
    apply (In_trip_writes wl ll root ty table HW HL Hroot HM1 HK) in Hin. apply (In_trip_writes wl ll root ty table HW HL Hroot HM1 HK) in Hin'.
    destruct Hin as [Hin|Hin]; destruct Hin' as [Hin'|Hin'].
    - pose proof (fill_fill_unique k k' i v v' ltac:(lia) ltac:(lia) Hin Hin') as <-.
      pose proof (curr_range wl HW HL root Hroot HM1 k ltac:(lia)) as (_ & C2 & _).
      apply (In_fill_writes wl ll root ty table HW HL Hroot HM1 HK k i v ltac:(lia)) in Hin as [-> _].
      apply (In_fill_writes wl ll root ty table HW HL Hroot HM1 HK k i v' ltac:(lia)) in Hin' as [-> _]. reflexivity.
    - exfalso. exact (fill_link_disjoint k k' i v v' ltac:(lia) ltac:(lia) Hin Hin').
    - exfalso. exact (fill_link_disjoint k' k i v' v ltac:(lia) ltac:(lia) Hin' Hin).
    - pose proof (link_link_unique k k' i v v' ltac:(lia) ltac:(lia) Hin Hin') as <-.
      apply (In_link_writes wl root ty table HW HL Hroot HM1 HK k i v) in Hin as (_ & _ & _ & _ & ->).
      apply (In_link_writes wl root ty table HW HL Hroot HM1 HK k i v') in Hin' as (_ & _ & _ & _ & ->). reflexivity.
  Qed.

  Lemma In_fill_trips : forall k p, 0 <= k < NZ -> In p (fill_writes k) -> In p (trips_writes NZ).
  Proof.
    intros k p Hk Hin. apply (In_trips_writes wl ll root ty table HW HL Hroot HM1 HK NZ p ltac:(lia)).
    exists k. split; [exact Hk|]. apply (In_trip_writes wl ll root ty table HW HL Hroot HM1 HK). left. exact Hin.
  Qed.
  Lemma In_link_trips : forall k p, 0 <= k < NZ -> In p (link_writes k) -> In p (trips_writes NZ).
  Proof.
    intros k p Hk Hin. apply (In_trips_writes wl ll root ty table HW HL Hroot HM1 HK NZ p ltac:(lia)).
    exists k. split; [exact Hk|]. apply (In_trip_writes wl ll root ty table HW HL Hroot HM1 HK). right. exact Hin.
  Qed.
  Lemma In_trips_cases : forall p, In p (trips_writes NZ) ->
    exists k, 0 <= k < NZ /\ (In p (fill_writes k) \/ In p (link_writes k)).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ItRep ()) [] "##GIp%1p'2g0000g000PS10Q10O2S11g000nS12Q11f0g001Ep,2wlp,2llp,4rootp,2typ,5tableg002WS13!sL$O1O6S14O3g003_S15Q!so%1Q!s;&4:S16Q!t<$Q15Q15g004TS17g0050S18f0O2g005NS19f0Q!s~,2O2S1:!sv&3g005jS1;!tjAf0O6S1<O3O2i201kpB012!u]$=pB1000S1>Q!t^0!t/'2Q!s]%!sX'!s=,4O3S1?!se%Q1?!se94!se0S1@O2!sX%g007!u'Bp,2HWp,2HLp,5H!sE%3HM1p,2HK!v/,f1g008Qg0098S1Ag009RS1Bg00:1Q10!sL%2S1Cg00:QS1DQ!s%Og00;0O1!s$AS1EO3Q1AQ10g00;OS1FQ1CO1S1Gg00;oS1Hg00<MS1IQ!s%'g00=2S1J!sl/KO3S1Lg00=WQ1B!vj$AQ1BO1Q1F!t,%O1!s?$Bg00><!s9%Q1Ff1!sI$f0O1!tV&Bf1f0!z#$>Y!s1$2O3i211y!wO$1i221x!s1$2Q1CQ!tu$?<S1M!sv$GO2Q1EQ1KQ!s7&KO2O<!wP$O4Q!to$?V!uW$Q17Q18!sX$g00@;Q1H!uT$!uL$S1Ng00@cS1O!zz+Q19!sW$NO2!sb'!sC3g00AmQ1N!s@/S1P!yO'!z/'7!sn'S1Qg00BJS1Rg00Bf!sa0f1O3pB0000i232Ha!uj$3Q1QQ1R!sj'!t%/!sC$0g00CJg00CjS1SO1g00DVQ!s0&E6Q10f1!ug$ET!wY$g00F2g00FVS1!s8+GAS1Ug00G`S1VQ1Vg00H@S1Wg00H`S1XQ!sQ&Q1UQ!sG$Q!sB$IDS1Y!tQ%IoS1Z!wF$H!vp%2g00JRS1[g00K9!s@$JO2S1\O4g00K\S1]O7g00L<Q1VO1Q!t39Q!t-$Q!t%&8O2Q1[Q1\O4Q1]O7O8g00L^!s_,W!tE$M@f0f2Q1Mg00N2S1^g00NRS1_O2!z-$^g00O2f0f2O2Q1_O3dg00O^!t1%f1O3O4i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!wx$7!so$7!v$'f0!yU'f!y3$`!x--7!#6'-p,2NPO2i287__arith!t'$8i296__sat2!s6$9i2:!s6%3!s6$:i2;4cstr!s4$;i2<3HL0!s3$<O=f1n20010!s#$12!s-%0Q1>f0!}?%=!#5b&@!#5k1g00P=S1a!#5s%5g00PWS1b!#7cFcO3!s]-QhS1d!s]&!sX85S1eO3O2!#7`+f!#7C36!#7C%!#9w$Q1`Q19f1!#9a0!sQ&7Q!#9YC1O6S1fO3!#8W3!ue'9Q!u;-9Q!tn75!xD&!tc$9f3!tZ8:!tZE4O6O3g00S9!tY9<!tY/<!tY2!w#$SS!t\,5!t\%5!t\3!st';Q!x1D5O6!t>+;Q!x%?5O5O3O2f1!u,$1Q!#>y'0Q!v|%!tD'1!tDE2!tD-1!tD@2!tD%!#>K&g!t5,0!t5E1!t5-0!t5@1!t5%!ta,;!u8GS1h!#8D&h!tg,2!tgE3!tg-2!tg@3!uv/g00Sn!t%A!#@&?f1f0O<!#3,8i2=1p!y~$=!z+%!xU'gpB1!s;$1120f0f6f<f1O3i2>1HpB212>O4O4i2?3Hin!sa$?i2@2H!#CR$@!#={$!t@0!s/&!sF$>!{A&!sL6122!sL$212?!t7%!t+%!ts%o").
Qed.

  Lemma here_bits : forall k, 0 <= k < NZ -> code_bits (here k) = len_at k - drop k.
  Proof.
    intros k Hk. pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as (C1 & C2 & C3).
    unfold ItDefs.here. destruct (entry ty (wsym wl ll k)) as [op val]. rewrite code_bits_pack. apply wrap8_small. lia.
  Qed.

  Theorem rep_root_w : forall x x' v,
    In (table + x, v) (trips_writes NZ) -> 0 <= x < 2 ^ root -> 0 <= x' < 2 ^ root ->
    x' mod 2 ^ code_bits v = x mod 2 ^ code_bits v ->
    In (table + x', v) (trips_writes NZ).
  Proof.
    intros x x' v Hin Hx Hx' Hm.
    destruct (In_trips_cases _ Hin) as (k & Hk & [HinF|HinL]).
    - destruct (islong k) eqn:E.
      { pose proof (fill_long_pos k _ _ Hk E HinF) as A. cbv zeta in A. destruct A as (A1 & A2 & _). exfalso. lia. }
      pose proof (fill_short_pos k _ _ Hk E HinF) as A. cbv zeta in A.
      replace (table + x - table) with x in A by lia. destruct A as (_ & Ev & Hmx & Hh & Hl & _).
      assert (Eb : code_bits v = len_at k).
      { rewrite Ev, (here_bits k Hk). unfold ItDefs.drop. rewrite E. lia. }
      rewrite Eb in Hm. rewrite Hmx in Hm.
      destruct (in_progression (hf k) (len_at k) (root - len_at k) x' ltac:(lia) ltac:(lia) Hh ltac:(replace (len_at k + (root - len_at k)) with root by lia; exact Hx') Hm)
        as [j [Hj Ej]].
      apply (In_fill_trips k); [exact Hk|].
      pose proof (lay_inv wl HW HL root Hroot HM1 k Hk) as [LI _]. destruct (LI E) as (En & Ec & Eu).
      apply (In_fill_writes wl ll root ty table HW HL Hroot HM1 HK k); [unfold ItDefs.drop; rewrite E, Ec; lia|].
      split; [exact Ev|]. exists j. unfold ItDefs.drop. rewrite E, En, Ec. rewrite Z.sub_0_r. change (2 ^ 0) with 1. rewrite Z.div_1_r.
      split; [exact Hj|lia].
    - pose proof (link_pos k _ _ Hk HinL) as A. cbv zeta in A. replace (table + x - table) with x in A by lia.
      destruct A as (G1 & N & Lg & Ex & HP & _ & Ev & _).
      assert (Eb : code_bits v = root) by (rewrite Ev, code_bits_pack; apply wrap8_small; lia).
      rewrite Eb in Hm. rewrite !Z.mod_small in Hm by lia. subst x'. apply (In_link_trips k); [exact Hk|exact HinL].
  Qed.

  Hypothesis HU : used (NZ - 1) < 65536.

  Theorem rep_sub_w : forall k x L y y' v,
    0 <= k < NZ -> In (table + x, L) (link_writes k) ->
    0 <= y < 2 ^ code_op L -> 0 <= y' < 2 ^ code_op L ->
    In (table + code_val L + y, v) (trips_writes NZ) ->
    y' mod 2 ^ code_bits v = y mod 2 ^ code_bits v ->
    In (table + code_val L + y', v) (trips_writes NZ).
  Proof using HW HL Hroot HM1 HK HU.
    ltac2:(KReplay.run1z (kr_t_ItRep ()) [] "#/O+p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p'2p'3g000PS10Q!s%1g003_S11g004TS12g0050S13f5O!s2$NS14f5g002WS15p,2wlO1O2!sC$0nS16g0000S17!su%O2S18g00UCS19!t0+UcS1:p,5tablef5O2f4O4g00QhS1;!sz$p,4rootp,2ty!sO+6O5S1<O3Q11Q12Q13f4O2S1=Q14f4g00AmS1>g00;oS1?g00<MS1@g00=2S1AO1O1S1Bg00V@S1Cf5!u,%O2!st$!sj%Q1>Q1BQ1Cf6!sD,6Q18Q!u3'Q1:Q!u1,g00WSS1Df7O1O2f6!u?+1E!u<&2l!uA8Q!vY,6S1EO3g0098S1F!v>%XgS1Gf6!t]%g00YGS1H!u$%S1IO2Q1Gf7Q1IO2!s`$Z\S1Jf;!tg-f:O2f9f5f4O5Q1:f;Q1?Q!uz$2S1K!t3%[mS1L!sZ/;O2!s2'O2S1M!ue$1Q14f1!t~-2S1N!s=$Fg00N2S1Og00\JS1P!x#/f1!th$NRS1QO3S1R!sY%Q!sT$]XS1S!sT3S1TQ!sR%U!sR'0f0g00^dS1V!sO&g00_mS1W!sc5XO2O3S1Y!sb$!y5&Q1XO2Q14Q1X!vi%!sX&O2S1ZO2O2S1[!sV/f!zm$\Q14f0Q!sH']!t\,;g00a6S1^g00bKS1_!tU5`!tw,cUS1a!sH5bO3S1cO3Q!x['d_S1dQ!uY+f0!|Z$e<!sa/O2S1!w[$fg00fDS1g!sD$f1!ul%h!zj%!s$'i201xpB2120i211g!s1$!u]%4Q1:f<!x|/i!xJ/!wl+Q!x=1Q1iO3!we&j!sK-S!sK;k!vT+Q1M!uS,Q!x%1!sX$S1lO2S1m!~6&!x&+l!x&&l!wQ+n!sG1M!sG&M!sG&!wo,:Q1^Q!we1!t9$!s2+a!sA4O3S1o!w\'Q!wW/!t7&eO2Q!w=&Q1iO2S1pO3!w</!#30?Q1Df;O1O2f9O2f8O4Q1EO3f0!wX&>!wX/q!wXI:f?!s\/r!wB&!wd=!sH'S1s!wd-!~a0>!~a1t!x$>rO3S1uO2S1v!x$3u!w_&u!x$+w!sG1t!sG&t!x$4=!x$7r!x$=r!x$%x!x$:t!x$4rO2S1y!x$3!w&=@!w&/z!w&D!sH'S1{!w&;?!w&1|!w&>zO3S1}O2S1~!w&3}!va&}!w&'20!sG1|!sG&|!w&4>!w&7z!w&=z!w&$21!w&:|!w&4zO2S22!w&/!|&D?!|&$=O2f<!|&-!wZ:B!wZ-23!wZD:fC!sW/4!sW2!wf3B!wf025!wf=24O3S26O2S27!wf226!wE%26!wf+8!sG15!sG&5!wf4A!wf624!wf<24!wf%9!wf9!t7%!wf/24O2S2:!wf1!v[=D!v[/;!v[BC!v[1<!v[>;O3S2=O2S2>!v[3=!v:&=!v[+?!sG1<!sG&<!v[4B!v[7;!v[=;!v[%@!v[:<!v[4;O2S2A!v[,!{ADC!{A$AO2f@!{A4!w34F!w3/B!w3BF!w31C!#3P=:fG!t$/DO3S2EO2!w?3E!vv&E!w?+F!sG1C!sG&C!w?4E!w?7D!w?=D!w?%G!w?:C!w?4DO2S2H!w?/!v49G!v41I!v4@H!v4/JO3S2K!v45K!uk&K!v4+L!sG1I!sG&I!v44F!v47J!v4=J!v4%M!v4:I!v44JO2S2N!v4'!zKDG!zK$EO2fD!zK1!vd3I!vd/!va@J!va,O3S2O!v^4!sY5K!w</PO3S2Q!v`&Q!v`/!sg+!th0J!xN1R!s`&R!wB4I!wB7P!wB=P!wB%S!wB:R!wB4PO2S2T!wB,!uj@L!uj/UO3S2V!u0&V!ujEK!uj1W!s`&W!uj4J!uj7U!uj=U!uj%X!uj:W!uj4UO2S2Y!uj%!z+DK!z+$IO2fH!z+-!vB=N!ya1Z!u]&Z!v?EN!v?1[!s`&[!v?4M!#A36:fO!wd/\!vN=\!vN%]!vN:[!vN4\O2S2^!vN'!u6<O!u61_!u6&_!u64N!u69P!u6/`!u6=`O3O3!u3:_!u34`O2O3!xVFO!xV$MO2fL!xV7!u`0Q!u`1a!u`&a!u`4Q!u`9S!u`/b!u`=b!u`=!t_1R!t_/!uy4b!uy'!te'R!te9T!te/c!te=c!teKS!te@c!#6d$!w^BS!w^$QO2fP!#8<1fT!u=9V!u=/d!u==d!u=KV!u=?1:fW!~Q-!uI$:fX!s9,!#Xp$gN!tK&2HWp,2HL!t9&p,5H!s-%3HM1f0g00?<S2e!v&%fY!uB/fO2!up&0Q2fO3S2geQ2gg008Q!#]b$9RS2hg00:1Q10!t?$O2S2ig00:QS2jQ!s%Og00;0S2kO1O1S2lO1S2mO1S2nO1S2oO1S2pO1S2qO1S2rO1S2sO1S2tO1!sW%uO1S2v!s2%wO!#[q+;OS2xQ2iO1S2y!uT$@!s%-A!sW%zO1S2{O1S2|O1S2}O3S2~g00=WQ2h!v9$FQ2hO1Q2x!t#%O1Q2hQ!ur$><!x@&2xf1!sI$f0O!#O_%2hf1f0O3g00>Y!s1$2O3i221ypB0122!s+$0Q2iQ2yQ!wK%2yO2Q2wQ2}!s7'}O2O<!x2$O4S30Q!th$?V!uJ%3!#B/'yO2S32g00@;S33!#d3$@cS34!w^%1O2S35Q14Q13Q1BO2S36!sa&!sI07!sI'>Q1B!sA18O2pB1000!s+%S39!#4\&!su$:g00BJS3;g00BfS3<!sg0f1O3pB0000i232Ha!uq$3S3=Q3:Q3;!tY'!t2/!sF$>g00h[S3?fZ!#h9&HfY!{b%!s[%fZ!s0'!sG,Z!sG/Q1Gf\!sB,[!|G&!uC0Q!vQ$!sa+Q!v;+!sW'!v501Hf\!sl%!sj1!u@$!uo%1Hf]!ul/!uf%!uc0!sr+]!sr2!sO$!t^%Cf_!t^2Cf`!t^5Cfa!t^CCfb!t^I!sO$!t^5?f`!u$,^!wG0`!wG5_!wG3b!sB,!u6$S3@!t~3p-!s%&!#7B&!s%0g00iLS3Ag00CjS3Bg00ilS3Cg00jXS3D!sI%kAS3E!s1&j!s-%lK!#5$&3Fg00liS3G!|g$pO2S3HO3Q!sc$Q!s<&lO2S3I!s4'kO2S3JO3S3K!}}$mRS3LO2g00CJS3MQ3BO!#k}$DVS3N!s5$g00n>S3O!sz$O!tR%n\S3PQ10O1f2!s;+E6S3QQ10f4O2S3Rf7Q!sJ&O4O4f1Q!si-!s@'f3Q!sY%6O2S3SO4f7!sM1!sC$7O2S3Tf5!sv,S3U!t,1O4g00ETS3V!s9$g00F2S3Wg00FVS3X!s;'GAS3Yg00G`S3ZQ3Zg00H@S3[Q3WQ!sL&Q3YQ!sB$Q3[g00H`S3\!sB:IDS3]!ur%IoS3^!xG$3O2S3_g00JRS3`Q!s<&BO2S3a!tt$K\S3bO7S3cg00L<S3dQ3ZO1!tQ=o:!s?7O5S3eQ!sc+!tr8Q!tm$Q3_Q3`g00K9S3f!t~%o^S3gQ3gQ2zO1S3h!yf%iO4Q3bO7O8O8Q!tfA!t@Bf!ul$AO2S3jg010CS3kg010jS3l!sG-@Q3g!#:W,3mO1S3nO2S3o!vX'!#=V'3pO3!tn&S3q!tmajg011MS3r!tW,!t4's!t2+t!t2Bg0124S3u!tNV_Q3`!tI&!uw%3g!uz+vO1S3wO2!tV+xg012XS3y!sx7f9O6S3zO7!v/D!tve!we%{O2S3|!tl+}Q!tg::O6S3~!tg~Q3o!tT'40!tT;;O6S41!tTF!t=@p!u~-mO2S4!wd+43!t$,!u?]j!su+4Q3tO7O8S45O8!s$,g00L^!sn,[O2S46g00M@f0f2Q2eQ1OQ1Q!#F`%Og00O2f0f2O2Q1QO3dg00O!#4N%f1O3O4S47i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1pB0127i284__x!#Cy$8i294__x3!s4$9i2:4__x4!s4$:i2;4__x5!s4$;i2<4__x6!s4$<i2=4__x7!s4$=i2>4__p!t0%>i2?4__p!t0%?i2@4__p!t0%@!#<I@!#>D-f8O2S48!#Co/49!#I~%1Q1:f4!#Vp-Q14f2f3O2S4:Q11Q48f:O2!s0&<O2S4;!s3&>O2S4<!t3$!se%!t8%=!#RS'f7O2S4>Q14f7f8!#>[3!s+C127!s+$8!s+$9!s+$:!s+$;!s+$<!s+$=!s+$>!s+$?!s+$@f0Q14fe!#y804!#@?+CfcO1O2S4?!s?%aQ!s0$3@fafbfe!#Fa+!sh,f<f4f;fVf\f]f_!#N&$OAi2A7__arith!y8$Ai2B6__sat2!s6$Bi2C!s6%3!s6$Ci2D!s6%4!s6$Di2E!s6%5!s6$Ei2F!s6%6!s6$Fi2G!s6%7!s6$Gi2H!s6%8!s6$Hi2I!s6%9!s6$Ii2J4cstr!s4$Ji2K3HL0!s3$Ki2L5heq_!$%?$LO8!#T|&!#kH2f0O3S4@g013<S4AO!#k@-bQ13!s70!$'q&!#N^+13\S4B!sw01O3S4CQ1Z!#[H$!#FJ%!tJ%4@!#xy$4D!yM'ZQ1bO!#[m-!ys%Q1Lg014fS4!$2u$f1O2!tK'2S4F!#Eq$4FQ1`O!#Y9&2Q1`Q1L!x?,!sW-GO!#j[,4CQ1:!uU$!y8%!si$O3g00P=S4HQ12!y'/:!#U<'`O2S4I!#G<%d!sj$!#Tg/eO2g0162S4J!#UC$4IO2!s$/!v&%!tY,OQ1TQ!w;2!$/f02O3S4K!wN3_!sJ5L!wa2Q!w\2!sK$M!w\4U!wN,4K!wN9Q!wI'2!wI0N!wI&NQ4L!wI-4LQ!w32MQ1:Q4K!w3&!sS%O3Q!w-=4LO2S4O!w-0W!uC5P!wA2Q!w<+O!w<7!#\$CYO1O2fWO2fV!#tc@f3O3!w|A4O3!wyA!#zy+!wv;!si$!|Q7!tZ2!#}q&S4Q!|a-!t]15O3S4R!xLB5!xL0S!xL&S!u03!sr$T!x_/T!x_3B!sW3!xo$R!xo'T!xoETO2S4U!xo>!tT$V!xo<U!xo1S4W!va%f0fGO1Q4W!vI<6O3S4X!vIB6!vI0Y!vI&Y!vI3!sr$Z!vI/Z!vIA6!vI&!$<i%Q!sc%!vIAZO2S4[!vI>!s{$!vF:[!vD/!|/D^!|/$\O2f[!|/-!vd78!#gf'!va;9!va0\!va&\!va39O3S4]!va/]!vaA9!va%!t^2!s<$!vq%]!vqE]O2S4^!vq>!td$_!vt<^!vt1!u|>:!u|0!#Y}%4`!u|3:O3S4a!u|/a!u|A:!u|8:!u|,a!u|EaO2S4b!u|>:!yo>b!ymNb!ym$`O2f_!#pX3!vQ5<!vQ0c!vQ&c!vQ3<O3S4dO!~[$e!st'!sI1=O3S4f!vgA=!vg8!s`$g!vj'f!t4%h!vmAfO2S4i!vm>!s{$j!vp<i!yi2!uE4>O3S4k!uEA>!uE8>!y-,k!y-EkO2S4l!u?>>!y->l!y+Lf!y+$dO2fc!#3s0!ul1@O3S4m!ulAA!ul8AO3S4n!#D1&_!sB5o!xF%p!v,AoO2S4q!v,>!sr$r!v0<q!xD0!u57B!u58BO3S4s!u59!sB$t!x9E!|Q$u!u2>B!x9>u!x7Jj!x7$hO2fg!$0M2!u_2D!u_8DO3S4v!u_9!sB$w!u_D!s\2EO3S4xO2S4y!ur>!sL$z!uu<y!uu%g017:!s^&!#wQ@FQ1L!#Pp+!s~,S4{Q!#wf'o!s>/|O!#wf&FQ4|O3S4}eS4~Q4}Q30Q2~Q31Q32Q35Q39Q3=Q3>Q3?fp!#ko+oO1!{&$5!|H%3fp!uf&!#lW,pO!#lW1r!sB,qO!#px5S51!#p{+!sd$S5!#p~0!s]$!#p~2rO!#oF3S53!#q%2s!#oI4S54!#q+8sO!#oL3S55!tj%!wI&O2S56!tj+!s;+!tj'Z!t^37!t^/!xw'!t^48!t^1ZO2S59!tU1:!#r^+w!vA%;!#ra/x!vA5Cfy!vA7<!#rd2z!vA7=!#rg8z!vA7!y<$x!vf,v!to%?O2S5@!y?&xO2S5A!w83!uA&B!yE/z!sE,!uK$S5C!u;5D!v,'!}?1SO3O2S5E!v9-!sG1TO3S5F!vH3!sJ1UO3S5G!tB5H!vW1!s[1VO3S5I!vf5J!vf65I!vb5K!#_w'!#_z;10Q3AQ3BQ3C!#tO&E!s+$F!#tJ&qO2S5LO3S5M!#tq0mO2Q3JO3S5NO3Q3LO2Q!#tY'Q!#tT%!#s=5!vk$O!#tO&!s;&5O2S5Pf8!#tJE4Q3TO4S5Qf8!sF86!sy&8O2S5RO4!s{1O4Q!#t;%!#hA;!s=:c!#hzC!#rVN!#l,,!zn$!#rA,S5S!t9D!#pwDt!#lOZxQ3~O7S5T!sg[}Q41O7S5U!sgZ!#mL<<O6S5V!#nzy!#mc,2zO2S5W!#ll&5X!t_;=O6S5Y!t_E!#nMD44!#urBQ3`g018IS5Z!s7$sQ!#vy,!yP%!s$/Q46Q4!#ex$!#fV$!#fL$!#lP$!#lH$8!#m-$!#l~$!#lv$!#ln$!#lf&M4__x!sL%M!#ll$!#ld$!#l\$i2N4__p!#mf$N!#3qH!#lp,9O2S5[!#5d-!#?,%1Q1:f5!#?I+O3Q!#ld$5[f;!#EX$5[f=!s0+?!s0%4=fA!#8A%!s`%!#m9+Q12f8Q1Lf9!s|-!#lhR!#6V&!#lnLM!#lt4!s+$Nf0Q1!#P-&Q1?!~d$g!#yc,5\O1S5]O1S5^O2S5_Q14p+01@!#mT2|!#<3+}!#:u$`!s?%{Q!s0%!#;;&z!sD%af{f|!sp%!#hM2!#mm,Vf8f?fpfvfwfyp,2RR!#mr%D!#mg$!#lu$!#lk$!#la$!#lW&O7__sat1!#lM$Oi2P!s7&1!s7$Pi2Q!s7&!#nJ$Qi2R!s7&!#nK$Ri2S!s7&!zt%Si2T!s7&!{#%Ti2U!s7&!#nN$Ui2V!s7&!{U%V!s+$J!s+$K!s+$LQ!#Ef@50Q51Q52Q53Q54Q55Q56Q57Q58Q5:Q5;Q5<Q5=Q5>Q5@Q5DQ5EQ5HQ5JQ5K!{<$!#;<$!#;:+Q!{,$O2S5b!#9d+!~<?!~1&j!~1$Q3r!#yq+!}}A!|e$4Q1Lf!$&q,f0!{@$127f0!yG-!wI%!x'<!s+$O!s+$P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$!w'6O:Q12!#MD2FO3!s92Q4{O3S5cO2g018l!#K\1O!$V`&37Q!#M>/5^!#JC$d!sF$!um$!$=L+0!#KJ&g01:;S5e!s?$f!|4$3O3!}t%i2W1l!v7$W!#3+,!sl,!#3C/Q!sj&!sE/!#p$+S5f!#4,%dQ5f!#PkCp!w]$nO2fm!#Pk+!sa$g01;BS5g!s]$!$I,2fLO3S5h!}W+a!sC5iO3S5j!sd$!#l/$Cf0O1!sn3MO3S5kO3i2X1L!yP$XQ!tB$g01;`Q5hO1!si+f0Q!sQ%Y1z!sQ$Yg01<kQ5h!#Of+u!#Of,5l!wB'fLQ5lO3S5meQ5m!#Oc>!#S-'HfuO!$=9-v!#I&'5?O!#I5,xQ5B!#7W2!#OE+v!x&$!#OB-wO!#L#+5C!s^3!#O30y!$A6Jy!uf%n!#H40!#31/!#Me'}!ta2Cf~O!#Mb4p+01@O!#Me3!#Mb1p+01A!$AKI!sR&!#J%2Q3?f~!u@,|!w;0~O!#Su3}O!#Su0!s}$!sE,!uB$S5o!wY;!z<1YO3!v&0!sD1Z!#kK$!#MP<[O3S5p!vBA!sX1\O3S5q!vNF5q!vG3!#@TD!#MD2H!#M'0o!#M''r!#M''!sX2!sO%rO2S5s!s:&5LQ3KO3!#M]3!#M_95O!$A]-!#M>9!$BQ'S!$BA-O4!#N8'5Q!$BK2!#M1B!#K_E!#HH9z!#;FAWQ!$B3'5^!#L|+!$8-ajQ3`!#<J%5W!$=/,!#4h%t!#Ge'!#Jo|!#=p%!#OS'n!tI%uQ5tO3S5v!tO+!v=@v!$9E/!t~E!#N{D!#N\[!ujGt!#MP'wQ!#NnF5X!#M5fr!$E2,!$Y4,2|O1S5x!$Yx%5yO1S5z!yy-!#MOt!s+$!#MA/!s+$!#M9E49Q11f8Q12f3!#A$%Q12f2Q1Lf4f!$h9+!#sz-f8f4O2S5{!#7V$5{!sN&4;Q4<!sT1f7O2f@!#@v/f9O!#M;'4f8Q!v9$!#M/~!#M%<!#LU'C!#:m/D!|@%!%-t$p+01BQ!s3$37!#:/'!#;<'S5}!#w%'\O2!sT$!sx%!#L]35qf8fAfKfOf|f}!#LT-C!x^$!#GO~2Q1CQ5jO1g01>;Q!#Ci+5iO3O6fsfNO6!#CX+sO1Q5hO3Q!#DV'5k!#DC9MO3S5~O3S6!yi%!si%D!#DC$!sQ1NO3S6!#;j$!#D>-?LQ5~!#D>0!sL+Yg01@XQ5~!#<f%5kO2Q3:!#>|0_!t452O2S63!ym'!#Dv+w!#Dv,64O!#Dv&NQ64O3S65eQ65!#Dv>!#DE$Q!#g%'5C!#Dc-zQ5n!#Dc<x!#Dc3y!#Dc-a!#Dc@{!#DcJ{!#Bk5!#D`6!#D9'!#Dc-!{>+!#Df5B!#DfGC!#DfMC!#Df7!#D%$5o!vx'!tb%!#D`2!u5+!#Dc1CQ5}!wJ:5p!uc/5q!#D4@]!$8r-!ue7!sU1^O3S66!uqF66O2S67!#D49!#7L8!s%5!#Ci8vO2S68!s:1tO2!#k-9sO2S69O3S6:Q5!|E$;!#D@,!t/8u!ss,HQ3J!sU<!tS+5sQ5L!sM+S6<!sP&6<!#EJ-!#EN;!#E703!#Dv&Rf=!#XB%=O2S6=O4O4f=!sZ8!sO'<O2S6>!sM/!s=$:O2S6?f=!#Em0!#F_2R!s\29O2S6@f6!$b#,6A!#Fg,3U!sW2;O2S6B!t5/S6C!#m4`!#l_BrQ3a!#AL&6D!#FU`_Q3`Q5u!#F:3!tRF!#E^'{!#6s$E!#n6,!tcD!s=9!uDi!#Da'6F!uGP!$cb&S6G!u:^!#r;x!#EV$5\O1S6H!w6%I!w6O!t6@!$e@'!#X:$3k!y$7!t#`{O1S6JO2S6K!#t_,hO2S6L!t8g6KQ3kQ!$g_%jQ6E!#NM~!#NM51@!#NM&6M!#NM$6N!#NMG6N!}70!w7ci!#OC/!ur[x!#tR:?O6S6O!t#]!$g0;@O6S6P!xscL!#Nw;!s%/5y!#N~$!s$/S6QO2S6R!vWa5w!uV;AO6S6S!#Qt~!#Qt0!u@+!#QJ4!#QTsMi2Z4__x!sL%Zi2[5__x1!#A^$[i2\!s5$!$f1$\i2]!s5$!$f2$]i2^!s5$!#J2$^!s+$!#RL0!#AuS6Q5[!#D+$!#>X$T!#Cn0!#DS%f3O2S6U!sO&9!#D<0S6V!#yU/@!#D[1!#Jy$>f;O3Q12f=f7O2S6W!s>'Q1:f5f?O!%Ey&!#Sh/!sS&X!#F[$6Xf>O2O2Q6!$Sg'3!#A0$YfE!#ST$6YfGO2Q14f=Q!zd%Z!#T81!u]$[fJ!#T;0>O2S6\!sh%Q6Z!#T7W!s+A!#z^TZ!s+$[!s+$\!s+$]!s+$^!s+$!$hr2!#Ts'E!#Jz/F!#6f$]!#Ts'DQ!s3%!#J^,C!#LX$!sV'Q67!#sS2^O3Q66!#U8'^O2Q1Z!st$!t@%5c!#zu5a!si3f2f7f8fAfGfIfQfUf~p+01@p,2HU!#U^-M!|h$!#U^}i2_1!ss%_O2Q1DQ60O1g01Ai!#U7,5~O3O6ftfO!#Ui+DftO1!s@$g01C;S6!#6=$Cfu!#Tg%!zT'!%eF$fu!w-%f0O2S6_!#M^$012YS6`foQ62f1O6!s[,tO2S6aQ14ftQ6!#\:$!t/+vO1Q!s[$!#N-1OO3S6bf2!sn%!sd'!#My%!$S,%!#We&!wW1PO3S6c!s?$!#vD=!u1%dfvO2fu!#vB%!u:%!tj'Dfw!us&!sm46dfw!s^4foQ6c!u#%!#wd>6cO2!tD$t!sd&g01CW!#x:;!uR1QO3S6eO2!tM'!%qx%4:S6f!sf'!$Y-$!%sa&!%{~-S6gQ4H!#ySA!t?1RO3O2fx!u%$4S6hg00PWS6i!sK&!%yj9f0O6S6jO!%De&6hQ!%|[>0O5S6k!#T>$i2`1k!vo$`O2Q!uL/!u3USO3S6lO2S6mfy!vS$4S6nQ!tg/nQ!tG'!tB%!x[7m!uv$w!$ND,!t^ZUO3S6oO2f{O2fyO4S6p!t[0p!t[+!x4'!|M$1O2S6qQ1NO2!t@SV!x,$|O2fzO4S6rQ!x$D1O6!t_,r!w}@1O5!%NqE!t_1W!t_+{!$]K/6UQ14f3!zn1!udSYO3!#ey$@O2f}O4S6s!ugE4!ug/s!ug@4!ug&!teRZ!te'AO2f~O4S6t!teE5!te/t!te@5O5O3!t`P[O3O2S6u!tc&!vQ%!wU,!{i5!sP$B!sP+S6v!u8E6!u8%!$q,07O3Q1O!%,^$!$03'!$qS38O3S6wf0!sS%!sI8:O3!sF%!umN`O3S6xO2S6y!#>Q$!uF$E!up&i2a2E'pB112af1!tD99O3S6z!$s?$6{g01Dnf:!tCA_!w2%|!t@&S6}p+01Df6f0f3O6Q1LQ6}!sc'O2S6~!u>$!$f8+;O2S70!su&O2!sD%f!#kD3<O3S71!sF&!#3A$ZQ4gO2S7!#3U,4g!%1b$4f2Q4hO!$^~-p+01Gg01FDS73!xJ9f=O5O3S74!#4N,!#E?%!$4[$f1!$fV%!t='i!$4]-S75!t<+Q1Gf0!#?+%!sA$6O2g01GNS77g01GkS78!uv%=O2!$V'$79O!%fl079O2S7:Q14Q79Q76!tG-!&-4&=O2S7;!wh$dQ4jQ1eO2S7<!%VE$Q4f!zB%!#Db$LQ4G!$he&7=!s,%>!vK$Q7>g01I3S7?!s}-@O2!s$3pB212!s+%W!s+$!#nZ+p+01!%i6,S7A!{d&0f`Q7AO3S7BeQ7B!#n]:g01J>S7CQ!v6'@O2S7D!v9$!v-'DO2Q5!%Pl&77!sQ+B!va&!#ie2?Q1L!%Y;$!{#>fO3S7E!|:%M!%kq/4nO2S7F!v^-!zq&A!$n'-7GO2S7H!tt,FO!#l[1!s_,B!s_0IO!#ll-!tzGhO3S7J!tz%!%cn07K!sR3CO3S7L!xm0!tT&C!tT0MO!$Hi3!#n/%7I!#n/-7!&2C&!uN6D!sx0NO2S7O!#n:>!s`,E!s`0P!#n?E7PO2S7Q!#q-7O!#M6/N!#DE%7R!sg%!vT&!wc1!sP$O!#q@5Q!sH0PO!$L15S7S!vI&4x!$6p=FO3S7TO!#qe?GO3O2S7U!#qhLHO3S7V!vOGVO!#tT33!uP,QO!#w~1p+01RO!#vC3!s>$S!~:%W!tu?!sO$T!#x>I!sR&!wn%X!ts0!#xD/!xM$W!s]0U!tZ%!%&F%!xM%W!xM8V!xM6Y!sH0W!sr%Z!{p:!#6:$5hO2S7[!vL0!s?%kO2S7\!|-6GQ62!|n7!{s2GQ6bO2S7]!x=G]!x=;!y61sO3S7^!zU>t!$>GBu!#y9PvO3S7_!u8G_!u84!#@l%!$OA5!#t4,!y:$`f1Q5OO4S7a!$OQH!#jN'3!v0$bQ3k!#iL&l!s+,5tQ3jO3!sK$Q!$:G-!#auK!u:,!#>?%:f0!#>u$!#7{%f2f0O2f1O2f2O2O3!uq$!#\K/f0!#7x&p+01]!#7x2!w#$cO!$Tg$!#Y]ki2b!$T|%!%D=$bi2c!s7&!%D>$ci2d!s7%2!$Ve$di2e!s7&!$RB$ei2f!s7&!#>[$fi2g!s7&!t|%!%D^$!$Uy0!vE'Q6xp+01G!vI+!#F=$!&,S07d!$1E+!#;kAaO3S7e!#;k$H!sk1!#Su$1Q!#Da10!{n$f0!#Da,!#D25!#:U-=!#:U/g!#3b$7g!#B='h!sj$!#D=/!$V3$!#F0$i!{p'!s4$jO2Q!#D',!#Cx+j!ss%!&I8$2Q!#Co$!#Cd,Q7iO2Q!#CR&!&Ht%7lQ!#CA8012Yf1!si$e!v:&S7mf0!#]a+ZQ!#H0$!uo'71Q7m!s|&m!s_$1!u/&!%/j$O!#H-2FQ!#H%;<!#O+$1Q!%0F+!%#X+dO2!$Um0!vU0Q7m!tg$S7!%&v&4cO2S7oO2!#D4-<O!#Go&p!#Go2p!u;&pQ7oO!#Gl4!s`$:!vu$!$~'0<O3!%ve%!w8%dQ7nO!#Gw1!v$+S7!$0a%7qQ!#Go&<!wO5!yv&!z@0!tL$!{+1bO3S7rp+01IO2S7s!t%&s!zb4!z&:!sQ$!yu$tQ!yx0!ye?t!ye-!&JY%7u!ye6!#QMOc!#@i$v!uB&!z9%!%>#@?O!%>#0!sD1@O3S7w!vR6eO3S7xp+01LO2S7y!u8&y!u^$w!yR'm!wN/!zy+J!zy=@!zy'1!~m;@!~m0zO!~m%z!t:&Q!{V4m!{VByQ7wO2S7{!#3-&zO2S7|!{V&!#M'$S7}!{M3!&KP%7}Q7|O!{M5@O!{M:@!{M2mQ7{O!{M2!vT+S7~!t5&~!{M+!#3v5!th,4n!wF$Ep!#Mw$S8!#6m$Q80Q4p!wN4K!wN=A!wN97G!w6&GQ4!~</4q!w&?80!#OF$81Q7H!#3O0AO!#3O%8!&<-282!u1&2!s[$!w$4A!w$+4r!vp0oQ81!vp3o!vp+8!#Bg%83!vp+A!vn5!}%Ng!#_y&M!s,%!&2j37L!wZ$Jp!#M%$S84!tP&4!s>$L!#D?8CO!&Cy4p+01N!wz=D!wz:!%U=%7NQ!%6g$!sF'!|2,w!|2A!~\5iO3S85p+01PO2Q4vO2S86Q7O!xK1D!xK+!&P7287!uz&7!s[$!xK4DO!|M:D!|M2wQ86!x[3w!x[,8!t5&8!x[+D!x[5!v|-O!v|=E!v|:P!v|&PQ4x!u@-4y!vpQjO3p+0!%j,$!s@1EO3O2S89Q7Q!v}1E!v}+:!v}3:!un&:!s[$!v}4E!v}+4z!vm0xQ89!vm3x!vm,;!s}&;!vm+E!vk3!|HNk!uO%<!un&!yd%!%?F0!sA$!wZ=G!#8|CH!#8|-8=!wr%8=!#TW%!{p47V!{pSmO3S8>p+01T!x%5H!uX%?!vo&8=O2S8@!x41H!x4+A!x43A!w5&AQ8@!x46HO!|3:H!|317VQ8?!xD2!uv%!xD%B!t5&B!xD+HO!|15!w$;I!w$0!$Q[%8C!#4~2IO3S8D!w;88D!w;SnO3S8Ep+01U!w;5I!w;%!#b&&8CO2S8G!w;1I!w;+H!w;3H!v+&HQ8G!w;6I!w;;I!w;18DQ8F!w;28!#4''S8!&SC%8I!w;+!%h7/!|WPoO3S8!#c1%U!s,%T!%T6EK!x$0K!x$&K!x$3KO3!w}85h!w}SqO3S8Lp+01XO2Q5iO2S8M!v@-!tf&L!tf-O2S8N!x&1L!x&+O!x&3O!vs&OQ8N!x&6L!x&;L!x&15hQ8M!x&+7!%_I%S8P!t,&P!wz+LO!|53!v@0k!v@SrO3S8Qp+01YO2Q5~O2S8R!v@5M!v@2S!v@1M!v@+T!v@3!#dI%8TQ8S!v@6M!v@;M!v@2kQ8R!v@,\!v@'U!t,&U!v@+MO!{:YsO3S8VO2S8W!v,&!yN%!#L;/!w0+6b!w0Su!#<^$\O2Q6cO2S8X!w,5P!w,2Y!w,1P!w,+Z!w,3!&Tr%8ZQ8Y!w,6P!w,;P!w,1!}@2PO3S8[Q8XO!#3^1!%g''S8!#dH%8\!wH+PO!z`1!v517cp+01]O2Q6eO2S8]!u}5Q!u}2^!u}1Q!u}+_!u}3!&U#%8_Q8^!u}6Q!u};Q!u}@QO3S8`Q8]!u}3`!u},!&Sg%8a!u}+QO!zEWw!#IT&]!s,%\!%XO2!yv;x!yv%_O2Q6lO!#rx5S!vt0!vq1S!vq&!vn2!sH-T!w;+b!u`&b!t15T!t12!wG4T!wG;T!~M2F!u[9yO3S8!yW$`O!#<v3!&aY%!wi05F!wi,d!u/&d!wi+T!tu0!ul6U!ul+e!sc&e!ul5U!ulCU!ul;U!ul2!xI:zO3S8fp+01aO2Q6o!u\5G!u\,g!tw&g!u\+!%u0%!zEP{O3S8h!zA%a!s,%`!#=x3!vI0W!vI+i!tP&i!vI5W!vICX!vI;X!}X@XO3S8j!v\9}O3S8kp+01!xo$a!s_3!vl48j!vl,!#eN%8l!vl+X!sA%g01JofYfUfOO3Q!$?h52f0f!&_Q/!&|Q2!$1y$QO3S8m!#5~,W!sJ3S8n!s<3ZO!%~g,7!xD$0O2S8og01LBS8p!sT3Q!s92!s}$qO3Q4!#DP'pB0121!$?^1!uB-[!uB'!t|/!ti5[!ti-8o!tF3[O3Q!tF8!z[Op+01A!#5}&f!s,%e!$@02!u0-]!u0I]!u0@]!u05!t5&6qQ12f1f!#9g+R!x=-X!t53^!t5@^!wr5!%4$$1!}|Vp+01E!vG'j!s,%i!$?a32f3f`!zg@!''Q5W!sG5!s91a!u]@a!u]54!sW$4Q!vz-!tZ75!tZ44V!tJ3b!tJ@b!tJ55!sW%!$;<6!t>'!wBWI!wB'n!s,%m!#=b0!uR47!w-C8!w-5e!ub@e!ub58!ub-6w!uR-!vn+_!t23f!t2@f!t259!sW$6{!vQUM!vQ&22!s,%1!#A53!ti1;!v05h!t|@i!t|5<!xl=<!xl+!sw<j!sw5=!sw==!xQ+!v6QQ!v6'6!s,%5!v60!td5l!td5?!td=@!td'5g!sr6AO3S8rQ8o!y:+g01MKS8s!u3&8s!#9y$!#9M$tO3Q!sA4!sz3BO3O3S8u!tb+!sz$hS8v!s_'!sm$!s4+!sO$O2i2h1ppB012hg00SSS8w!y-&!t@6rO3S8xO3S8yQ8y!t6'!s{-!sB$zQ8zO3!$@9%8yO2!s1'!%:5$!u-2nO3!$Z~'!st%EQ4n!t&+!#?}1nO3Q4o!#[e${eQ8!'?S,8JQ4s!s^;oO3S8|Q4t!y?UV!t<%}p+02;!yB%:!|R38LQ4v!tJ;!vT$~Q4xO3g01NEfFp!$5h$:!t<6YO3p+02?!vT+1:p+02!'>8-9!%Ue'!sn%90O3S91eS92Q91!%3W;!$Cs,xO2S9!%v3%94!#EP%93!$Cv9zO!#L9%!$<|095!$7U,!#Ed%y!#Pv096!$7b0E!sw+!sL-Q!$@t9{!sr27!tN38!$@t:|!#^T-99!%sg39:!$5}599O2S9;O2S9<!$6'-S9=!$FY&!wv7aO3S9>p+02GO2S9?Q8hO2S9@Q97O2S9!%7a&9@O2Q9<!t@'G!sv<cO3S9Bp+02IO2S9CQ8kO!#Q15}!#Im3!v:1D!$=Z$2G!sa'Hp+02F!$>9%9E!tW%!u,&!u~0!sP%G!$=Z42I!sH0HO!$C%69F!$;e8}O3S9!v@$H!$;h;~O3S9I!y#3_!v@3@O3S9J!tH5K!$;t=p!#F_$S9L!x{5M!x{7LO!$;z1S9N!$CN-2I!}A%O!$CQ12JO!$CQ72KO!%:n3S9P!$CQ42L!&#@59Q!$CT:2LO!%:t3S9R!$CT42!$H{/2M!xx'S!xx,!$H{72N!xx6!$H{/2O!xx9T!xx8!#G_$3O2S9U!xx;p+01kO3!xxDlO!$Ah3S9V!xuBmO3S9W!w%5X!xu7WO2S9Y!v}3Z!%LX-!%<8_5sQ!%Y?,!&#D@!%:;=!s1$6=f9!%9O12!%Y<<!sY%C!%8s/9[f4!sF1>!sF1\f6Q6?!%;F0U!%:m2!%9YY!%6fh!%zs'9]!su+!%69~!%69\6J!|E$!%6-+S9^!trZ!vYi!%Zh02|!#57$_Q5WO3S9`O!%<}]1@Q3hO1S9a!uj2!%/;Y!&#4GQ!%:++!%6p}!v7,!%43^!%:PD3gQ!%<S$!y[$l!}T$MQ3|!$MQ+!%4ZG!tN96S!%4tAI!x=$s!vnd!%7l;BO6S9b!%7luCO6S9c!%6=\!&/B;DO6!s|-45O8S9d!%5#|!s+$Z!s+$[!s+$\!s+$]!s+$!%4S6B012Ni2i4__p!&tt$ii2j4__p!tJ%j!#:c]6Q!%4U'8!$WX712Q13f?!#=22e!#J,-f=f5O!#Iv'!sS5f!#_5-;O!#iP,!%4h+>f6O2!'\S$S9g!sF%!%5C$<f9!s@$C!s]$fEQ14f>f7!sm/!%73$9h!%4z$1Q9h!$+I$!t3/f;O2S9if!$&9%!s<'=!sl/!sI$jQ14f;!$KH$!u>/!s+\!%4x~!%bs%!s+$i!s+$j!%52,2SQ9YO2S9k!s6&R!s6&l!#DZ'1!$01%!#L17mO3S9m!so$O2!sI9HO3S9n!#C_;!sE$!$C7%S9p!tE$!#Lj'!tM&S9q!#OK,rQ9oO2S9s!#Ep/Q!#:b$!%1`&9rO2S9uQ9qQ9n!sm$Q9m!%6a$2R!uo%!%6^4!&2U'Zf5f6f=fVfkfsp!%7<&Mp+01N!%6V-N!~?$!%6Vpb!s+$c!s+$d!s+$e!s+$!$[%0!#UV@94Q95Q96Q98Q9:Q9=Q9AQ9DQ9EQ9FQ9HQ9KQ9MQ9NQ9OQ9PQ9QQ!#Jg19SQ9TQ9UQ9VQ9XQ!#G-g6;!#F{L9[!#Fv'9\!#Fv-:!#Fv4!s]-5R!%xp-!#F,0!#G='5Q!sw,A!#FQ~!#FQ/!#E|,!#B-K9aO2S9v!#A|M!#E/~!#E/P5xO2!#E#%w!#E#[1@Q!#DwTq!#D1}w!#D1~Q!#B^%!#C|&3i!#C|T!&L[]!%P0F!#Bs<!#CY]40Q!#C>/!#B;6!#B=~!#B=F!s+$i!s+$!#B,]6VQ9eQ9f!#fR$f3Q1:f7!#fn-xO3Q!#@l0=f:!#@l+4f6f7!#?w$6YfF!s0+H!s0+J!s0&[fLO2Q!%N@$9hQ14f<f=!#@@k!#@F~!#@FGV!&Iv/9kQ9lQ9pQ9sQ9tQ!#>6&!#>12!s_%!#>6<p+01m!#>9%C!#>9%2G!#>9,+02P!#>>-!#=r$!#>>~!#>>9f>p+01o!%JP%8V!yu$!yJ$0!#Bd8Z!#n&$@O2S9!$f<%9yQ1:f0Q7!$%S%!{B$!%KK&7^!sy+!$1l2tO3S9zQ!sm0Q9zQ!%NM$!sn'f_Q7T!$oi$!se1F!#rc%!#@P~!#@P7!}<,!${Q2!${7-!#9$m!#[K$!'N,'9{!sVBsQ3r!%mU+!#6L-!tLWjQ3`Q7b!#<i'!sS?7bQ3r!$}f+!$}<,O7!#6wN!#5B,!$1Q$4f1f!$,i+2!&Ww$!s9$S9!+6{%9|!s:%!$d/%!#3c:f0Q9Y!#Kx%m!}D$O!t[%!}4~!}4;O!'H,&!#x+$!$|-&!|v$!|E'!$5U%u!us%R!#x}%4P!$&O2w!#}[&!#~y4x!$#m4!%zo$4Q!#z&&fQ4R!#z&:{O3Q4Z!#{KTbO3S9}!#{D$G!s,%F!%F$'k3Ec!%F%$ki2l3En!s3%li2m3Lg!s3%mi2n3Lk!s3%ni2o2P!s2%oi2p2N!s2%pi2q3H!sX&qi2r2g'!y[$r!#St'!#4f$2Q12!s0$f!#y9%!$1s5p+01[!$+K'!v'%W!sG3\O!$-l3v!wC=w!wC4p+01]!$+5;p+01^!tQ18c!v|6_!$';+!ww3zO!#p+6`!$2,$!#87$!'oB&1!$KQ,9}p+02HO2S9~f0O2Q9;!$J~0!|w$Z!%/?$012YfWQ9>!$&g$!sp-9?Q9>O2Q97!sd1{!sd+!%]6&!#7v0|O3!{Z'2f0Q9!+5T%9C!#9T$!#T=%!$GJ'!tQ&hQ9}!%_J&12Q9}Q9!$uS%9~!uK%!#V07f|O!$p7+!v2&k!tM$2Q1Z!&[5$!t-$mQ9B!%LT$2Q1ZQ9B!sV+9I!sV'!$VN&!vS$!$VM,!si&^!wS6dO3S:0!t#+!$W8':!si2!t:'J!v9+!$_y5p!%Rc%!sj%O2S:1!{T$Q:!'t#$!tW'c!tW6eO3S:2f4!%,9+!t,8!$|,/:3!t,&3Q:!v`/9L!tt-!zo4gO3S:4Q1:Q:4p+02MO2S:!+Bw%:5!s>%!#>:2!{-7fO3S:6f5!u$,a!sI87!sy$7p+02LO2S:!$r3%:8!s>%!y,&:6!xu+!$/b-!++Q-:9O!$/b,gQ:9O3S::eQ::!$/_Ep!%5?$S:;Q1!%LW+:;!$/_8p!%&`$!$05$:<!#dW23!#]%&!$/J6!sb&!wn+O!$/M:p+01J!$+;1!t61!$/J7p+01!$f{/:=!%>IE:!#JK0!%I@'2T!#_]/S!#~q-!sE$O2S:>!sq0!sP%T!$#C5V!sH0U!$#C6!$&h/!sj$!$&e2!s]$!$&e5!%E2%!v@=!sL$W!%G5L2WO!$&_3!$&\5Z!sZ0X!v?3!y8$?!t+6Y!v?6\!sH0Z!v?9!$3x;25O3S:@p+02[O2Q:@O2S:A!yn8P!$]62!{V&!&@n3!s\0Q!s\9!$4b<27O3S:Bp+02]O2Q:BO2!t#8RO2S:C!zq-DO2S:E!y3;!#3s226O!&_O=!tV+!'-#@p+028O3S:G!y]A!s[49O3S:H!|rGH!ye41!#Kg7!#c3$7`f1!$'%,:I!%H5Ij!%H#3s!%Gy+!#J>&!#IZE!tk&!#Fy$!%Ct%!+/J$!+e:$!#I'-f0!xk69!#Q;$_O!%Eb$!#I0|!%FM5p+02MQ1LQ:5Q:4O2!%F32!#:'3hO3S:Jp+02NO2Q:JO2Q!#BZ,!#@h'!zv1!ze$K!zv-!'^h$!#8w0!%/O&!#Bn'6!t4$!#S3$!t-&!s8$!t18C!$gp<!sE&!#C5&:LQ10!u\&!%&3:p+01EO5S:M!uT-Hf0!#5l$i2s1v!ts$s!vL,!tZ-EO2g01ObS:N!v]3!%-F$:O!yH-f!&SC'!ss$OQ1Q!%k+&!t#3!}P$O!s\$!sz&Q13n010!s#$20000S:P!z7$3i2t1b!s~$t!#>J$!%JT$S!t`6fz!w%+:Of0O3eQ1HQ:MO1g01P!uI%p!#Bt$O!w[&l!w[,!$;&&f0!#G2+!$:t&!y2/p+02QQ6_O2!s3&R!#AV$!us&p+02I!|F$!x]1PQ76!sY+Q!%g|$!t6+!sn&!y#$f2O2S:Q!zO1!sF/3O2O2f0!yv+0Q77Q!#@W%S:R!#F=$!t{0!st$:RO3g01R>!yi2!%-2&f3Q1LQ9Wf!xH$S!t@%!#B\$9rO!%gz&3Q9rO3S:TeS:UQ:T!#B~/!+@X,S:VO!#B~,nQ:VO3S:WeS:XQ:W!#C%INO2S:Y!uP&Z!#:T&Y!#C+<!$wm':[!#7{0S:\!#=W0!#eN$S:]Q!#=E0f;O2S:^O!#=@7!%Jv&!t$1_!#>e5!sW'=O2S:`O2S:a!#>c+\O!#<e/!&6d%!t>/^!s@&?!t>7b!#;_%:GO2S:c!#;O+:H!#;9C:!$A`5:d!#;9A;O3S:e!$A`3:f!#;<6e!#;<2S:g!u#%f@O2S:h!&;,+A!t}1f!&{A3S:i!ti/fC!tR5j!tR5fC!tQ5k!#l5%!#<j2!'-7-!#sUr!&Fi,!$3@83!$3@04!#_sG>!#nO&!$-\/!#==%Q6q!un-!#=D$>f0Q12fC!xG6=O3S:lO2fCfG!%]vq!&8O1u5heq_l!s5$uQ!#3A$!~hA:ZQ:\Q:]Q!|n2:aQ:bQ:cQ:dQ:fQ:gQ:hQ:iQ:jQ!xT+!xW6!#B--!xWQ!x&94O6!#foD!&tz9!#|YK!%dk%:m!#h4&:n!#f/M>!#ti,1f2!$pY$0!#3r-L!#f?&!yK48!yQ-!y{+CO2fCQ:lfG!#etq!yC0!s+$uf_!y<}!y9F!#HAD!#H;':m!#H6_:f1Q1L!%i&$!#H64!w6$!#Gxq!w46!#>o%9WQ1:f3Q:S!#@+-!#[33nO3S:o!#43%:>!#w[%TQ!&BQ-p+01NQ!+3f$LQ:of4O2S:pO2f0O!'?v$_f0O9Q!&>_:!#9C$p!#;F$!#I[+SQ1:Q:<Q1d!sK'f4!sJ%!$i:$v1j!tN$v!$|\84!#IP-!uO5oO3!$?q$!tC1TQ1:!#?O1J!#?O%!tW/5!tW,!tR%!#kbRo!$nH&T!s,%S!$|h9!u<A21O3!$@n$!u<1V!u<5L!u<67!u<,!tA&!#rI%!tA?2O3!+82$!tA1W!tA5M!tA-!sy&!s`+!#o3R23!vO'X!s,%W!$|p34f3!u-?4O3!#D7$!u-1Z!y|$[Q1df4Q:!'xO$3g01SSp!&$0$!toK6!to'[!s,%ZO4!u{$!zW-!#70%!#M6-SO2S:qQ!#N54SO3S:rO2S:s!#7k$:s!{+6!sL$!$jJ$:u!t2$!vt0f2f1O4!&;oCp+01T!&;r$!$pg%f2!#Pw?UO5!%0}8!}'BVO!uv3VO2!us6VO3S:vO2S:w!wx1f!$EU$:Q8}!z'2VO!#\o&:v!sX'!{P+Q!sn+!}g+!vR%x!#[N%!un+1!un@T!unZU!un4U!un8UO3S:yO2S:z!un2!'pn$!#3[AU!~$$!v61U!v6,y!v66z!v67!y\33f2!y\JUO6O!'Jy%S:{Q:x!sq34f3!sqJV!sq,g01T!sXC!'qz,!'qs-p,2HK!x%$f!#AI$>f0n211100001012!#W/$0!#K0,si2w1!$8/$w!xW&:uQ:{!#Ao,s!s+$wf!~t3:BO2S:|p!#O_$S:}!~n$!#Xs0!~f-:qQ:PO2S:!'EE%:~Q!~'%!tK$t!#ZH%:F!#3F2:!$Lt,;0!sb%;0!#sq-!#TZ%:D!yW+=Q:DO3S;1eS;2Q;1!#T|/a!#T|,;3!#5u-8Q;3O3S;4eS;5Q;4!#T|IXO2S;!,7t$S;7!u0&;6!#T|<ZO!$yf7;8!#Sk%d!#96%D!}n$;!sk&!s@$O!#Sh0EO!#Sh2f!s@&!%E[%!t/1!'-,'!#9&6?O3!sv%S;!'rd-!sQ7@O3!t/%!#rR2!sQ5AO3fG!tZ7!'s81!sb7BO3fHO2S;!#rY3S;>!#TR5;!#r\3S;?!#Wk5h!vB&I!ud%@!v~,h!v~2J!v~4j!s@&K!uJ7A!#lI;DO3O2S;B!#lL>E!$rpD2F!#X65;C!#X6AGO3S;D!vb5E!vb7D!vb5!${9%fLO2S;G!#X6+!&B`1fN!ti5!'u5/fO!tR5I!#X65OO2S;J!tT3K!$ENJ!'/c2:!'M{,!'02=9!$ta+!sM0!'NJA!s+&!$te%:Q3U!$TN-!s=,!$TX&6!'/B@!s+-6?!$UN-!s204!s2-3!t::!s6,6@!t:%O!$ti~!$tiC!$lU'5]!#6z$L!$S#U9_!$RrN!uD[9{!tbO6M!tbO!sv?;LQ3kQ!#Xe'!$U$|!wB-!t^C`!$B{8!t`s!#[`$6K!#[`$;M!tnIM!tn~!tn+!z|-6H!$Z3'Q!'z#{!$|503vO1S;N!tF-YO7S;O!wQ}!$I3+;P!#a]:>O6S;Q!uwE!'{?D:n!tbA:m!xR2!$Xr~!$Xr1!'%LW!'%C-;!#;V0Q6V!#Ex%:Q1L!+h`$!#Q?$9iQ12f;!$s7&!$:{1!s?%S;R!#F}%Rf!&_c/3f:O2S;S!'{P&;S!#nA$1Q4=fCO2!t+$!#Gy+f9!sV%T!st&T!$t'$!tw/!s+P!$X_`!'#g:2o!#A;;IO3S;UO2S;VO2S;W!sW&nQ!s6%XQ;JfO!#Q7,!,M3$Z!sJ$!t$%!$@C'Q;U!t#&!#Qg-dO2f2f7fAfSp+02<p+01ip+01j!$XV-!#c8$!$+>v!#cP7!#So3RO3S;YfFO6!#~v5!sC$Zp+01H!$?b+!#Mg$C!#T;5!sU$[O2S;!#wk%;\Q;YO2O2eQ!%L_&p+02[!#V1?R!#V1G:tQ:sO!#UI/!#\_C8!#Gf$]p!$6B$S;^!#UzF!+<h$;_!#N>1SO2S;!,2E&:rO!#V$4!tm'!#V$'S;aO2fyg00S9Q10Q;af6!#RI31Q!+rv%!ub1~!ub2!u2+!tg%!tX,P!tX,!$Cx'~!tX2!#S/'B!w$,!tD7;0!tD;6d!tD'ZO2S;b!t?1!s^%S;c!tB-Y!#TK3!tB5f0!tA>;]Q!t6$!s|28w!#4p+6O2S;dQ14!,z{&!u>$F!$f<$!sz-:}!sz&:|!xD2RO2S;e!#S_%S;fQ1df6Q:!+o\%f2Q!#Ua$!#U0@;7Q;8Q;9Q;:Q;;Q;<Q;>Q!#PS1;@Q;AQ;BQ;CQ;EQ;FQ;GQ;HQ;IQ!#KkL!#8z%!%@|1MQ3J!%@|O!#JG$@f7Q6B!#J61!#KJ26!#Ju+<!#KJL>!sS/!+AA-!$yi/3!sw/!#K'~!#K'B!#J>'!#I7N!#K`%vO2S;g!#J~~!#J~&!#D-K2{O2S;h!uJV6K!#K[j5t!#xe+5Wg01V>Q10Q42Q;gO3S;i!'Nu~!'Nu%!xE-!sS?9!#Ga0;!%NY$!#J;a6FQ!#FhF!#Iab2|!#IY+!%A`{!#Oc$!yf+!'N|c!sw%6!#TxQ!ya$7bQ5tO3!$#Y,!s=+WO3Q!ym-O!${Y~!${Y:!'L?]36!$yr$Q!,2K$!#Iw/36Q48Q!'LN1!#rL+f5Q1d!${4$!#J8&6\Q12f>!#;O$Q11Q;d!&Y0$1Q6Y!'#Q$1Q6[fD!${?%!#B,+f8f9O2S;j!+FG$!#<x$j!+G%$d!${_&!#n5&!#Ih~!#Ih1!${I-!#It5;WQ;XfOQ;U!#I&%o!$z[4;JfH!#>=1dO!#js$!#J$$!#Dp4IO3!#DX&f2f7fCfS!#IM8!#I;$!#IM~!#IM,O!&lF&!#A25Q:D!#A37!#@i'!&Pg$3O2eQ!#I~&a!#IO7kfGO6Q!#J,0!tA6;YQ;\!#BN:!#H7,;k!#vx$;!&3`&;!&<K%!tf%!s:&!sp'3O2e!#?N$!ui$_O4i2x2E!$-N$xi2y2H!s2%y!$7,$n20!$La&121!#t`'12_!s+$v!sL7!#u1$i2z1!$tg$zi2{2Hm!s2${!s+%i2|2E!wN%|!s+$Wi2}4Bmo!$uG$}!tk%i2~2B!$3]$~i302BlpB2130i312B!sv$31i322B1!s2$!sP&!sh'012!'G3$l!s+$m!s+$n!s+$o!s+$!%sO$qfGf0fCf?f;f7f6f2f1O=i333Egg!s}$3!sq/!v4?2!t92!v`Ho!sLHp!sLHq!sLHr!sL+1!wz3!wu&342_HpB0134i352Bh!s2$5!s^7!t+4}!sLG31!sLH0!sLCi363Ev'!sS$6!tmH~!tGH2!sL=i371B!y-$!#;;$_!s2'012a!}]$OQ6zQ4AO3g01VaS;l!$375!'@a$!'8g%!,}y&g01W@f:Q!'@t2!'@d%1Q!-E{,!se$!&\V<;O5O3S;!&8f-!$[v+70O2S;nO2!#7X&f;O2S;oO!&CC0;oO2Q14Q;oQ;n!#O,$p!sG-!#^N%7!#~D%!'BD,O2S;q!sM'g!t0-rQ1f!sz%1f!&;V'!s@$!#W$'!s$%!vx$0!t\07!&B\%7d!#Pc'tQ11Q!uZ1Q7d!t{$Q!uD'!u%%!t]+;r!&>>$!#:Y&!s|%eO2S;!&u%%;uQ!t\1g01XWS;vf!$%@0!#7'07r!x9%!-&m/S;w!sz&w!u&&!x,0H!x,=>!&a]'!uN'!t@%!&u~$!-&80;!+pe&!#^q%f>O2S;yO2S;z!xQ-!s<${!xQ3{!to&{Q;z!to+!xN0;!+zN%;y!xN-!xK2>O2!vu1;x!vu+!%01%;|!x_+>!xZ1!'Ck/!-#@,S;}O!$+q&dQ;}O3S;~eQ;~!$+7<RQ!';z'1Hp!'<i&!$qc1!'<\$!$qc4!':J$!#DP2!$qc21R!'9rMR!$qcF1UQ7!'9P'p!$5N%7X!su'Gp+01WQ7Y!tj5!u_$8|!$m|<fp!$$SAfqO!'7+@8~!ucF8~O2S<0!u_1!%E4P!#Yq2L!+0%0nO2Q3I!#~E5!#~CH!s6%Tf4!#|k%!#YY15P!#Y%-!#}I6?!#Z9%:!t0@5R!%U10!%U/13S!$#$:O!+tw~!+twV1@!#~V%!#W]N!#Ra85V!#WwA!';t36IQ3iO3Q3oO3Q6IO3Q3rQ!%V@+!#{=~!#{=$M!#{=$<1!#X5G<1Q!+#fm9!+P'$i!#ZcI!#yp[40!#Y>^;P!#XdG5w!sH+6PO!#xv~!#xv<B!%RX+S<2!#4DQ:Q3;Q9j!#5u/11f;Q14!#>B'f9f6O2f3!-[:%!#y&98f2O2S<!%4m%<3!%l^$Q12!,bV$Q11Q4>!+uS'>!#y%&!sk,!t3$CO2Q4=fF!#UpI!s+/!#xfm!s+$!%R5%S<4f0Q;v!'ya+YQ<!'1:$p+01X!s3&!#Al88!&|3%YO!-3C07Z!sI,~!#@f'rO2Q8Q!'yZ%X!t9%!#W22f6f?fefifRfS!#VEv!#V31!#M8$82Bx!s2$8!#J{>2137!#p{%an0112t00020101f0!+r,%a!s+$ti394HinF!sz$9!+OT$6Q18Q6vQ1<O3Q!#Jq7!#vz;f\O3O2S<5p!'hV+A!#K9%Q1Jf7Q1:Q!sD%C!sD&f3f0O5Q9x!t&$L!t,A]O!&Q\%D!#En/<6!sc$1Q!-m^%!&W{$!,`J$!-l,$!-k[$!#LB0CQ!-jS$!-ia1!v7$!#QU$!#Ew$4Q1:f8!#D\,<7!-d}G<!&S&2!-TL3!sH40Q<6!-M0<<7O3S<8O!&iq2<!%>3%<8!#Ir-!sD+!-[~%<6!#J86!-X'6<7!-=<;<7O!-=<;!t7%eO!#H{'Q<7O!-`B/O2Q!#LK$!vq$:!vq,!-hmHK!vnC!sH40Q7d!-Px=KO3S<9!vn59!vP&9!vP-!#Oi$!#Ro,!-@{5K!-cx<K!vV0;u!vB+1K!vB411Q!-oy%!-oZ,7fQ!-o7'!-nt07!#RG%7f!xO7FQ!-nC:!s^%!wv$!-n6/!wj&!wI8q!w#/!-lb2!}o>d!}o'!-Q,0<:Q!-lZ'!-l?0<!'6d%<:!uK7IQ!-kf:!s^%!uK$!-kY/!se${!u#>7x!to%L!to1;Q!-jG&!#U{1<!'7V%<;!to7JQ!-iS:!s^%eO2Q!-iF-!w:0!{;1!-h]30Q7KQ!-gE&!-g&17!-\G%7K!td7MQ!-fQ:!s^%!td$!-fD,!vM>85!vM%P!vM1<Q!-eQ&!-e61<!-e6%<<!tg7NQ!-d]:<!-d]'!-dP+!vK,!tg'!';-$!-N5/!~U=2BO!$<,'!-bk1!{,Cl!{,'!-Ma/S<!-h+%<=!uS7QQ!-bq:!s^%!uS$!-bd'!td$L!tdA8>!tT%T!tT1!'u[%<>!tT7RQ!-a9:!s^%!tT$!-a+%Q!#\q0!&L-$4Q2O!#9V6!vRCp!vR'W!t|1!-#U$Q<?!t|7UQ!-^s:!s^%!t|$!&|3'!vJ@L!tL%X!tL1@!tL&@!tL7VQ!-]U:!s^%!tL$!,$+$!#`;6!'0d$Z!t?1!%1R%<A!t?7YQ!-[F:!uF49z!uF%[!#FG1!tc%^!tc$!#]}-!,kN,S<BO!#]}&uQ<BO3S<CeQ<C!+jI=p+01`!#\X/!-F9/p!'$m&2Q!#]#1`O!%N^3!-#8+!sH$!-Ha%!#\Y7!sj-!#_:2a!#_:9b!#_:Gc!#_:Mc!#_:Gf!sZ0d!v<3f!v<8e!v<6h!sH0f!v<>9L!%Nm?1BO!&U9D!'Rb%!vM=!sX4DO3S<D!v\F<DO2S<E!vX2<2Q!#O#3jQ<!-r~$p+01i!s3&!#3\F!t^+!+2;%j!{t3!vh-hO1!sD,Q<DQ:KQ<F!#OC%!#~E$!#OC8vfzfcfd!#OC~B212Li3:3_H4pB013:!#ODD!#t<$;3_H3!sS$;!sSE<3_H2!sS$<!sSE=3_H1!sS$=!sSE>3_H!s3$3>!#uEG4!#QnDi3?5HinL!#vj$?f0O1!#y],2!s^$!s'$!tR'@3Hk!sS%@!#z4Bi3A2!sR&A!#z:DB3Hin!te$B!+JF%f2O6i3C3Hy'!s>$Ci3D2Hy!s2$Di3E4Eva!#~x$Ei3F3Eop!s3$!#Sf$4i3G2MM!s2$G!tx?2!tx$H2UM!sd$Hi3I2N5!s^$Ii3J2N!yB%J!udEK2N!y;%K!x9EL2N!y:%L!sREM2N!y9%M!#z]>N1a!u7$Ni3O2LI!sW$Op!xuF!#{1$2!t1%<i3P2Ev!s2$P!uiC!sL$=!sLH!zof!v'%Q2Lg!sR$Q!sRER1N!sQ$R!sQES2G!uw%S!w&?T1A!w&$T!s]${!sW$B!s+$C!s+$Di3U4Hin!#\1$Ui3V2Hk!s2$V!sX$si3W2y!{y%W!s8$!#\#$X!s+$!t[%`o").
Qed.
End Rep.

Lemma land240_small' : forall op, 0 <= op <= 15 -> Z.land op 240 = 0.
Proof.
  intros op H. destruct op as [|p|p]; [reflexivity| |lia].
  do 4 (destruct p as [p|p|]; [| |reflexivity]); cbn in H; lia.
Qed.

Section Rep2.
  Variable wl : list Z.
Variable ll : list Z.
Variable root : Z.
Variable ty : codetype.
Variable table : Z.
  Hypothesis Hll : Forall (fun l => 0 <= l <= 15) ll.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hroot : MINL wl <= root <= MAXL wl.
  Hypothesis HM1 : 1 <= MAXL wl.
  Hypothesis HK : TM wl (MAXL wl) <= 2 ^ MAXL wl.
  Hypothesis Hns : NC ll <= nsyms ty.
  Hypothesis HU : used wl root (NZ wl - 1) < 65536.
  Let HW := HW' wl ll root ty Hll Ewl Hroot HM1 HK Hns HU.
  Let HL := HL' wl ll root ty Hll Ewl Hroot HM1 HK Hns HU.

  Lemma here_op_notlink : forall k, 0 <= k < NZ wl -> ~ (1 <= code_op (here wl ll root ty k) <= 15).
  Proof.
    intros k Hk H. pose proof (wsym_ok wl ll root ty Hll Ewl Hroot HM1 HK Hns HU k Hk) as [SR _].
    unfold ItDefs.here in H. destruct (entry ty (wsym wl ll k)) as [op val] eqn:E.
    rewrite code_op_pack in H.
    pose proof (entry_sym_entry ty (wsym wl ll k) ltac:(lia)) as [E1 _]. rewrite E in E1. cbn [fst] in E1. rewrite E1 in H.
    destruct (sym_entry_nolink ty (wsym wl ll k) SR) as [X|X]; [lia|].
    unfold may_link_op in X. rewrite (land240_small' (fst (sym_entry ty (wsym wl ll k))) ltac:(lia)) in X. cbn in X. discriminate X.
  Qed.

  Lemma root_link_write : forall x v,
    In (table + x, v) (trips_writes wl ll root ty table (NZ wl)) -> 0 <= x < 2 ^ root -> 1 <= code_op v <= 15 ->
    exists k, 0 <= k < NZ wl /\ In (table + x, v) (link_writes wl root ty table k).
  Proof.
    intros x v Hin Hx Hop.
    destruct (In_trips_cases wl ll root ty table HW HL Hroot HM1 HK _ Hin) as (k & Hk & [HinF|HinL]).
    - exfalso. pose proof (curr_range wl HW HL root Hroot HM1 k Hk) as (_ & C2 & _).
      apply (In_fill_writes wl ll root ty table HW HL Hroot HM1 HK k) in HinF as [-> _]; [|lia].
      exact (here_op_notlink k Hk Hop).
    - exists k. split; [exact Hk|exact HinL].
  Qed.
End Rep2.

Section AbsRep.
  Variable wl : list Z.
Variable ll : list Z.
Variable table : Z.
Variable bits : Z.
  Hypothesis Hll : Forall (fun l => 0 <= l <= 15) ll.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hbits : 1 <= bits <= 15.
  #[local] Set Default Proof Using "Hll Ewl Hbits".

  Let HW := ItTable.HWa wl ll bits Hll Ewl Hbits.
  Let HL := ItTable.HLa wl ll bits Hll Ewl Hbits.

  Definition REPW (ws : list (Z * Z)) (root toff : Z) : Prop :=
    (forall i v v', In (i, v) ws -> In (i, v') ws -> v = v')
    /\ (forall x x' v, In (table + x, v) ws -> 0 <= x < 2 ^ root -> 0 <= x' < 2 ^ root ->
          x' mod 2 ^ code_bits v = x mod 2 ^ code_bits v -> In (table + x', v) ws)
    /\ (forall x L y y' v, In (table + x, L) ws -> 0 <= x < 2 ^ root -> 1 <= code_op L <= 15 ->
          0 <= y < 2 ^ code_op L -> 0 <= y' < 2 ^ code_op L ->
          table + 2 ^ root <= table + code_val L + y < toff
          /\ (In (table + code_val L + y, v) ws -> y' mod 2 ^ code_bits v = y mod 2 ^ code_bits v ->
              In (table + code_val L + y', v) ws)).

  Theorem it_abs_rep : forall ty, ty_ok ty ll bits ->
    let '(ret, ws, toff, bits', ww) := it_abs wl ll ty table bits in
    ret = 0 -> REPW ws bits' toff.
  Proof.
    intros ty Hty. pose proof (MAXL_spec wl HW HL) as [M1 [M2 M3]]. pose proof (ItTable.nsyms_ok wl ll bits Hll Ewl Hbits ty Hty) as NS.
    assert (HR : 2 <= it_room ty) by (destruct ty; cbn; unfold ENOUGH_LENS, ENOUGH_DISTS; lia).
    unfold it_abs.
    destruct (Z.eqb_spec (MAXL wl) 0) as [HM0|HM0].
    {
      intros _. change (2 ^ 1) with 2. split; [|split].
      - intros i v v' A B. destruct A as [A|[A|[]]]; destruct B as [B|[B|[]]]; congruence.
      - intros x x' v A Hx Hx' _. assert (v = code_pack 64 1 0) as -> by (destruct A as [A|[A|[]]]; congruence).
        assert (x' = 0 \/ x' = 1) as [->| ->] by lia; [left; f_equal; lia|right; left; reflexivity].
      - intros x L y y' v A Hx HL0. exfalso.
        assert (L = code_pack 64 1 0) as -> by (destruct A as [A|[A|[]]]; congruence).
        rewrite code_op_pack, wrap8_small in HL0 by lia. lia. }
    assert (HM1 : 1 <= MAXL wl) by lia.
    pose proof (MINL_spec wl HW HL HM1) as [MA [MB MC]].
    destruct (Z.ltb_spec (LEFT wl) 0) as [HL0|HL0]; [intros X; discriminate X|].
    pose proof (LEFT_sign wl HW HL) as [LS1 [LS2 LS3]].
    assert (HK : TM wl (MAXL wl) <= 2 ^ MAXL wl) by lia.
    destruct ((0 <? LEFT wl) && (codetype_eqb ty CODES || negb (MAXL wl =? 1))) eqn:Hinc; [intros X; discriminate X|].
    set (root := ROOT wl bits).
    assert (RRg : MINL wl <= root <= MAXL wl) by (subst root; unfold ROOT; lia).
    pose proof (root_range wl HW HL root RRg HM1) as RR2.
    destruct (it_not_enough ty (2 ^ root)) eqn:NE0; [intros X; discriminate X|].
    unfold loop_abs.
    destruct (Z.ltb_spec (first_fail wl root ty) (NZ wl - 1)) as [FF|FF]; [intros X; discriminate X|].
    intros _.
    pose proof (NZ_pos wl HW HL HM1) as NP.
    assert (Hnf : forall k, 0 <= k < NZ wl - 1 -> fails_at wl root ty k = false).
    { intros k Hk. rewrite (ItTable.first_fail_eq wl ll bits Hll Ewl Hbits) in FF. apply (zsearch_before (fails_at wl root ty) 0 (Z.to_nat (NZ wl - 1))). lia. }
    pose proof (used_lower wl HW HL root RRg HM1 (NZ wl - 1) ltac:(lia)) as UL.
    pose proof (used_enough wl root ty HW HL RRg HM1 HK NE0 Hnf (NZ wl - 1) ltac:(lia)) as UE.
    assert (HU : 2 ^ root <= used wl root (NZ wl - 1) <= it_room ty).
    { split; [exact UL|]. destruct (codetype_eqb ty CODES) eqn:TC.
      - assert (ty = CODES) as -> by (destruct ty; cbn in TC; congruence).
        destruct (ItTable.codes_short wl ll bits Hll Ewl Hbits Hty HM1) as [E7 M7]. fold root in E7.
        pose proof (lay_inv wl HW HL root RRg HM1 (NZ wl - 1) ltac:(lia)) as [LI _].
        assert (HS : islong wl root (NZ wl - 1) = false).
        { unfold islong. apply Z.ltb_ge. rewrite (len_at_last wl HW HL HM1). lia. }
        destruct (LI HS) as [_ [_ ->]]. cbn [it_room]. rewrite E7.
        change 128 with (2 ^ 7). apply Z.pow_le_mono_r; lia.
      - apply (ItTable.room_enough wl ll bits Hll Ewl Hbits); [exact UE|]. destruct ty; cbn in TC; congruence. }
    assert (HU2 : used wl root (NZ wl - 1) < 65536).
    { assert (it_room ty <= 852) by (destruct ty; cbn; unfold ENOUGH_LENS, ENOUGH_DISTS; lia). lia. }
    destruct (Z.eq_dec (LEFT wl) 0) as [HC0|HC0].
    -
      assert (HC : TM wl (MAXL wl) = 2 ^ MAXL wl) by (apply (proj1 LS2); exact HC0).
      unfold final_writes. rewrite (hf_NZ_complete wl root ty HW HL RRg HM1 HK HC Hnf NE0). cbn [Z.eqb]. rewrite app_nil_r.
      split; [|split].
      + intros i v v' A B. exact (writes_unique wl ll root ty table HW HL RRg HM1 HK (NZ wl) i v v' ltac:(lia) A B).
      + intros x x' v A Hx Hx' Hm. exact (rep_root_w wl ll root ty table HW HL RRg HM1 HK x x' v A Hx Hx' Hm).
      + intros x L y y' v A Hx HLo Hy Hy'.
        destruct (root_link_write wl ll root ty table Hll Ewl RRg HM1 HK NS HU2 x L A Hx HLo) as (k & Hk & HinL).
        pose proof (link_pos wl root ty table HW HL RRg HM1 HK k _ _ Hk HinL) as B. cbv zeta in B.
        destruct B as (G1 & N & Lg & _ & _ & _ & Ev & _).
        pose proof (lay_inv wl HW HL root RRg HM1 (k + 1) ltac:(lia)) as [_ LI]. destruct (LI Lg) as (N1 & N2 & N3 & N4 & N5).
        pose proof (used_mono wl HW HL root RRg HM1 (k + 1) (NZ wl - 1) ltac:(lia) ltac:(lia)) as UM.
        assert (Eop : code_op L = curr wl root (k + 1)) by (rewrite Ev, code_op_pack; apply wrap8_small; lia).
        assert (Eval : code_val L = noff wl root (k + 1)) by (rewrite Ev, code_val_pack; apply wrap16_small; pose proof (Z.pow_nonneg 2 (curr wl root (k + 1))); lia).
        split; [rewrite Eval; rewrite Eop in Hy; lia|].
        intros B Hm. exact (rep_sub_w wl ll root ty table HW HL RRg HM1 HK HU2 k x L y y' v Hk HinL Hy Hy' B Hm).
    -
      assert (HLp : 0 < LEFT wl) by lia.
      destruct (Z.ltb_spec 0 (LEFT wl)); [|lia]. cbn [andb] in Hinc. apply Bool.orb_false_iff in Hinc as [TC HMx].
      apply Bool.negb_false_iff in HMx. apply Z.eqb_eq in HMx.
      destruct (ItTable.incomplete_facts wl ll bits Hll Ewl Hbits HLp HMx) as (Emin & W1 & NZ1 & R1 & _). fold root in R1.
      unfold final_writes. rewrite NZ1 in *. change (1 - 1) with 0 in *.
      pose proof (lay_0 wl HW HL root RRg HM1) as L0.
      assert (E0 : noff wl root 0 = 0 /\ curr wl root 0 = root /\ used wl root 0 = 2 ^ root).
      { unfold noff, curr, used. rewrite L0. repeat split; reflexivity. }
      destruct E0 as (En & Ec & Eu).
      pose proof (len_at_0 wl HW HL HM1) as EL. rewrite Emin in EL.
      assert (Ed : drop wl root 0 = 0) by (unfold drop, islong; rewrite EL, R1; reflexivity).
      assert (Ehf0 : hf wl 0 = 0) by reflexivity.
      assert (Ehf1 : hf wl 1 = 1).
      { unfold ItDefs.hf. cbn [Z.eqb]. change (1 - 1) with 0. rewrite (code_0 wl HW HL HM1), EL. reflexivity. }
      rewrite Ehf1. cbn [Z.eqb]. assert (P2 : 2 ^ root = 2) by (rewrite R1; reflexivity).
      rewrite ?Eu, ?En, ?EL, ?Ed, ?P2 in *.
      assert (ET : trips_writes wl ll root ty table 1 = fill_writes wl ll root ty table 0).
      { unfold trips_writes. change (Z.to_nat 1) with 1%nat. cbn [seq flat_map]. rewrite app_nil_r.
        change (Z.of_nat 0) with 0. unfold trip_writes, link_writes. rewrite NZ1. cbn [Z.add Z.ltb andb]. apply app_nil_r. }
      rewrite ET.
      assert (HF : forall i v, In (i, v) (fill_writes wl ll root ty table 0) <-> i = table /\ v = here wl ll root ty 0).
      { intros i v. rewrite (In_fill_writes wl ll root ty table HW HL RRg HM1 HK 0 i v) by (rewrite EL, Ed, Ec, R1; lia).
        rewrite EL, Ed, Ec, En, Ehf0, R1. change (2 ^ (1 - (1 - 0))) with 1. change (2 ^ 0) with 1. change (0 / 1) with 0.
        split.
        - intros [-> [j [Hj ->]]]. split; [lia|reflexivity].
        - intros [-> ->]. split; [reflexivity|]. exists 0. lia. }
      assert (Hb0 : code_bits (here wl ll root ty 0) = 1).
      { rewrite (here_bits wl ll root ty HW HL RRg HM1 HK 0 ltac:(lia)). rewrite EL, Ed. reflexivity. }
      assert (Hop0 : ~ (1 <= code_op (here wl ll root ty 0) <= 15)).
      { apply (here_op_notlink wl ll root ty Hll Ewl RRg HM1 HK NS); [rewrite NZ1; change (1 - 1) with 0; rewrite Eu; lia | rewrite NZ1; lia]. }
      assert (CASES : forall i v, In (i, v) (fill_writes wl ll root ty table 0 ++ [(table + 0 + 1, code_pack 64 (1 - 0) 0)]) ->
                      (i = table /\ v = here wl ll root ty 0) \/ (i = table + 0 + 1 /\ v = code_pack 64 1 0)).
      { intros i v Hin. apply in_app_iff in Hin as [Hin|[Hin|[]]]; [left; apply HF; exact Hin | right]. injection Hin; intros E1 E2. rewrite <- E1, <- E2. split; reflexivity. }
      split; [|split].
      + intros i v v' A B. destruct (CASES _ _ A) as [[-> ->]|[-> ->]]; destruct (CASES _ _ B) as [[X ->]|[X ->]]; try reflexivity; lia.
      + intros x x' v A Hx Hx' Hm. rewrite R1 in Hx, Hx'. change (2 ^ 1) with 2 in Hx, Hx'.
        destruct (CASES _ _ A) as [[X ->]|[X ->]].
        * rewrite Hb0 in Hm. change (2 ^ 1) with 2 in Hm. rewrite !Z.mod_small in Hm by lia.
          apply in_app_iff. left. apply HF. split; [lia|reflexivity].
        * rewrite code_bits_pack in Hm. change (2 ^ wrap8 1) with 2 in Hm. rewrite !Z.mod_small in Hm by lia.
          apply in_app_iff. right. left. f_equal. lia.
      + intros x L y y' v A Hx HLo. exfalso. destruct (CASES _ _ A) as [[X ->]|[X ->]].
        * exact (Hop0 HLo).
        * rewrite code_op_pack, wrap8_small in HLo by lia. lia.
  Qed.
End AbsRep.
