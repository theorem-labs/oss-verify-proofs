(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItSim1.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ModelRel.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_ItSim1 () := KReplay.lz_vm "##wFC99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z6ZIface4parrI47Corelib7Numbers7BinNums1Z00!sD,4Init5Logic3and00C56Stdlib6ZArith6BinInt1Z2leK!s{?1!s`>t!uZmItDefs2NZ!u:82eq!uT49Datatypes4bool00!t[s8newtab!v>/!tG81!tGs6len_at!w]@2!sD=8positive01!sKG3!zgs7arr_getC:!v5mSim13Sub3REM!w5oMath:root_range!t%s9MAXL_spec!y:s4MAXL!s{s1W!sxl8Inftrees@it_sub!|W$_curr!u's5csta!s|t3Pfx!#5P;3sub!yAs=!#3t&_long!#3Ysis!s}$!uH<ltb!sC<6ltb_!#8;pMath<!#5=$!}0u!|-%INL!u$trank_at!~0x7!t'&!u's;group_star!#=Fs4Apos!yk=mul!t@s2GR!v?s6GR_pos!s}s:cstar!yA$K!#@b:1C4!vZ&9micromega;ZifyClasses7rew_iff!#A1;3nat00C!sE;6lengthK!se@2!sEA!#D/<6of_n!#@6>!#?K+2!u_B5mkrelC!vF77iff_sym!tU34Znat5Nat2Z7inj_iff!sI>9is_nonneg!#CT<list02I!tx5:ZM!u',!t$$!y6$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!tLN1!s{K4!sO67EnvRing3Pol!#E&>1Z03!v|B1I!sFA!vp76VarMap1t03!sD@2!sD@1I!sD?!tF75Tauto8GFormula08I!vbC7!sQ'0C!su;5eKind!u|=uni!t\?4kind!x<8!t|34K!t|L1!xb>5PExpr!z|F3Op2!spG4K!urA1!sF<6option!tZ8!ut35!sJF3!uJI!sMJ5!uqE1!y+<8B!tc&!sH6!~1-CZ!sT$Checker_sound!sXA=!sX0!sR6!{i&4f!zT5!#:E%or!#V<=3add!#=ysTM!#8W78eq_ind_r!t\=pow!sC<8ltb_spec!}3<8BoolSpec!ug?eq!#GO<>pow_po!#9`&!vn84True!t/>:pow!#:H'!yhC3!ud=eq!udB7reflec!#>}4!tv%6!w4%!tRE5!#Aor8TM_step'!tf83not!~;F7!wC85Fals!wD?6to_nat!#B/;7nat_ind!sG<3fs!#H4m!#YG$5loopZ!#9&<prod00!#Yev8sub!wR$K!tKA!#DR<3max!#D&Dapp!sK68ZifyInst@!#E?$_!wc%_eq!{]=max!#HA%!y9D6!wns6wrap32!#Sk=eb!#b&A!sc=6shiftl!|{tpow2_!#O+>?mul_sub_distr!#6|=8leb!wB;!#EB75!sOK7!sOK3!#4]=3Pol!#>z7!sG03!yOF!#fol5ItGen<!yN%_small!zSs:loopZ!}{$!#M5=8inj_succ!}bB;!#QG%_rev!xw<4!so%!#=Y9transC5!sD'!#J[&6IntDef!#=[&!sE=su!#<o39!tH%!sF$!tK%!sf>add!#Pv8f_equal!#=0@succ!{j>9mul_assoc!|^=!~#%_mul_pow2!x_s7s!#45%!zcq:pow2_le_15!uQ<7sub_0!v=?pow_ad!#CJ>:!v=&1_l!u8r=s!|v/".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition fill_list (here incr base : Z) (m : nat) : list (Z * Z) :=
  map (fun j => (base + Z.of_nat j * incr, here)) (List.rev (seq 0 m)).

Lemma fill_list_S : forall here incr base m,
  fill_list here incr base (S m) = (base + Z.of_nat m * incr, here) :: fill_list here incr base m.
Proof.
  intros. unfold fill_list. rewrite seq_S, List.rev_app_distr. cbn [List.rev map app Nat.add]. reflexivity.
Qed.

Definition fill_stepf (here incr huff drop next : Z) (ft : Z * arr) : bool * (Z * arr) :=
  let '(fill, tbl) := ft in
  let fill := wrap32 (fill - incr) in
  let tbl := arr_set tbl (next + (Z.shiftr huff drop + fill)) here in
  if negb (fill =? 0) then (true, (fill, tbl)) else (false, (fill, tbl)).

Lemma it_fill_unfold : forall here incr huff drop next fill tbl,
  it_fill here incr huff drop next fill tbl = snd (loopZ fill (fill_stepf here incr huff drop next) (fill, tbl)).
Proof. reflexivity. Qed.

Lemma fill_stepf_eq : forall here incr huff drop next fill t,
  fill_stepf here incr huff drop next (fill, t) =
  (negb (wrap32 (fill - incr) =? 0), (wrap32 (fill - incr), arr_set t (next + (Z.shiftr huff drop + wrap32 (fill - incr))) here)).
Proof. intros. unfold fill_stepf. destruct (negb (wrap32 (fill - incr) =? 0)); reflexivity. Qed.

Lemma it_fill_loop : forall here incr huff drop next (m : nat) fuel t,
  1 <= incr -> (1 <= m)%nat -> Z.of_nat m * incr < 4294967296 -> Z.of_nat m <= fuel ->
  loopZ fuel (fill_stepf here incr huff drop next) (Z.of_nat m * incr, t)
  = (0, applyw (fill_list here incr (next + Z.shiftr huff drop) m) t).
Proof.
  intros here incr huff drop next m. induction m as [|m IH]; intros fuel t Hincr Hm Hb Hf; [lia|].
  rewrite loopZ_step by lia. rewrite fill_stepf_eq.
  replace (Z.of_nat (S m) * incr - incr) with (Z.of_nat m * incr) by lia.
  rewrite (wrap32_small (Z.of_nat m * incr)) by nia.
  rewrite fill_list_S, applyw_cons.
  replace (next + (Z.shiftr huff drop + Z.of_nat m * incr)) with (next + Z.shiftr huff drop + Z.of_nat m * incr) by lia.
  destruct m as [|m'].
  - cbn [Z.of_nat]. rewrite Z.mul_0_l. cbn [Z.eqb negb]. rewrite Z.add_0_r. reflexivity.
  - destruct (Z.eqb_spec (Z.of_nat (S m') * incr) 0); [nia|]. cbn [negb].
    apply IH; lia.
Qed.

Lemma it_fill_eq : forall here l huff drop next c t,
  0 <= l <= c -> c <= 15 -> 0 <= drop ->
  it_fill here (2 ^ l) huff drop next (2 ^ c) t =
  applyw (fill_list here (2 ^ l) (next + huff / 2 ^ drop) (Z.to_nat (2 ^ (c - l)))) t.
Proof.
  intros here l huff drop next c t Hl Hc Hd. rewrite it_fill_unfold.
  pose proof (pow2_le_15 l ltac:(lia)). pose proof (pow2_le_15 c ltac:(lia)). pose proof (pow2_le_15 (c - l) ltac:(lia)).
  assert (E : 2 ^ c = Z.of_nat (Z.to_nat (2 ^ (c - l))) * 2 ^ l).
  { rewrite Z2Nat.id by lia. rewrite <- Z.pow_add_r by lia. f_equal. lia. }
  rewrite E at 1 2. rewrite it_fill_loop; try lia.
  - cbn [snd]. rewrite Z.shiftr_div_pow2 by lia. reflexivity.
  - rewrite Z2Nat.id by lia. nia.
Qed.

Fixpoint ib (w : nat) (h : Z) : Z :=
  if Z.odd (h / 2 ^ Z.of_nat w) then match w with O => 0 | S w' => ib w' h end
  else 2 ^ Z.of_nat w.

Definition ib_step (huff : Z) (incr : Z) : bool * Z :=
  if negb (Z.land huff incr =? 0) then (true, Z.shiftr incr 1) else (false, incr).

Lemma ib_loop : forall h w fuel, Z.of_nat w + 2 <= fuel ->
  loopZ fuel (ib_step h) (2 ^ Z.of_nat w) = ib w h.
Proof.
  intros h w. induction w as [|w IH]; intros fuel Hf.
  - rewrite loopZ_step by lia. unfold ib_step at 1.
    rewrite land_pow2_eq0 by lia. cbn [ib]. change (2 ^ Z.of_nat 0) with 1. rewrite !Z.div_1_r.
    destruct (Z.odd h); cbn [negb].
    + change (Z.shiftr 1 1) with 0. rewrite loopZ_step by lia. unfold ib_step at 1. rewrite Z.land_0_r. cbn [Z.eqb negb]. reflexivity.
    + reflexivity.
  - rewrite loopZ_step by lia. unfold ib_step at 1. rewrite land_pow2_eq0 by lia. cbn [ib].
    destruct (Z.odd (h / 2 ^ Z.of_nat (S w))); cbn [negb]; [|reflexivity].
    rewrite Z.shiftr_div_pow2 by lia. rewrite Nat2Z.inj_succ, Z.pow_succ_r by lia.
    replace (2 * 2 ^ Z.of_nat w / 2 ^ 1) with (2 ^ Z.of_nat w) by (rewrite Z.mul_comm; apply eq_sym, Z.div_mul; lia).
    apply IH. lia.
Qed.

Lemma it_incr_back_ib : forall h len, 1 <= len <= 15 ->
  it_incr_back h len = ib (Z.to_nat (len - 1)) h.
Proof.
  intros h len Hl. unfold it_incr_back. rewrite shl32_pow2 by lia.
  replace (len - 1) with (Z.of_nat (Z.to_nat (len - 1))) at 1 by lia.
  apply (ib_loop h (Z.to_nat (len - 1)) 32). lia.
Qed.

Lemma ib_cases : forall w h, ib w h = 0 \/ exists p, 0 <= p <= Z.of_nat w /\ ib w h = 2 ^ p.
Proof.
  induction w as [|w IH]; intros h; cbn [ib].
  - destruct (Z.odd _); [left; reflexivity | right; exists 0; split; [lia|reflexivity]].
  - destruct (Z.odd _).
    + destruct (IH h) as [E|[p [Hp E]]]; [left; exact E | right; exists p; split; [lia| exact E]].
    + right. exists (Z.of_nat (S w)). split; [lia|reflexivity].
Qed.

Lemma ib_high : forall w r q, 0 <= r -> 0 <= q ->
  ib w (q * 2 ^ (Z.of_nat w + 1) + r) = ib w r.
Proof.
  induction w as [|w IH]; intros r q Hr Hq.
  - cbn [ib]. change (2 ^ Z.of_nat 0) with 1. change (Z.of_nat 0 + 1) with 1. rewrite Z.pow_1_r, !Z.div_1_r.
    replace (q * 2 + r) with (r + 2 * q) by lia. rewrite Z.odd_add_mul_2. reflexivity.
  - cbn [ib].
    assert (E : (q * 2 ^ (Z.of_nat (S w) + 1) + r) / 2 ^ Z.of_nat (S w) = r / 2 ^ Z.of_nat (S w) + 2 * q).
    { rewrite Z.pow_add_r, Z.pow_1_r by lia.
      replace (q * (2 ^ Z.of_nat (S w) * 2) + r) with (r + (q * 2) * 2 ^ Z.of_nat (S w)) by lia.
      rewrite Z.div_add by (apply Z.pow_nonzero; lia). lia. }
    rewrite E, Z.odd_add_mul_2.
    destruct (Z.odd (r / 2 ^ Z.of_nat (S w))); [|reflexivity].
    replace (q * 2 ^ (Z.of_nat (S w) + 1)) with ((q * 2) * 2 ^ (Z.of_nat w + 1)).
    2:{ rewrite Nat2Z.inj_succ. replace (Z.succ (Z.of_nat w) + 1) with ((Z.of_nat w + 1) + 1) by lia. rewrite (Z.pow_add_r 2 (Z.of_nat w + 1) 1) by lia. lia. }
    apply IH; lia.
Qed.

Lemma ib_rev : forall w c, 0 <= c < 2 ^ (Z.of_nat w + 1) ->
  let h := rev (Z.of_nat w + 1) c in
  (c + 1 < 2 ^ (Z.of_nat w + 1) -> ib w h <> 0 /\ Z.land h (ib w h - 1) + ib w h = rev (Z.of_nat w + 1) (c + 1)) /\
  (c + 1 = 2 ^ (Z.of_nat w + 1) -> ib w h = 0).
Proof.
  induction w as [|w IH]; intros c Hc; cbn zeta.
  - change (Z.of_nat 0 + 1) with 1 in *. change (2 ^ 1) with 2 in *.
    assert (c = 0 \/ c = 1) as [->| ->] by lia.
    + cbn. split; [intros _; split; [discriminate|reflexivity] | lia].
    + cbn. split; [lia | reflexivity].
  - set (W1 := Z.of_nat (S w) + 1) in *.
    assert (HW1 : W1 = (Z.of_nat w + 1) + 1) by (subst W1; lia).
    pose proof (Z.pow_nonneg 2 (Z.of_nat w + 1) ltac:(lia)) as P0.
    assert (P1 : 2 ^ W1 = 2 * 2 ^ (Z.of_nat w + 1)) by (rewrite HW1, Z.pow_add_r by lia; lia).
    pose proof (Z.mod_pos_bound c 2 ltac:(lia)) as Mc. pose proof (Z.div_mod c 2 ltac:(lia)) as Dc.
    assert (Hc2 : 0 <= c / 2 < 2 ^ (Z.of_nat w + 1)) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]).

    assert (Eh : rev W1 c = (c mod 2) * 2 ^ (Z.of_nat w + 1) + rev (Z.of_nat w + 1) (c / 2)).
    { rewrite HW1. apply rev_S; lia. }
    pose proof (rev_bound (Z.of_nat w + 1) (c / 2) ltac:(lia)) as Rb.
    set (r := rev (Z.of_nat w + 1) (c / 2)) in *.

    assert (Etop : Z.odd (rev W1 c / 2 ^ Z.of_nat (S w)) = Z.odd c).
    { rewrite Eh. replace (Z.of_nat (S w)) with (Z.of_nat w + 1) by lia.
      rewrite Z.add_comm, Z.div_add by lia. rewrite (Z.div_small r) by lia. rewrite Z.add_0_l.
      rewrite Zmod_odd. destruct (Z.odd c); reflexivity. }
    cbn [ib]. rewrite Etop.
    destruct (Z.odd c) eqn:Hodd.
    +
      assert (Hm : c mod 2 = 1) by (rewrite Zmod_odd, Hodd; reflexivity).
      assert (Eib : ib w (rev W1 c) = ib w r).
      { rewrite Eh, Hm, Z.mul_1_l. rewrite <- (Z.mul_1_l (2 ^ (Z.of_nat w + 1))). apply ib_high; lia. }
      rewrite Eib. specialize (IH (c / 2) Hc2). cbn zeta in IH. fold r in IH. destruct IH as [IH1 IH2].
      split.
      * intros Hlt. assert (Hlt2 : c / 2 + 1 < 2 ^ (Z.of_nat w + 1)) by lia.
        destruct (IH1 Hlt2) as [NZ0 E]. split; [exact NZ0|].
        destruct (ib_cases w r) as [Z0|[p [Hp Ep]]]; [contradiction|]. rewrite Ep in *.

        assert (EL : Z.land (rev W1 c) (2 ^ p - 1) = Z.land r (2 ^ p - 1)).
        { rewrite !land_ones' by lia. rewrite Eh, Hm, Z.mul_1_l.
          rewrite (pow2_split (Z.of_nat w + 1) p) by lia. rewrite Z.add_comm, Z.mod_add; [reflexivity| apply Z.pow_nonzero; lia]. }
        rewrite EL, E. rewrite HW1. rewrite (rev_S (Z.of_nat w + 1) (c + 1)) by lia.
        replace ((c + 1) mod 2) with 0.
        2:{ replace (c + 1) with (0 + (c / 2 + 1) * 2) by lia. rewrite Z_mod_plus_full. reflexivity. }
        replace ((c + 1) / 2) with (c / 2 + 1).
        2:{ replace (c + 1) with ((c / 2 + 1) * 2) by lia. rewrite Z.div_mul by lia. reflexivity. }
        lia.
      * intros Heq. apply IH2. lia.
    +
      assert (Hm : c mod 2 = 0) by (rewrite Zmod_odd, Hodd; reflexivity).
      split.
      * intros Hlt. split; [apply Z.pow_nonzero; lia|].
        replace (Z.of_nat (S w)) with (Z.of_nat w + 1) by lia.
        rewrite land_ones' by lia. rewrite Eh, Hm, Z.mul_0_l, Z.add_0_l. rewrite (Z.mod_small r) by lia.
        rewrite HW1. rewrite (rev_S (Z.of_nat w + 1) (c + 1)) by lia.
        replace ((c + 1) mod 2) with 1.
        2:{ replace (c + 1) with (1 + (c / 2) * 2) by lia. rewrite Z_mod_plus_full. reflexivity. }
        replace ((c + 1) / 2) with (c / 2).
        2:{ replace (c + 1) with (c / 2 * 2 + 1) by lia. rewrite Z.div_add_l by lia. change (1 / 2) with 0. lia. }
        subst r. lia.
      * intros Heq. exfalso. lia.
Qed.

Lemma huff_update : forall len c, 1 <= len <= 15 -> 0 <= c < 2 ^ len ->
  (if negb (it_incr_back (rev len c) len =? 0)
   then Z.land (rev len c) (it_incr_back (rev len c) len - 1) + it_incr_back (rev len c) len
   else 0)
  = (if c + 1 <? 2 ^ len then rev len (c + 1) else 0).
Proof.
  intros len c Hl Hc. rewrite it_incr_back_ib by lia.
  pose proof (ib_rev (Z.to_nat (len - 1)) c) as B.
  replace (Z.of_nat (Z.to_nat (len - 1)) + 1) with len in B by lia.
  specialize (B Hc). cbn zeta in B. destruct B as [B1 B2].
  destruct (Z.ltb_spec (c + 1) (2 ^ len)).
  - destruct (B1 ltac:(lia)) as [NZ0 E]. destruct (Z.eqb_spec (ib (Z.to_nat (len - 1)) (rev len c)) 0); [contradiction|].
    cbn [negb]. exact E.
  - rewrite (B2 ltac:(lia)). reflexivity.
Qed.

Section Sub.
  Variable wl : list Z.
  Hypothesis HW : forall l, 0 <= W wl l.
  Hypothesis HL : length wl = 16%nat.
  Variable root : Z.
  Hypothesis Hroot : MINL wl <= root <= MAXL wl.
  Hypothesis HM1 : 1 <= MAXL wl.
  #[local] Set Default Proof Using "HW HL Hroot HM1".

  Local Notation W := (W wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation TM := (TM wl).
  Local Notation len_at := (len_at wl).
  Local Notation rank_at := (rank_at wl).
  Local Notation Apos := (Apos wl).
  Local Notation NZ := (NZ wl).
  Local Notation GR := (GR wl root).
  Local Notation Pfx := (Pfx wl root).
  Local Notation cstar := (cstar wl root).

  Definition REM (k l : Z) : Z :=
    if l <? len_at k then 0 else if l =? len_at k then W l - rank_at k else W l.

  Definition sub_step (count : arr) (drop max : Z) (cl : Z * Z) : bool * (Z * Z) :=
    let '(curr, lft) := cl in
    if wrap32 (curr + drop) <? max then
      let lft := lft - arr_get count (wrap32 (curr + drop)) in
      if lft <=? 0 then (false, (curr, lft)) else (true, (wrap32 (curr + 1), Z.shiftl lft 1))
    else (false, (curr, lft)).

  Lemma subtable_curr_spec : forall count k, 0 <= k < NZ -> newtable wl root k = true ->
    (forall l, len_at k <= l <= 15 -> arr_get count l = REM k l) ->
    it_subtable_curr count (len_at k) root MAXL = cstar (Pfx k) (len_at k - root).
  Proof.
    ltac2:(KReplay.run1z (kr_t_ItSim1 ()) [] "#0&cp%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p'2p'3g0000g001ES10O1Q1!s3$cS11g002>S12g002ZS13f0O2S14g0038S15f0g003Tp,2wlO1O2O2g004gS16g005AS17g005a!sF$p,4rootf1O3g007:S18O3Q10Q11Q!t/$7ZS19!sQ$f3O2f0O2Q12!t0$91S1:g009OS1;Q!s%$g00:4S1<O1O1S1=O1S1>O1S1?O2O2Q16!u:%:YS1@Q10f5!tE&<1S1Af4f1O2O3pB1000i201lpB1120g00=I!t{&2HWp,2HL!u,&p,5H!s-%3HM1O6!u+%Q1:Q1<O1!sK&!u$$!s2&Q1?O2S1B!v1$>d!s|2O3!sg$!sj%3g00@>S1C!vf+S1D!s@$!s8'!ss$O2S1E!sZ$0Q15!sC,!vH%!uh&ASS1F!vc%1O2Q13!u]'!uX%!u&-!sg,!u,$!s=,!se%!sE/O2!sj%O2S1GO2!tR$EQ1G!tD+BeS1Hf7Q!x-'6O2S1I!v$+!sp+4g00DHS1J!y$/g00E^S1K!y<06!wu$G2S1LQ!sp+O2O4O3f0!tL%g00GO!wtGf9f7O8!t{$7g00HmS1M!t;09O3Q18!t$%6Q17Q!sF2:!sF&!w@$!zo%!sr&JDS1Nf!wI&!sH$5f2f!x0$O!vR%S1PQ15!sI%S1Q!t/'N!sM%!s[$S1R!sR%Q1RQ15f3f!xZ$S!s;%g00Ja!sf%f1n20010!s#$12!s-%0i211mpB0121i221n!s1$2!tz'P!xg$1!s+$2f0!wZ+!wp&<O2S1Tf1!u1$!sC+T!zt$KA!v|2f=f<O5!}g+L^S1U!z`+!sw&=O2S1V!yi&V!y\1g00N3!sz3>f=!sz'!{q%OPS1W!ss%>O2S1XO2!{V$X!zY,9!sE+!s$%g00Ph!xyH?!t>$9!zx+RDS1Y!st%?!sn$SYS1ZQ!zL2?!zL$T6!s;/O2S1[O2!s@$U!#3<K5Q13Q1[O2!u;+AO!wr%L!wc+!s7$g00V`!s|G!tz3CO3S1\f0g00X;S1]!t'&!#4R+S1^!#37&f0Q1^O3S1_eQ1_Q!sS&!tg&DO2S1`!sQ+2Q1`O3S1aeQ1ag00XUS1bQ16g00Y<S1cg00Y[Q10!x^%2S1dg00Z;S1eQ!s%Og00ZZS1f!#8#$gO1S1hO1S1iO1S1jO1S1kO1S1lO1S1mO1S1nO1S1oO1S1pO1S1qO1S1rO1!sf%sO3!xY+[9S1tQ1dO1S1uQ1:g00[YS1vQ!s%,!#9E%wO1S1xO1S1yO1S1zO3S1{g00\>S1|Q1c!vD$6Q1cO1Q1t!t/%O1!s?$cg00\c!s9%Q1tf1!sI$f0O1!tX&c!~%$3g00]@!~4%O3i231y!}m$3i241x!s1$4S1}Q1dQ1u!w^'uO2Q1sQ1z!s7'zO2O<!#9F$4S1~Q!ts$]cS20!u]%2!|c&!sa$S22p-0!~u'0!v2%^HS23g00^hS24g00_TS25g00`@S2!vU&`iS27!sW$hO2S28Q!s?$Q!s:&gO2S29!s4'fO2S2:O3S2;O3S2<g00aRS2=O2S2>Q23Q24Q25Q!t%'b>S2?!s1&gS2@!s1%cH!wO%2S2AQ28O3S2B!tC1eQ!y6$2S2CQ!t=%DO3Q2=!}w$cfS2EQ24O1O3!w-$dFS2F!s7$g00dfS2G!t6%eDS2H!{@$O2S2If1Q!s@+bS2J!xB$f3Q!sJ%4O2S2KO4O4S2Lg00f@S2M!sI$g00f^S2Ng00gBS2O!s;'gmS2Pg00hLS2QQ2Qg00hlS2Rg00iLS2SQ!sQ&Q2PQ!sG$Q!sB$j0S2T!tU%j[S2U!ug$<O2S2Vg00k>S2Wg00keS2X!v0$!sG%!w$$Y!s4';!v_+ZO3S2[O4g00lHS2\O7S2]g00lhS2^Q2QO1Q2N!tX:mJS2_!sB;nS2`!sB7f6O6S2aQ!uV9Q!uQ$Q2Yg00nRS2b!u$'v!u$+cO4Q2\O7O7Q!tpA!t1BZg00o9S2dQ2Y!sy&S2e!sz,_!szTg00o`S2f!u#$:!u#+gQ2bQ2V!t2+h!tgBV!sV$!x'%cQ!wh%i!sd+jO7O8O8O8g010C!sn,RO2S2kg010ef0f2!~`$7Q18!#7E%7g011Wf!{2$Q18O3dg012C!ty$3f1O3O4S2li254__ffpB2125i268__varmap!s8$6i275__wit!s5$7i284__x1pB0128i294__x2!s4$9i2:4__x3!s4$:i2;4__x4!s4$;i2<4__p!s^%<!#3{1!#9o+L!#@w%2mO3Q11f5Q12f4f2!#I8$5f4f5!#EB%!#Es'f3O2Q12f3Q1L!sF%S2nO2S2o!#Ey&!s+2128!s+$9!s+$:!s+$;!s+$<f!#G3$!#@O&f6O2f6!#A8'!#H''5f4f:f;O8i2=7__arith!v=$=i2>4cstr!s4$>i2?3HL0!s3$?i2@5heq_L!s5$@i2A6heq_c!sE%AO9!#It'f0Q!#G40Q1\f0O4S2p!#Az$2pQ1L!t^,!#=\+2q!vG%1g012bS2r!#JP/g013<S2s!s|'2pO2S2!#Kh$Q1ZQ2sQ1\!{,,Q1[O2g013YS2u!si$Q2t!#B:$!wz$!ty$!#Fe%5!u&6!#?i0DO3S2vf1O4S2w!tt&Q15Q!t]+f!|H$x!#DL-S2y!sI$!tL'xO2S2z!ty'!t-1EO3S2{!u42!#Km+i2B1c!xS$B!tK+!u7%Q2w!vt&wQ!v^+Q!vY2!tu,!sU$S2|!vT/2v!tF2!u%,|!vO32!vO<2{f2O4S2}!tR+!ut%!ug:FO3S2~!ug<!ub'!#?]&HfFf3!{14O4Q2}!#LS$1!|S&!tc2~f3O4S3!#T$$Q30!vBH!xyAGO3S31f4O4O2S32!vh/31!vh;32!vh35!z9KHO3S33f5O4S34!v{IIO3S35!v{F!u|?3!uV$6!uV03!uV<6!uV36!uV<35f6O4S37!uCIJO3S38!tG2S39!uF3!yA,Jf7!yA737!yA$!xfL38f7!xS%:!yU&9!uf,:!uf39!x>KLO3f9O4S3;!uvIMO3!x8BQ3;!#:$&!#D|$Nf0f<O!#GN$L!u&'f0O2S3<Q!#P'&NO2O2n!#T&&20!su$012!#:t%!#YT&!uV'<!#]U'!|R&S3=g014lS3>!sL$AfP!#5:$3?!#;['Q1Zf0g015JS3@!u<$!#KY'3A!tj$q!#;d$S3!zN$Lf3!#6Q,!s>$CO1f!u=$3C!#@2,3DO1!#K-$C1z!u,$Cg015gS3EQ2xf>O2g016IS3F!vy$!s8$Q12f>!tq$Q1N!s:&S3GO3Q1NQ3Cf?O2Q17Q!sY&!tT+3O2S3Hf@!sg%@Q3HO!#4E'Z!w8%f1!w1$7Q10g016mS3I!sg-5O2S3JfBO2S3KQ1L!#UK'3JO2S3LQ!#Ur&T!y#$3L!w[1!s41Q3@Q!vY+5!zC'L!tV0!xa+!t0&M!xb+TO2S3N!xe3!yM+!w,$J!w,/OfB!y^3Q3OO2Q!sl5O2O3f!#;[1!|L$P!#Ug$!#OG$!|%@TO3fAO4S3Q!w%'f7Q3QO3S3ReQ3R!sk'LfC!sY&O2S3S!sS+BQ3SO3S3TeQ3T!#UR1VO2S3U!sQ+DQ3UO3S3VeQ3VQ1~Q1{Q21Q22g017JS3W!w+,!~I$!#X6%3AO2S3X!#Q;&!sF$;!sF/!wd-<!}`2!w0$2!sl,Yg0182S3Zg018NS3[!sa,=O2S3\f1O3pB0000i2D2Ha!{N$DQ3YQ3Z!sp'!t>$3\O2S3]!~t0D!#E|30!#Qe1Q!#Q;+9Q2CO3!#Q$%Q!#P{'Q!#Pt%!#PU$!s+1HQ10!|&%^f1Q!#Pk%O4f5!sG'!#P}%5Q!#Ps$!s?,!sl4!|/$_f5!sl-2!sx1!s2'O4Q!#QZ%!#MYX!#NY'=O1S3`O2S3aQ2WQ!#Q0/xO2S3!#O-'wO2S3cO3S3d!#LA%!#O+^g0192S3eQ10Q3c!#R<,x!|~%fO3S3gQ2dQ3b!#MX&3h!t@D!#OaTQ3aQ2bQ3f!uK+!sS@f!#OI,!u&+!#7r+iO2S3jQ!vF%k!#RN5!#S`87O6S3l!#P+$Q2kQ2l!#O-$!#Nz$!#Nq$!#Ni$!#Na$!#NY$!#NQ&E4__x5!s4$E!#NW9!#NZ&3Q1L!#F:$O3!#4P$f1f5O2!#N<$!#Bn%!#@y$f6Q2mO2O2f8!#N>QE!#ND+!#8l'3Q3]!#7G%3!#6e/!#5z+!~J$m!#6s-nfJ!#6s4nO2S3o!#7p'!~P$pO2S3q!#7,5=fIfJ!#My3f6f8f<O9!#OS&F6__sat4!s6$Fi2G!s6%!wE%G!#Ok$!#Od$!#O[$!#OQ$i2H!#Oa$s!s6$Hi2I1H!wF$If0O!vj$AQ3PO2g019UQ!#;@$g01:7S3r!v9&!s;$3Q3KO2Q!#;r/6O2S3sfC!#<y%!sV'!sG,7O2S3tfD!#d4&!#<r/!#<I+!sW,9O2S3uO2S3v!#<W'X!#<W$v!#<I=9!#<I,!wL-uO2!wI+XO2S3w!tx%!xF+3u!x8/xfFO2S3y!x;3xO2Q3w!#<0:!ui28O2S3zfEO3S3{Q3EQ!s}'|!#@:%!s6%Q12fF!t%&yO3S3}!z%4:O2S3!#N3,fGO2S40!#A++!sT0;O2S4!#L@,S42fHO2S43Q12fHQ42O2S44!wN-!#@i,mO2S45!w8+\O2S46O2!{u,!v+-!sR$7Q3p!vj'!#@V$!{@5S48!#?J&!tx0<O2S49!tx/:fIO2S4;Q3>Q10fJ!~i+!tv1!#FR$!tr&]O2S4<O2!xv0>O2S4=O2S4>!u/+!#Gk,!sZ$?!}d$!#|n$012C!tC%Q2s!uY+1Lf!#B5-4@O2!tW$!tT&JO2S4A!tF,!#ZJ+!s@$BO!#K2+!u:6KO2Q!u-$!tq,f!tL3K!tL,!tI%4<!t=7KO2S4CO!#Qc'!uK/!#CGF\O3fIO4S4DO!#BG&?Q4DO3S4EeS4FQ4E!#CJ+K!#CJ+4G!sV+JQ4GO3S4HeS4IQ4H!#CM1^O2S4J!sT+LQ4JO3S4KeS4LQ4K!#CP-Q!#8V-!#@b%!#@`8K!#?V/1Q3^O4S4M!#?R_!#=z$2Z!#;[$4NQ2WQ!#g1'!#g/`cQ2bQ4N!sr4!s[@!#=R$VQ2!t]$O!#A+,!s@+ZO3S4P!u#$!#=Y&!#=/U!w=0!#4z&f2f3O2S4Q!#}-$2f2Q2sf3f!#Ww%!{<%L!sL'R!{+&2f4O2f5!$-X+!#<t@f0!#J6'fP!{<-:f>O!u'%=!#:s:!#:i$!tW&4BQ3\O3g01:ZS4S!s9$CQ!}4:LO2S4T!#3K'!z^$U!#3K&f0O2S4V!#5I+!}K0L!}K/S4W!}N$T!}N7L!sH%!#:V$2sQ!sR&UQ!s9%!}aW]O3fJO4S4Y!|[+@Q4YO3S4ZeS4[Q4Z!}a,L!}a-\!sV+KQ4\O3S4]eS4^Q4]!}a2_O2S4_!sT+MQ4_O3S4`eS4aQ4`!}a0!#N-'!uj,P!#=;$!#N&,!sB,QO!#N15!sE,RO!#N84!#ML$!#M{'!sS,SO2S4b!#N&+!#M|;4bO2S4c!#M|0Q!#3k>!#3I-!#J3@;6S4d!z#$O!}>$!}U3!#JP'!sL%!}d&O3!s?4!#q6$!#O2$!#r6$!|`$e!~1+!~,f!{g$f0f1O2S4ff!#A],sf3Q1Z!#qk$!zh$!s6%1f!#9H2!}w;!|,/S!#;x-gO2Q4c!|u+eO2!}8+SO2O4!~=-F!s+$G!~IB4=f0O6i2J2H1!s9$J!#^g'JO2S4hg01;YS4i!|D&!$1T'JQ!#:f$!#:<$!#9l3!#KJ+!#St29Q2DO3S4jQ2=O2S4k!#So<!#SB%1Q2I!#RQbZQ2d!#ws+!#PXv!#x~%Z!#Qf&4l!#OV:4O6S4m!tT/h!#9XO!#OG-QQ!#vF02O2S4nf3O2Q4n!#8|?<f0Q1B!#8w'fUf^O5!yV-!yJ<O5O6!#8R/4AQ!#FS'S4o!{l&4h!#860!#5g'\O2S4p!#Bh36!#4q5Q4p!|@%!|D-e!#:=&!t7-!#GZ$!sE&3mf4O6i2K2H!#4t$K!#NO&IQ4:O2S4q!zzAQ!#^5-BO2S4rO2S4sQ!#^01CO2S4tO!#^36D!#:H$u!#6|0S4v!#7#22qfEO2S4w!#6x2S4x!#6{6wO2S4y!#6{0S4z!#UI/!#Ck?!#\_,1O2S4{f3!|m$f3!#D&,3!}823!sd03^!sS/S4|!s5/!#]4mv!$-o'1S4}O1S4~O2S50!#Y{+!#8E%b!#Z+,;Q1wO1S51O1O2S52O3S53Q2g!#8H,!#EK]53Q2WQ50!sr4!~H95O6S54!#DmU!#Zb12!#U,$2s!#9J$S5!#u+,S56!#Dj'2sf1f3O2S57f!up$8f5!#DaE!#ZK0!#V=6EO2S59O2S5:!#9s'd!}K$4yO!#R$259O!#Uu+dO2S5;O2S5<!sJ/1LQ59!~b05;!~E$3fEfR!#UJ'f<!#F1/!#:rG!~R,i2L1bn200212L000010211000!s'$i2M2b!$'?$M!s+$Li2N1!#_&$Nf0O1g01=2Q3{O1Q3|Q3}Q!#Uz'43Q!#UH-45!#U#$!#TF%4;!#3fA4sQ4vQ4xQ!}oO!}A;!#Nr,S5=!#hS-S5>!~61!}Na!}$-!|}%4}O2S5?!}h,51O1S5@O2S5AO3S5B!}-$Q2d!sI,3iO1S5CO2S5D!}GIg01=KS5E!}cVB!}c$!t6'O6!~YaDQ2bQ5B!u+3!~>%!~@c5Q56f1O2Q58g01=oS5F!#I$%12f3!#PI$4O2O2f6!#efK!~505:!}a+5<!#;r%!|y2f@O7!|{]Q4q!#[8+3o!{~'!#=j43mO2S5GO!#Zl5!#3~3>O2S5H!#Zs2!#\Y$!#3S0H!#5h-IO2!sK$!#Os,!}HA!}9CI!#X]&5J!#L:G!#VM+!|?&!$=g%5K!#LC-!#LT%S5L!#K\S!yQ-!#V4&!#8M%2O2S5M!v?%!#K]$S5N!#K36!#U~,!$+O,3!xp-!#UxB5GQ3\O3Q!#Us$!xS0!w{$!xJA?O2S5OO2S5PQ!#Us:Q5O!xF/QO2S5R!{5$P!yq75O!#D[+!#9v%^O2S5S!{_&RQ5S!y+1[Q4ZQ!#Te$!#T=F!u5-CO2S5!$$:%!#TL6!sQ-DO2S5UO!#T[>Q5!#k1%!#T\G!t&-FO2S5VO2S5W!#TkE5WO2S5X!#Tkt!#T@,cO3S5Y!#Ti82ZQ5YO3Q3cO3!sE'!#aR%5Z!#TKp!#TH%5[!yn+f2Q5[!#uD%4R!#T0A!yV'e!$7E,1LQ5V!#]D/5\Q5!$\m+5V!#T2]!s3$JQ47Q!#Ss3Q3m!#StJ1!#Sw4!#qM$iO2S5]Q4j!$$m3S5^!#5E6!#?]2!#5U$_!#?+bY!#I42!yI+`!#HtN!#>NW`!zS$Y!#>Nh!u@%5`!#Juf2VQ!$QF/5a!#WHZhQ54!#j'Kg!u80!#@U$!#Ksf!#=3$s!}8'b!#UB0!#91$Mf3O3Q!#@t-4Q4QO2!$i^$5O2S5c!#X&14O2S5df7O!$nU/2s!$$C$!$OO9!#A[GBfP!#jR+6f:f>fUf^!#~a&!}uAO5O6!#A<+!#K4;!sS$!#K-'O2N!#K/$O!#Kn$P1ri2Q1en1!sd$12P!sd%12Q11122!s^%!s+$P!s^$I!t;L!#<q,!#}7&2x!#Z''PO2S5eO2!$&w+3IQ2xQ!s:%!#Oq,xO2S5f!#Oc'!#he$5f!$<SK!#6-%g!s}&!t9%G!#YC&z!#6n'!t_$h!$<J?2x!#>R-i!$?{$!$#@/5iO2Q!sl5!#\,-1ZQ3?Q!t^&f2Q2xO1f2Q5i!s|%j!sP$@Q10fQQ2xO3S5kfM!tI$!#mlEPO3f=O4S5l!{W'f3Q5lO3S5meQ5m!#mi+?!#mi+5n!sS+>Q5nO3S5oeQ5o!#mf1RO2S5p!sQ+@Q5pO3S5qeQ5q!#8b;!#8h-4k!#8q3?!s+$AQ5]O3S5r!s='8!$ds$5s!#9&5t!#f,4!#9+,!#92/4Q3_!#Q?0!#[ih;Q4}O1S5uO2S5vQ2WQ4OO!#f_|5v!#f_/!#h?D!#;-'jQ2!#yC,!tk[3l!tAA3j!tA$!#oU$?O2S5w!tA+S5x!tD,_!#:?XbQ5K!urH5K!sS$!tL,!$:9X!s+$!$:1B4Q4f!%%j%2f5!$a=12!#3z$yO2Q11f7!sI$!%%h&5z!$X<'2s!$ai%5{!#9Q$5{!sL&!#9<K!$:Y3DfC!#v[,!$SO&fDf4f6fN!#9PI2O6i2R2Hc!u{$R!s+$B!xY$=!#U/,k!#4t$5j!%'X/BQ3EQ4:f=O2!$4D%!s3&12f=Q4:O2Q1N!s:&!$Nz%n!#6H$!$4t&5I!$O2$2f?Q5I!#3w&!$M991!$3O-@O2S5|!#7K-}O!#NP+SO!$S83Q13!$4@&5Q!$P2$!#5J$3O2S5~!#;8+Q12f@Q5QO!$LxHSO3f@O4S6!%/0'f6Q60O3S61eS62Q61!#71+B!#71+63!sV+AQ63O3S64eS65Q64!#741UO2S6!#eW'fCQ66O3S67eS68Q67!#Hs<!#kjDI!#`Z/69!#kh75_!#6Vm!#6C$!$Hp'S6:!#FT_3b!#kp3cQ5vO!#kU8!#jFf!wJ$2Q1L!%/}%6;O3S6<!#Ej'57!#Ea-!#j:RLQ5\!{++Y!#FK$3O3fFfG!z/'4f6!$02H!#CK8002!{}$!#CK9f1Q4:O1!tD$S6=eQ6=!tg$2f>!ue%>Q!$ZW$@!~S+!s3&!|E$!$ZR,@!~S+C!$VU$!~S'3H!$WQ$2fB!$ZA/!~S0!$XY,VO2O2S6?!~-26?!~-'3P!$E]$!}dFVO3fCO4S6@!|^+9Q6@O3S6AeQ6A!}a,E!}a-!$iU'fDQ6BO3S6CeQ6C!}^2XO2S6!$<=+FQ6DO3S6EeQ6E!#Al>!#A`:29O3S6FQ!%#G'!#AR,6G!~5869f4!}x-4!~R7K!sI23^!sP%!~?M!}jE!$RgE!#A=D!$RP,!sr'a!#=}]!#=w36<!$Po'4O2!$0'$2!#==%6Hf7!#=0Q!}|-!#:U/41O2S6IQ3pO2O3f;fIfJ!~&-f:O8!~+QQ12fCQ3P!{Y+6?O2!~K=10!%<e%!~K64Q2xO1!#M51!$7:$3S6Je!#>S26>Q6J!#>@/!vo,!$P^$!ve'2f7!}m%Kg01>LS6LQ1Lf8f3O2!%3t%]Q1cf!#;{&cf0Q!sI%9f4O2S6MO1O3g01>l!%4b&!t4-H!t4,>!#UG'cf4!si&?!t4%!$Q/,f!$%q04!uX$2S6NQ1LQ1[f?Q1LQ3P!#?5,6OO1!#4o$2Q2sQ1LfA!$~Q$!sH'f!#=V'g01?MS6P!tq%g01?jS6Qg01A@S6R!s<%O2S6Sf4g01A`S6Tf`!#4N'!#j4+g01C=S6!#K?$0f6f5O4S6VO4O3fB!$B60i2S2Hn!wI$S!s+$Ri2T4fue!%J'$Ti2U3lft!s3$U!wp%S6W!x6$2!vk3G!vk,=!vk,Q1f!vl&>!vl2!vS+>Q!vC5@!vC7!#7>E^O3fKO4S6XO!#AL,XO3S6YeQ6Y!#7>+M!#7>,Z!sS+LQ6ZO3S6[eQ6[!#7>1`O2S6!$AB+NQ6\O3S6]eQ6]Q1b!uf3Df9O2S6^O1S6_!yZ,!we$]S6`Q13Q6^!|0%aQ!%<B?}Q1fQ13Q5~Q6_!vZ$`Q!%Q>$!wQ$4S6bQ6^O1g01D:S6!sn%!{T'6LQ10f!#k-$4Q1tQ6bg01D_S6dQ6^Q6^!~\'^O2O<O<f5O4Q6a!$j@1ELS6e!#4@$fGf<O2S6fO2Q2r!xl$5!uC$f!v:'!tn%!s7$S6gQ6fO!$_\'Q6fQ1!{Y+Q6gQ13O3!yF$!s[%1LfH!yW'0!#o=%4=!#nx12qf?O2S6hO!$4@6@O2S6iO2S6j!#nc@2qfAO2S6k!#nME6kO2S6l!$k83!#iF?:!$k>+6F!$k5E!#iC6!s634|!$4$Gg01EnS6m!#TeN!#pD@eQ2d!#oo&cQ2VO3S6n!#V`H!$4a,3iO1S6o!#5s$pQ2WQ!sk+O7!tgX6nQ2bQ4e!tY'54!%<$c4e!tg$p!#ZAaa!#WPF!$Uy'S6q!#j,KV!$V[/S6r!#j+Xi2V4__p!#3M$V!{44!~;/;O2Q6<!}},;!}}$f3!#89'0Q13f3!%:e$6!#8V$3O2S6s!#60'3f4!$U,3!#L<=!s+$Vf0Q12fV!#Iq$!sm%!#L9$3fLfAf4f7f>!#A0/Gi2W!$iM$!us%Wi2X2z!#uA$Xi2Y2H!s2%Y!#A^-i2Z3Hn!#@i$Z!#Ak4!tH&6fAO3!$b?%!#@A$1Q12fM!%%_'fC!#;@6Df1!#?-29Q!%%5%Q1[fDQ!%$k&!#;G+F!#;9$!#;G'9!#61+!#>_%Q6QQ6Sf:Q6Tfe!#>E5S6tQ!#>C'4f;O4O4O3fGO3i2[2Hf!v}$[i2\4Hinv!s4$\!#>H-!#C4&!uY$L!#N%'fB!uY7C!up$!uY08Q4u!uY+CQ1LQ5U!#AO-u!ui3EfE!ui08O2Q3>Q6SQ6RQ17!s/$SQ6Tfd!ud4!u_,Ff:O4S6vO4!sY%f1!vF%Q1Lf;!t',Q6Tff!vS8wf0O4f0n0112B!#P3&i2]2a'n2001124!%\g$12B12]S6x!t+$!wa0f0O3S6y!w2%^1p!vi$^!#@OGcO3fPO4S6zO!#Og,zO3S6{eS6|Q6{!#@R+R!#@R,}!sV+QQ6}O3S6~eS70Q6~!#@U1eO2S71!sT+SQ71O3S72eS73Q72!#@X5IfIO2S74O1S75!#@X,!#=H%74O2O3S76!#@SK75Q6bQ74O1Q!#@;DQ6dQ74Q7!#]e&!t=$!#@6%S77Q76!$///!#@4'LfLO2S78O2S79!#4z/78O!#@70!sK%:Q78!#@7,78!#@7-7:!#@7'S7;!#@:+MfMO2S7<O2S7=Q!#@@'!#?C$NO2S7>O2S7?!#@M2OO2S7@O!#@M6PO2S7AO2S7B!$Mj17C!#@P5QO2S7D!$Mj37E!#@S57DO2S7F!$Mj17G!wD&!#`x269!$/wH!$$<$!$8M+V!$/EOS7H!tN&!w1%5b!#SS$0O2S7I!$-x0S7Jf0fQ!{^+!#8F-!#8<$!#86$!#804!#8%@Q5VQ2sfF!t#+!$89'!#gQ+GO2S7K!tv,!#7/+!#4M,17!s5+O2S7LQ1Ng01FRS7M!#Sz$!#3r'2S7NQ17Q7Lg01GiS7OQ1Lf<!#wp%fQ!sW%O3O2S7P!zI%6U!t$%g01HFS7Q!#5M+HQ7PO4O4!sI+Q18!sD+Q7MQ2sf!$>u-7RO1S7!so$fS7TQ7!#Qj,O4O4!#^b2!s|'!tB0f<O4O4S7U!sT-1!#{G$!#6w0=!#6w0h!#6w5!#6t6S7V!#6q6O3fHO!$vw0!w]G!wR$f0!wH1W!s@&!wC2f0!w>%X!w>1!uu1Q7X!w9>SQ7TQ7X!vu@!vX4!ugGE!ud$!u;,!#d<%!s;21!%F/-7KO2Q1N!sJ2!#e+$!{F,HO2S7Y!sl1!%@k4IO2S7Z!t:>Z!#@85!wP3f1!w>0?!w>&i!t6-KO2S7[!wM%\!wM>KQ7\!{`C!${R,S7]O1!wa$\!{XUKf?!sQ2!{U8@!t=/^Q6Tfk!{XJ!xl:K!%A^4JO2S7_!wM0!%Km27[!wb&!%JB6hO!%NX;7[!#IJ,!|\>!x&%@!x&&j!tk-LO2S7`!x&%a!x&>LQ7a!x&C!$v1,S7b!x&&a!x&@!wW4A!#4-0l!wTaLO3fM!w12`O!#]6HjO3fWO4S7c!#B_'MQ7cO3S7deS7eQ7d!#Ce+Y!#Ce+7!#YR'fXQ7fO3S7geS7hQ7g!#Ce1lO2S7i!sT+ZQ7iO3S7jeS7kQ7j!#Ce5P!#?X$lO1S7m!#Ce5l!#Ce$n!#CeLmQ6bQ7l!#CeLlQ7l!#Ce&l!#Ce%<O4S7oQ7n!#Ce8SfSO2S7pO2S7q!#Ce0p!#Ce2!sK$rQ7p!#Ce-p!#Ce/r!#Ce,s!#Ce+TfTO2S7!wI$uQ!#Ce1UO2S7vO2S7w!#Ce2VO2S7x!#Ce7WO2S7yO!$'91S7z!#Cb5XO2S7{!#Cb4|!#Cb6{O2S7}!#Cb2~!#}bE69!#\F%!%-~e3c!$Fb$80Q2dQ3j!#Y9J!$2MD80!#|vv5Q7I!#i0&!$\k%1O2S81!#|cS!#6%CL!#6%%v!#6%,XO2O3O2S82!#5~=XQ82!#5~B!#?P-1Q7TQ82!#5{PM!#5{0x!#5{`XO3!s`,!uc+f=f;!$#[/!#I'Yi2_2C!#]L$_!#ty%!#;,8i!#;,=`O2O2fKfMQ!#6v$!#6L$!#5|$!#4#47qQ7sQ!~c%7wQ7zQ7|Q7~!y`-!$VO@!#apO6q!#a6AcQ2bQ5!$=6&O7S83!{|+83!%7%b1!#]c$!{n$4Q12f1!$VC$!%Lh&!$_`$85Q!$-'%!%7=$S8!$Ka0!$Vm9!yn4fXfb!$}#1!y,Z!#7u'1Z!|y&k!|y-MO2S87O!#740!s;$8O2S89O!uA$LQ87O1fLQ1LQ8!$0R-1O2O3fJfN!#>#Gk!{j$4S8:!#<y'NQ8:O3S8;eS8<Q8;!#>#+Z!#>#+8=!sV+YQ8=O3S8>eS8?Q8>!#>#1mO2S8!$,U+[Q8@O3S8AeS8BQ8A!#>#5QfQO2S8CO1S8D!#>#48CO2O3S8E!#>#K8DQ6bQ8C!#>#K8CQ8!$-m&!t=$<O<f=O4Q8E!#=|57t!#sh1!s7$!#=G%uQ7t!#=e-t!#=e/u!#s]5UfUO2S8FO2S8GQ!#=b'7x!#sc-7y!#=K'!#<:/!#sD8YO2S8H!#sDE8HO2S8I!#sD3Q!#3?8!#Yo-!#3?R!%0=/6q!%0;NS8J!#;c,1Q84f2O2Q85!~2:<S8K!#kf$YQ2qO2fYfcf_!$aM/!~$bfM!}w-NO2S8L!$,>%!#7l%8LO!$BM+kO2S8MO2O3g01IFS8NQ7@!}eHlO3fYO4S8O!tH+OQ8OO3S8PeS8QQ8P!}e,[!}e-R!sV+ZQ8RO3S8SeS8TQ8S!}e2nO2S8!%gt+\Q8UO3S8VeS8WQ8V!}e6RfRO2S8XO1S8Y!}e6X!}e%Z!}eMY!}e$X!}eMXQ8X!}e'X!}e&>O4Q8Z!}e68F!}e2!s7$!u+%8GQ8F!}e-8F!}e/8G!}e6VfVO2S8[O2S8\!}e-y!}e0{!}e+!|l0!}e9ZO2S8]!}eG]O2S8^!}e;!}h6!$v'-!}hP54!#>%AZQ2b!$UD+!#xpJ4eQ2bQ!$vl'S8_!#GOb1f!%NE%4f!#>I$!$re'L!#>O&`!#x]$S8a!#GYD2fdfZO2!#;B'!#>N,`!#>Jj!#N:,7@O2S8b!#sY$!}}$Q1ZfDQ7BO2S8c!#>p+n!#3w,PO2S8dO3S8e!sO&fO!$4f$2f!$Np$!vG$!#bd&1LfOQ8dO1S8gfOQ1LQ8d!#?#-S8h!se'!tN&EQ7F!&ZE&!st5Q1[Q!sY0f!t2$P!tp-QO2S8iO1fP!t=$i!t=1j!wo%!t$6!#6='d!#6=,mO2S8k!tq0!tR%jO2S8l!tO%!s{<!&OW3mO3S8m!&&[$8n!s{,!sp$!tS0i!uz&!t&5!#7b78mfZO4S8o!#6L'PQ8oO3S8peS8qQ8p!#7R+\!#7R,rO!#Ac,rO3S8seS8tQ8s!#7R1oO2S8u!sT+]Q8uO3S8veS8wQ8v!#7R27pO1S8x!#7I-7!t,$y!#7ALxQ6b!so$!#Y%JpQ7!u]'7p!#7A%?O4Q8y!#7A6[!#7A2[!#6{+\Q8[!#7A-[!#7A/\!#7A5WfWO!$6_/7{!#7;-8!}3,!#6B/!#7;8!y5$z!#7;Fz!#J}1!$}dL!$1yVdQ!#Wz/gO3!$4b$8{!$dJ1!$1#G!%/''!%_$-Z!t4'!#v2%3!$dk$3S8|!$4A/!#O6b!#R{%f!#Rj,S8}f0O2S8~!#XK%!}P$`!#7v%3Q1Z!&f`%2!$b9%9!#5G&!#OD@!~c3xO3!~F+!#4e+[O2S91O2fZQ1LQ91!#Wb/1[f>!#8PfQ8kf]O6Q8gf1O6Q8cf;O6Q8ff2O6!%CD$fDQ8eO2!#8&$92g01J_S93!s=$Q7BO3O6Q12Q9!#4A$g01KHS94Q1LfE!#8|%oQ8iO3O2S95!|D%3F!sX$!s4&!{k%95O2Q7O!s<'O3!#[V%F!sk&p!v8-R!#[V$!se&!#q5$2Q1LfG!sS&q!sS-S!#\'%96!t=0!%Fc+!#q8?!#\Y7UQ1LfI!t:&s!t:-U!t:'7!#\xBU!#\x297!#\xM4@Q6Tfu!#>T3O3S98!#\oMU!#pB$!vZ$H!uF&r!uF-TO2S99!uI%:!v]&]!ux$!#9s%J!#\G$!vq%:O!#lNHrO3f_O4S9;!#94'UQ9;O3S9<eS9=Q9<!#::+a!#::+9>!sV+`Q9>O3S9?eS9@Q9?!#::1!sT$!$:k+bQ9AO3S9BeS9CQ9B!#Jf5XfXO2S9DO1S9E!#Jf49DO2O3S9F!#:KK9EQ6bQ9D!#:KK9DQ9D!u>&!t=$<O<fDO4Q9F!#lK8[!#3$$G!#:T19!%rS'!u2'GO2S9HQ9G!#:_,9G!#:_-9H!#:_5\f\!#:_0!#:%$]!s;$!#l91^!sP%!#l63_O!%9{C2qf`O2S9I!#:|E9IO2S9JO!$J>?!s%A!&aR21KjS9K!s@$!v%$!%55%oO2!s1'n!xi%L!s6'kO2S9MO3!sW&!sc%!sE,lO2S9N!sE1g01L!%@b$zO2S9O!s<+M<!s-&eQ10Q5@g01NF!tU$@!sU$!#el+<!s9'3!&tK$!tn,mO2S9P!#;`$!t`/!t4&!sM'qO2Q9M!sM$!sG29M!$cT3!sY%jO2S9Q!s~+5rQ2<!%i|$!s$,!&::M!$Mt%2!s6'HQ10f:O2S9R!&9D0!$~v2!sO$8O2S9Sf=!s5&=O2S9TO4f=!sL0<O2S9Uf=!su/!sK/!$O^8!sa$;O2S9Vf6!tX0=!tX69O2S9W!$ep/!td'7O2S9XO!%]LH!$MJY!$}j&3AO2S9Y!#sBHg01Ng!s?7O5!#S2O2!#BL'O8S9Z!#t`C!uZZdQ!uO+S9[!$Puc!$s|'k!%&X-!uoMd!uo,S9\!#vN$!tae!#>P$vQ5uO1O2S9]!t1+^!t,`9]Q2W!%+#&zO2S9_!#yWf!$WB-5A!$Vn+5C!u5%`O3S9a!t8hd!u=$aQ52O3!$Vv0!s}B9\!tG`!wY+!$Y2%9b!&E]3>O2S9!&DQ&6oO2S9d!%g2h!ul&`!ul&!tF'9!y@/!w1&e!t@o5A!t@25vQ!t0-S9f!t3f!#P2$50!#P2$5vO3S9gQ2bQ9!&13K!$[F9!%jH8?O6!xYBcQ2bQ!&G<7!}%WdQ2W!vn'0!uV$!v]+!$v],!tz9@O6!%GR+!s$3!%5<Xi2`4__x!%Dw$`i2a4__x!sZ%ai2b4__x!sb%bi2c4__x!sj%ci2d5__x1!#Ba$di2e!s5$!&pp$ei2f!s5$!#Ir$fi2g!s5$!$Al$g!s+$<!s+$V!#BrP!#Co,f:!#D\2!%XZ-Lf4f3!#St&!#EE$f;!sW2!sm%!}]$i!#Iv%?Q1zO3!#Eu%1Lf;!$t8&!&>,$Lf<f?O2!%4|$!#P1'!si%j!si&BQ1Lf=f:!$CX$!#J;$ZfB!%&'$LfCfA!s@1@fAO2S9kQ1Lf>fB!sC%!#Va&>!#C_+!tG$!sk$1fHQ12f;!t7%!&WL%!u7+9kO3S9lfK!ub/!s+h!${k<!%9u$`!s+$a!s+$b!s+$!&oY$d!s+$e!s+$!$]~$g!s+$!$b1,!#KK$!$_1/Q4gQ6Tf~!#Qq5!#S%2`!#S%21LfT!#Q[%~!#Q[,`O2S9mO3S9nO!$1E1O3f`!w?$fjf`O2Q1uf_Q9mO1Q9nf_Q1LQ9m!t409JfT!#Z%'9mO2Q1[!#Qu2}O3!#g4'}O2!$184`f1f2f5f6f;f?f@fAfBfKfCfffmOL!#ZQd!|p$J!%Nn60!%2I6!s+$Ki2h2PP!s2$hi2i2RT!s2$ii2j2RS!s2$j!t#$_!t#'10!%Ol4!%$d,!$Bw-_O!#Un&KO!%$k91!%$k;7MQ7KO1g01OKS9oQ7K!#VCGdO3fQO4S9!%L%+GQ9pO3S9qeQ9q!#V@+S!#V@,!#iT+RQ9rO3S9seQ9!#iQ2fO2S9!$%}'fTQ9tO3S9ueQ9u!#V:5JfJO2S9vO1S9w!#V:5v!#PO$x!#V:LwQ6bQ9v!#V:LvQ9v!#V:&v!#V:%6O4Q9x!$+a6<!$+a2<!ub'Q7=Q7<!$+a-<!#U~-7=!#U~5N!&nr$Q!#i_+@!#yt/A!#6P&Q!$^S/!#Ua8RO2S9y!#UaFy!#i_2!#9j$!#9p8!$y&19QQ5sO3S9z!#Qu%!%7<99NO3S9{!s\'!#S-&5]Q2;O3S9|!#R`5!#Rb3!%|3$!#Q555Q3_O4S9}!&ed'!%BLe!#F'%Y!$aW-S9~!#B<Z!t?C!$vY-:0Q3l!#COr8O6S:1!#CRF!#OI%!${|%:2!#C`K!%dL\!u%99O6S:3!u%A3!$?C$!%R2&S:4!vW]h!tW;:O6S:5!#FYa!%fT$3!#Hu4!%$mY!%iZ/!yu@`Q2dQ!':e+v!s%vy!'HN$!s$3S:6!s?9!sI/7!s,%8O2S:9!z'+O8S::!#I7d!#Gs-i2k4__p!#H5$ki2l4__p!':a$l!#5K>!#:\$4Q1Lf3!&k'&1Q12f5f2O2!&jw$1f8Q!%Ww$5f3!s9';Q12f6!%WZ%!#8W%!#A\%f5O2S:;!%UP%!s<+!u{$<!sQ'3Q2sf7!s;%!sO$5Q:=Q:8O!%jsF!#ErN!#EB%!s+$k!s+$lf0Q1BQ1DQ12f\fR!tu$!$84$f\f]!$/g,!&-$'9f?fXfbfgfk!'R]%!#BM$!$0$aO6Q2s!%O0'O2!%w:'I!#G?3xO3fFO3e!%#T%9!$|n8O3S:>Q6vO4g01PgS:?!sS%!s;$Q!$zT$!$z&$!$yZ$!$w]479Q7;Q!$vA$7?Q7CQ7EQ!$tG;!#f:?!s6,I!#f0&!#d;&!$X-e!#7q%aQ3aO!%U4$Q2b!&ME6!#]FE!'Fo':@!}CI!|L'!%%i&1!'^>$!#Np'0!#@^&f1!#~%6f0fQfDf;O3!y\f!%rj&[!s+$\!s+$S!s+$Rf7f0f4f3f2f1O:!yp%!sR;!s+$T!s+$U!s+$BQ1cQ6WQ!#32+!~w$!$ZC'2f!'hn+cQ1ef5O1!#Fl%@!%DQ:@!%DQ5B!%DQ5!%,E7a!{U4Q6V!%,666!#o{,6Tfc!|56!#{GJS:A!s{$!u=%yfD!$r^%!%+sH`O3fMO4S:!%V/+CQ:BO3S:CeS:DQ:!$6X'LfO!#KJ+:E!sV+NQ:EO3S:FeS:GQ:F!#KM1bO2S:!$Ht+PQ:HO3S:IeS:JQ:I!#KP,ef;!wf+Ff9O2S:KO1S:L!wl+2sQ1t!sL$!v]-`Q13Q:KO2O3S:M!#KeC!t4%!ss$f!#tJ,!vR$4S:N!t0&!#K|%c!#K|+1e!sq$tQ:Ng01RBS:Of;!t^+!uj%!sa%2O<Q:LQ6bQ:K!#LlK:KQ:!#PC&!uD$!%-7&:PQ:M!#5X/20f>!#Qu%3Q1tf>O1O2S:Q!#|D+Jf=O2S:RO2S:S!#M</:!$KM'!vX'!sK$TQ:R!#MG,:R!#MG-:T!#MG'S:U!#MJ+Kf>O2S:VO2S:!}<$!#MP$6hO2S:X!#MS+6i!#3s&Q!%FU/000S:Y!#MV/4r!$i93:Z!#MO54rO2S:[!#MR0S:\Q7HQ7Jf0!%i-,!#4o@i2m5cstr!#T}$m!#4~F!v4&3sQ2s!'Qz'O!%+6+3t!z='!$fh@N!$fq/7!#[[%c!%'U-:]!wN%!$1778Q:]!$0pB!'Er,S:^O1S:_Q7TQ:]!$0v?!t=9f7O4O4S:`!$ztB!'G7-6t!%'67:a!$1C9E!%'61!vkKW!vk9!%&}%:b!vfAb!vf=!vO&b!vO@!v24!uVEfEf7!#7IGaO3S:cfNO4S:d!#6F'DQ:dO3S:eeS:fQ:e!#7L+P!#7L,g!sV+OQ:gO3S:heS:iQ:h!#7L1cO2S:j!sT+QQ:jO3S:keS:lQ:k!#7L/<!#7L'Gf:O2S:mO1S:n!#7L1<!#7L6m!#7L$o!#7LE<O1Q!#74$<!#74AQ:Of<!tA+!#7/&<!#7/&nQ6bQ:m!#7/LmQ:!&,b&!u#$!#\u%S:pQ:o!#7/2?!#7/-?!|v%q!#7/%!#5p$r!#6~0V!#6U+WQ:V!#6s-V!#6s/W!#6s,!$y^,L!#@c$S:!|#$!#6p%iO2S:u!#6p,k!#6p':[O2S:v!#6s0w!#6s0t!#6s4!&dV7!yj$!&dV2:z!#]GJ5]!&/j,9!#\d'S:{!$0IG!#\Q$!#Ho&S:|!'&81!$/=9!#]>'!s6&K!$0u0S:}!#]KF!%X,zZ!${J$:~!#IW&;!#\n&!t$9!#\4C!#|T&4~!zK$;1Q2W!$#a+S;2O7S;3!$%|eb!%W\+S;4!su`!#MF$6p!#M;%WQ;1!t$+5!#\?Y6qQ:3!#[0D!$v>Fd!$O&+!&CW+!#X`d!s+$k!|K=!#3<,1L!%#S%;6O2S;7!'kr%f!&s9%f4!#32%S;8O!$_V%f4O2S;9!#7:'f!&iT,f6O3S;:!#MF%!sQ$f:!#46$6HQ15!&D&E!#W{O!$`T$CfP!tk&LfPfCO2S;!%Zy$S;<!u>&3Q;;O3f3Q1tfEO1fPfCfZf4f5f8f@O<!#CQ@!#CHL!#6q%5Q3!#N1-2Q!'j0,3tO!$~g&:c!#:g,!']z&!sg'z!sg<zO!%#P9bO!'^s4!#@pD1NQ3u!t;1!#A#,8!#A#%dQ3u!xw%=!#A$=9Q;=!#DhB!&m^-1Q7TQ;=!#DbT9f8O!%@UE!t:-Q!%Xe8!#B+9F!'k#$5Q3~!wN36I!wD9e!wD73EQ49!sh0!&8+%!s;1!#y#/49O!&8<$!sJ0O!&+o$m!wp3!&8L%H!sv=5H!xuF!%FM9kQ5|O3S;>O2S;?!xh>@Q;?!xhC@!xh4?!xhU@!%F?E!%F0$m!#XK]O3fM!&;&'O!vz/fKf@!%0|5!#FF-E!#FF$;;O1S;@!#F=1E!#F=5;;O2O3S;A!#F=EE!#F='E!#F=EE!tA+!#F=&E!w3$<Q;@Q6b!tr$!#F=I;;Q;!%+_&!u#$!$fm%S;BQ;A!#F=2H!#F=-HO1O2S;C!#VF+TfGO2S;DO2S;E!#:0/;!&2U'!v;'!sK$FQ;D!#FQ,;D!#FQ-;F!#FQ+;G!%&M-HO2S;!s'$IQ!$Sp1IO2S;JO2S;K!$Sv2!s<$LO!$Sy6KO2S;MO2S;N!#Vo1;O!#}G5LO2S;P!#G+3;Q!#G+5;PO2S;R!#G+1;S!&5;3!$h4p!%@t$!$gs5!#ALR2a!sd-83O!&3dk!&3a$3f1!&3a&1Q85!+,+&6sQ!++e5!#?+<!$xH%LfYO2!#3#3fLfcfAfI!&vX/!#>Pc!zb$1ZQ;>Q6jO!%7I%5|O1fLQ5}!#8'$fJfAQ!%6R$!%6$$!%5X2efF!#R}'Qf!{z$TO1S;U!#3f1F!#3f6T!#3f$V!#3fEF!#3f'F!#3fEF!tA+!#3f&F!#3f&UQ6bQ;T!#3fLTQ;!'n~&!u#$<O<f@O4Q;V!#3c2I!#3c-I!u_%e!u_$H!$121;!wG,;IQ;H!#3I-H!#3I/I!$125V!#3'$WO2S;!#q&$W!}_$L!$18-;M!#3/'!}s0!$18288!$1-?89!~W1Q8JQ!%4I&MfZO2fMfdfJ!%4HG!zXP!%4N/AO2S;YO!%4N/;YO2Q!%4B$Q8NQ4rQ!%3S$!%3%$!%2Y2efG!zf+RfEO2S;ZO1S;[!zf2G!zf7Z!zf%\!zfFG!zf+G!zfFG!tA+!zf'G!zf'[!zf$Z!zfMZQ;!'P4&!u#$<O<fAO4Q;\!zf3J!zf/J!zf/W!zf3W!zH,XQ;W!zf/W!zf0X!zf6W!#:P$]O2S;^!zf-M!zf0P!zf+!z&0!zf37>!$8nE7>O2S;_!zq21!#:A:!%3aE!$-j?K!#zJ0;`!#9^+!%2sO!tp,15Q5Mf0O2S;aQ!%2K<f0fN!#8t4C!}<p:v!%2//BQ:yO2S;b!%2/-5TO3S;c!sA&dO!%/G$5!&;I-!%1y/5TO1S;e!%1y$5T!#HG-S;f!se-!tC&CQ4u!#}S$O!%1y6!sY3!%1|&5UO1fPQ6uO1S;g!#Qw$!se3!&lT'TO2Q!%1R'!tJ+!t-%gO2S;h!t$%!so8!%14%!s]'!sR$!t+0U!$#b%!sd2!%0Z$!%00$!%/`2efH!#4Y'SfFO2S;iO1S;j!#4Y1H!#4Y6i!#4Y$k!#4YEH!#4Y'H!#4YEH!tA+!#4Y&H!#4Y&jQ6bQ;i!#4YLiQ;i!#4Y&i!#4Y%BO4Q;k!#4Y2K!#4Y-K!#4Y-]!#4Y2]!#4;+^Q;]!#4Y-]!#4Y/^!#4Y5X!#Gh$lO2S;mQ!#4Y+P!%14/8!#<A+_!#4Y>@!#<A@b!#4N:!#Glt!'Vq$8{!$0RU8|!#a:&!%02a5f2Q8~!vY+90O2!#G7@!%/R4yO!%/R6OO2S;nO2f[!}2$n!#Tv/1[fC!%/RG!#{JH!%/X%;ef1O6Q;bf>O6Q;d!%/X,BQ;cO2!#5a%oQ93!s8$Q:y!%/S$!yM%oO2Q!%/N$C!%/N'5U!#]X$!%jU%!%-V$!s4'!s^&p!%/N$!s<&!%/N'D!%/N'59!{W%!s'$!%/C,!%0]&qQ5V!t5%q!t#0qO!#Y{G!#XB7HQ!%0L,sQ7Y!t/%rO!%}RA;r!wp,S;sO4S;t!%dtD!&&C,Q!%-n[!%2w&rQ7K!t|%u!v,%!%,W$!%,,$!%+]2efM!#Y1%lO1S;v!#7-1M!#7-/;mO3S;w!#6~EM!#6~'M!#6~EM!t9+!#6~&M!v^%xO<Q;vQ6b!tm$!#7%JlQ;!%rv&;!%rv&GO4S;yQ;w!#7+2P!#7+-P!tE%z!#Y++\!}@%{O2S;|!#7;0{O!#Y+1!sK$}Q;{!#7F-{!#7F/}!#Y+,~!#7I+]fPO2S<0O2S<1Q!$Vv+DO2S<!#7L,9!%\V+!#Xp-SO2S<!s|$!#Xm/<4!#Xm5TO2S<5!#Xm3<6!#EI5<5O2S<7!#Xm1<8!$j$M!s%%!$WT2!%,8'!s5%Q!#yK6!s/%!%'G'CO3!s4-:!%'8/!%+N8rO2Q9N!%'[S!#y`/?Q9U!#z/,!%%[$HQ10f>!#dn$f?!#zv0Xf?!#zg,!sC'9R!s=/!s^6!s+&!t$$6O2S<9!sn02!#{G4!sQ$?!tS9Sf3Q9T!tN/V!tN3!#{lD!%%B[!%$mp3f!$xi4!%$@r;!%$@&<:!#_yJ!t&N3`!t&%;!t&g<;Q2WQ!%%6h!#}A$<:!#}A'!'\3+!u%&<!t5g!%&?'6p!%%3~!%%34!$%f$!%#['!%$ep6p!%#K1;1Q!%$Uj9bQ2dQ9g!xShg!&&0/S<=!w<D!%%UC!$~@DA!$~@>!$&O_`!s+$!+Pr$b!s+$!'1s$d!s+$!&rR$f!s+$gi2n5__x1!$\H$ni2o!s5$!+HY$o!s+$<!#:iS!#;l,f!#Zr3!#o:-m!&sJ$!#V1%!$~D29i!sj&!%Hc+B!$}k%!#B]%!&96-fB!$Q:$1Lf<!$|K$3O2Q!$}b'CQ1LfA!$}b2C!$}b&D!$}b&5fC!$}G%!#~>,!$~y&5Q2sf;f@O2f!$pL+1ZfB!'$,$Lf@fD!sm$9lfM!uB/!s+n!$}Qr!&sk$o!s+$!&0A6!#Id&TQ!++6$@Q10p+01@Q99O3S<!#={$3faO3Q1u!$-J$VO1f`Q99O1Q<>!$|I+9O2f`Q1LQ9!$&L0<7fSfT!$|d5~O!$|d+~O!$|d5!$|b&7f8f<fAfBfCfHfIfOfnON!#Ocj!{l$K!%Qk,;u!%id'7!&xM$!vR2!#Kz&G!#Z?-Tft!#~95!w#,0!%$}%!%SZ&tQ7ZO3O2S<!$#v1O3fV!$G='IQ7RQ;!&bx$!#Mm,<@!#LA5!#IS;;zQ;|Q;~Q!#H$$<2Q<4Q<6Q<8!$h6<!s%$!$va4!#E|+8!#E'K!$bF2!s<07Q<9!+\$2!$@L+K!'t:1!s\,9XO4S<Af7!#C[0!$@Gp;0!$;|%!$?d95!#@8A:!$?T/!$tfF!%Cma!#@^$9]!#@^'!#CUh!%fL%!'K&$Q2dQ5?O!#}Oc!#;}8;O6S<BO!$@8C!#BN@VQ2b!&^V,gO3S<C!u%+!wz@CQ!%ht-!']I]!#=I:!$@~H!}7&rQ11Q;7!']#$1f!,J#$0f6Q13O3S<DO!%:R&!$rG%!#<$&!%ap,S<Ef!,IT$Q2sf6f4O2!su&Q6H!$rS$1Q12f!sE%!s^/!+WQ$Q<F!#=^$!#:Zo!$AH5TfaO2S<G!#=}%a!#TW$!#{w-f3Q<H!$AH&VO1!#9$4afTfk!$AY%IfQO?!#8tj!#6n4g01Rf!#[F$fM!#l?%XQ7]O2S<IO1S<J!#?q+!#Zz$!#X;$<IO2S<KO3!#\3A!#[Z+;xQ<JQ<K!#[DI<IQ<I!#[D%<I!#[D$!#8k?!#[1+Q2sf!'ud,O2S<L!#kP1!s7$!#[;-<LO2S<MQ<L!#[;,<L!#[;-<M!#k[5]Q2sf!&d,-!%37%!t\+^fQO2S<NO2S<O!tR1N!tR3!sK$PQ<N!tR/N!tR0P!#\g+<Q!tU,_!';6$S<RQ!#\d'<3O2S<S!#FL+<5O!#\d07vO2S<T!#\]2U!#m@0x!#\S4V!#zv6xO!%4f1S<W!#='KM!%_q,;O3S<X!$VH&<Y!$Vr55sO3S<Z!sH&[!sH&!sQ5!%5G+!%c^+!#]4'6F!#\o'!%6+-!su+!tl59QQ<X!%5q7!#]Z'!%a]D3Q<A!#[R-!s+$<9!#>C-!#>O0!#?0-7!#?&33_!#>sv!%2EB<<!#TB,cQ5AO3S<\!#9f'!#;7W<\!#VT1!tOE!#?}O!$[6y9c!%U[&A!'T^$3S<]!u:H2cQ2WQ!sS+!vU[]!vUN!tA%!vUP!v#D!,HK-<!#D%f2V!#@|%_!v>$<!#D+m!zi%!&\K8!'4v&!#A]o!#AK?f7!#AA'2n!#8C,2n!#8C$!#AQ%!$[}15Q<FO2S<!,[`-<`!#9&-`!#?U-2!#:U+!#BB$2O2S<a!#9H%8}!,eS$!#B6%9!#B6&!sa$5f6O3!#Ahpf!$/1,c!'Xd$f3fVfc!#A=45Q1tfXO1f4f6f7f:fKO=!#A@,Wi2p!'6i$!$Da$pi2q2z!wt%qi2r2H!s2%!,J=$!#AbA!$3]%!#Ad0!&::';r!#q^&!#=~+Q!#A%%!+/i$!#q~-Q2sfI!#EY-bO2S<cO2S<dO!&;`$[fU!sR$!#~f&Q<bO!%,e,S<e!t3$!$v6&!#S,g!z7'!'',_!#l>%!}]'<CO!'c'1!%45L!#<{$b!u~%!+<C%!uy/f!v0/O!''O/f0fT!$ui'!t0$!#GCf!t`%7Y!w`17R!tV1!$~P%7Z!xo/!$&>%!&/a&uQ7_O3S<gO2S<hQ3AO2!y73J!#Db0S<i!y1+Vf0!xl0!+>4%ZQ<?Q1ZQ3AQ<dO2S<j!zC-f!$8~%fVQ7_O1S<k!sg4!tO$g01SQS<lQ<cO1S<m!{-/!$Rj%LO2S<nf0!se+!$zpFsO3f`O4S<!&B5+VQ<oO3S<peS<qQ<!&B5,b!x&+S<!%W_+aQ<rO3S<seS<tQ<!%Wb2uO2S<!&B5+cQ<uO3S<veS<wQ<!$9S0N!$9S'Yf!uE$xO1S<y!$%K1N!$9S5<xO2O3S<z!$%SEN!$%S'N!$%SE!sO'!$%S+N!xT$<Q<yQ6bQ<x!$%PK<xQ<!+&>&!u#$<O<fHO4S<{Q<z!~t3Q!$%P-Q!|j%|!#Kg%!$$9$}!#K^0!'rb'Q<1Q<0!#9O-0!#KS/1!#KS,~Q<PQ!#KB'9yO2S=!#jh,<!$1F+!$#o/000S=1!#K70v!#K73=2!#K7/!#Ky/!sF$!,xg'!$G#@!#56?LQ!'9=+XQ10Q4O!s5'Z!#C_&=4!#5DR!#>c$!tm,!#5M%N!%?-$Q4fQ2sf!#8I-=5!#5N<!#<O$f0fU!#e|5!#5^q;JQ<mO3!y}&3AO2S=!+h]&3AQ3AO3S=7Q=!#@Q%Q;PQ<!'z}$qQ7b!%B$$g01SoS=8!&2&$TMS=9!#42$TlS=:Q=:!#>33O2S=;fMO2S=<O2S==Q==Q!s\'UKQ=:Q=;g01UlS=>!&s|-O2O1S=?O2g01VKS=!&2r$!y7%!y4,!s5%f0!sn%fNO2O1i2s1!#sp$s!t8%O1S=AQ=!'pU'!sk'=!uz$BO6Q!t+'Q=AQ=<Q=?f0O6O6i2t2H!$F}$t!s+$Jf0O!+rL%!s0,Q<jg01VhQ3AQ<cQ!#5r$!#5H$!#4x$!}|<<|Q<}Q!|y+=0Q=1Q=2Q!{eK!#G]8!$O9,!#IaE=4!#JY&!$OcW;a!#4:&LQ8`Q8}O!&rS=!{O8!$Z#o3!+pp'!#;C%JO2Q<j!#=|'<!$Lj$!#=|'LfJ!#=y%vQ!'8n$!%ML$LQ1[fWQ7[O1S=CO2S=!%HB&!$O4-ZfIQ<nO2S=EQ1ZQ<g!s4&F!#=_0!sb7<kfVQ1LQ7_!{Y-1S=G!#=W-!t2%JQ;N!tf&!tT8[Q!s\3!#>{$=CfW!t1$[!t1/O2!sn1!#>KFtO3faO4S=!$^$+WQ=HO3S=IeQ=I!#>H+c!~U-!,5|+bQ=JO3S=KeQ=K!#>E1vO2S=!#`L'fdQ=LO3S=MeQ=M!#>B/O!#>B'Z!#3V$NO1S=O!#>B1O!#>B5=NO2O3S=P!#>BEO!#>B'O!#>BEO!tA+!#>B&!%Pg$<Q=OQ6bQ=N!#>BK=NQ=!&yC&!u#$<O<fIO4Q=P!#3A2R!#>?-R!u_$<OQ<QQ!#ad$<SQ<UQ<VQ<!%S=,!#<4Z!#<$':~!#qr$4P!#;sc!#;m$;6!|w$!,'s%!#;]8b!$MP,VO2S=QO1fb!{C$Q!{;/Q1[!#;vm=EfEO6Q=Ff9!$M@$<h!~7$Q93fI!~D&3!s@%3AQ<i!%^q,J!#JZ%<?!#JC$<dO2g01WL!s8%Q<d!s`$<e!sX-;sg01Wo!$K%,!#P-i!%^f3!#bB$!xgI!#[O%g!x\B!zG'!wR'f!%M{$!#7rj!#S/n1!$d{s!#D|$4O!%a/+!&a>P!#Es-!#T'-!$A_+!#F$&!#=9^!%]z$4f!wk-!#\&%!%am%Q!#Ey0Q!&a%$!#Bg+!#=e=RfTfafN!#=Xm7Q7SQ9oQ7R!$+{~1!$+u6!+`q,!sB2{Q<ZO!%|-C!s+%3^!%FA/=R!$K++}f2!%|-m[!#dul2ZQ2V!#du%!%{l'=S!t$C!sHE!#ivV!%}D%!%jb'!%}AGe!tXZ:1Q!%zp]4l!%EWG!#6gE<_!#l]G<_Q2dQ!%wl/!$B^i!$+/I6Q!%wP+1O2S=T!#h;$8!-2h%!%,6%2O2f4!#Ve&f7f3!'q8%15f5!$+e&;!sA$!%wc87!&@4&!#@x&<E!t+%<E!%wE~B!$'~&BQ1DQ<Gfkfl!#i>4Tf:fDfIfQfqfvfz!$'UlO2!#L,'!$=-1<@Q6Tfs!#U|5Q;tO4!$ah$!$GK$!+d|Nu2H!&;q$u!s+$!-6E$i!s+$!&;k$!&;K55OO2!%<d5!%9q;;CQ;EQ;GQ!%8F$;KQ;OQ;QQ!%6L1!%w{>!,;r$!#|;'!$<+04!%Uz0!+O;l!'P6$3!$NlJ!$N?,!,9pj5!$'g%57f2!'PO]!$C3&LfK!yA$YO3f!-:_4f<fA!'MdG!$EVL!+k2Li2v2D!#Y`$vi2w2D!&NG$w!'qo$!&C+,1!&D'$00i2x1a!sc$xQ7MQ3tO1Q9oQ3tQ!%dZ$!%d0$!%c`$!%`d;:qQ:rQ:sQ!%_P$:uQ:wQ:xQ!%^-,!$:g>!#?+5MQ9z!$-h&=U!$-=3!$cH$pO2Q9L!#?S9!$-a+P!$-a'9NQ!&<q/!sX$=U!$-/2!$d,K8Q9S!,EP1!$bi28Q<9O!&hq5!sE+3_O4f8!s=2!+NZ&9Xf8!$FB0O!$-Or!$E}A!$[k-3a!+gn2!sz9<BQ;2!$%yF!%^JD!%]jD!&@9[:0!#TaA!&[7$a!ue-!#C'X!$FJ8<!&\_B!,}p$!&?}~!&?}A=O6Q!&?Mw>O6!s|-!&;D0!$,=o!$^?$!#Bq0B012li2y4__p!$^%$y!#4SKr!$H5-7Q1Lf5f1O!',2%1f9!s@,!$,00!$+h'Q:^!$,,$!sh,6f!$}l$!#Ci$8!%I{$2f5!,zY$Q11f?Q12f:Q1Lf7!-89+5!$,k$Q11fBQ12f9!#D/,:<fDO!&<]/;!#D2-2sf:f;O2S=V!#;^$=V!#D;V!#DMT!$]54!&<~5!s+$y!&=+-ZfPO2Q;<!$Yx&;O2!%c}-Zf[!%:g-!#<u&!$I]$:f@fVf`fefi!&=B%!#<}$!#E<j2s!+pj'!&=H>:AO3fC!&=H+4!&4q8O3S=W!&4v$!&=C$4Q!s6$Q!&2|$!&2R$!&2&$!&-i;:QQ:SQ:UQ!&,>$:XQ:YQ:ZQ:\!#Tn>:{!%t0>4j!$B{5S=X!#;q9:|!-8M6I!#;M5=!&}_/f5Q!%shv!+zVB!#;%13fO3S=!,6c'7Q!%raF!#:hf!#V_E=Y!&@k=:@!#Qvm!yB9r!-]e%!#Qu%8!$;d$;8O2Q;9Q;:!#^L%2!%6N,!#R-&!%pu$!#Pkdf!'N5&OfBO2S=ZQ!%4B,=Z!~z'DO1fBfOf@!~g&<O;!~Wl!&BC=!s+$!&Ao/i2z2I!#I>$!-Kh$2f!-_b$3f2f0!+|w%!&e#$2!sj;!wH,6K!#lk&Zf!--`03!#8h&LQ1[f7Q1LQ3H!#t`1!&BG&6M!#cK2!#S35f3Q6TfX!#S26!#Ly'5f!#Ek$3f:!$@_9!u@$!+bG+!%IH+@!#u9,[!s:$!#T_61zQ!&D&%!s;$7Lf0Q!%rC'!%kJ$!$%Y+O1S=\!tw-2S=]!%lr/0!#zC%WQ=\O3O2S=^!yT%!%:B71Q=^O!%lo><fO1S=_Q7TQ=^!w1-!%lfI1f0O4O4S=!&5$1i2{2cli2|4curr!%:8%{00012112|!y+'{!$mU,g01XXS=aQ7!%M/'f0!xc$!wd%6!#zF&g01Z0Q=[!#zNGRO3f?O4S=b!y9'f5Q=bO3S=ceS=dQ=c!#zQ+A!x>-e!sV+@Q=eO3S=feS=gQ=f!#zT1TO2S=h!sT+BQ=hO3S=ieS=jQ=i!#:~-!#B}5!,In,5>!#WJC!#8k8!'`xC!$gT$!#fL+kO7S=l!#7r_!&%_%!$OC'=m!#H1ZaQ:4O7S=n!sg[!tu@!,x_$c!#gg-S=o!t9,!#e|[!'dg'S=p!sVBOQ!,716!#[\UB!#em@!'dw%!-%%%S=qQ1O!+^3'4!,6s&=rQ11Q5df8O2S=s!#Gz,nO2S=tQ!$Ps%?O!&+AT!#dk81!-r$-FO!${N5FfJfKfPfTO:S=!#b_$=!#:e3!%dV3!#gM-!#9>%=[O2S=v!#JX$=vQ1:Q:6O1S=!-oP$!${;%!#3g'Q=eO2S=xQ!#7bT!#7=9X!#7='y!#7=@y!#7=<!#75%y!#75?!#6p2!#6bEQ63!#7U$O3f7!#6L&S=z!&Gb&!v`%!v0${Q=zf1Q=eQ={!u{$2Q61Q!,6{$!,6S3!%wg'!+Q]-2S=|!%/T-!&aL,O!%Ew2fH!sB-!$D02}!%Ex1f!/>o+S=~!$D>3>0!$hO5=~O2S>!&]Q0DS>2!#DQ85t!#^|8Kf2!#^%$!,hV$!%W@`!+jG$i!#gxI!#4V9=k!&t+^!&siH!${Q'!#yUa!-1u%!#9|'>3!#7+Cj!sxBi!#:v/!&<[o!#uI=0Q8`!#X;'!,0%$!&mm'12!&mh$O!#u6%!#uO+4!#Ya$6O2S>!s<$2Q>4!$ynC!#JoP!#6c'IO2S>5Q!-m<$q!#6p-f>!#6r&IfHf6fDfMfN!#Jv/!,d^H!#G&%3!v5+Q1Z!|{%fAO2Q6l!#I='0!$Vl8Q2sf@!&KQ$>!v3$7!w$/!$?s$13O2S>8!$@71!se&qO2S>9!tN,!s|+!+{Y$O2!$WM,!#4m@=|Q=}Q>0Q>2!xZ,!$;+Z!$hu+!$1+$i!'kH'!~M0!$;7Z!&be$LQ8`!%m,$!zJ$!y?5!+:l6H!$:v/!xUI!tC%>6Q2qO3Q=6Q!$O=-2sfCQ4tO2!sD&8Q10!$M=$Q=>fD!$M_%!-6E$>:O2S>;Q>;!sH';O2Q!$NIC>fE!sm&EO2O2O!#rj$sQ!$NC$!$N/3>!sQ$0O6!#R<%J!s+$K!$Mw'!s0-Q1LQ>9!yy$g01[JQ>9O1!#|b'>7Q>8O3e!{<,@O2Q6j!sS%k!s7$Q6i!yoW!,@$4!#\N%!s632Q3^!#zXG]!#7>C!$/9+<^!#5wPQ1!#5S2;6!%DV$!#Xd$<a!#4`@f0!#=F'fHf6fN!%hc/!zCI!w'L!#7Y2!#aE%>!%<o6L!#=U`ZQ!'3>/c!%O<L!#Lu;!t?AY!#^o/!#<zb!#N|$!'^F38_!#</]!/>K92Q!$27$!/>B'!$PF$5c!#DI'Q86!#m'$!#;IQ<f0Q>5fI!#Dm'!#5C,6fMfN!,&]/!z&HO5O6f5Q5}O1f3!-GI-={!$kl/=eO!#]A-!-fC0!sD$!#]M2e!{,P!#?f5=X!#3>2I!%D61!$-kM!zCZ!/F],3j!-TM$!zNK!#Cu-!sH9!,dM-!u,P4lQ:1!tP/!#=6E!$GO&2i!$GO,!%^r'!#Dw_!$;EF1f4Q!/3G$m!y]%SQ!,d;$:;!#ui$!$Gx&4Q!#D\$!$Gx+z!#D_Y!#TJ:fH!,bQ$!#TB2If>fDfNfSfW!#DNTO6Q=xg01\NQ=eO1S><O6Q=aQ=xO1g01]2Q=x!#CU%={!v0%Q14!/9&%:Q:7O1S>=O!&+`+!#<WO!&#+3{!{w[!/OVHf!u>$wO!$$v6!t#9<^!t#E!'=^&!u~$!#LQ+!zRA!vj'2!#dr-!z%%=!/H|+2!'1@%Q15f1Q!w/'!yY,f0Q>1f8!$|//!#=BH=xQ><O6O2!#y='7MQ=[O1S>>Q9oQ=[Q!#eK$!#dy$!#dQs!#c]D!#c0D!#biD!#axD!#aKF!$HL7!#aKq!#a;$=rQ!#`x$=tQ15Q2n!$%cD!#`mCQ!#`7J!$E_:!#_BSV!#_B&>!&]J>1Q>?!#_BB>?!#_Bs>>Q!#nz/Q>>!#n{,5!-%',HfS!#s@'!#rH,4!sK$i2}4LOO!$Gq$}i2~5RM_T!$@i$~i305RM!/Vh%30i317RM_step!s7$1i322R!sR$32i332!/-V$33i342C3pB013!%i_$_!$AC10!$AC+!sF$Ii352C1!sX$5!sR+1!sR52!sR$62!ta&6i371L!s1$7i382G!u>$38i392GS!s2$9i3:2RK!s2$:i3;2LR!s2$;i3<4HLg'!s4$!&l&$I!s2%i3=3HLg!s3$=i3>2_H!th$>i3?2MM!s2$?!uH?!tt%@2R!t9%@i3A4Hcnt!s`$Ai3B2HN!s2$Bi3C2Hk!s2$Ci3D1!s1%Di3E5cou!sX&Eo").
Qed.
End Sub.
