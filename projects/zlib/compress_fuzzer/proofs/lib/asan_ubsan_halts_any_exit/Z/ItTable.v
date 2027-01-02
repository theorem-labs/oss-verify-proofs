(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/ItTable.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZProg.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InflateState.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import Inftrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import InftreesCoverage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItDefs.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItGen.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItMath.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItSort.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItCover.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ItShape.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_ItTable () := "I99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8codetype00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z7ItTable5ty_okC56Stdlib6ZArith6BinInt1Z2leC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z6ItDefs2NCC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z@InftreesCoverage5nsymsK99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8codetype01C46Stdlib9micromega;ZifyClasses7rew_iffI47Corelib4Init5Logic2eq00I47Corelib4Init9Datatypes3nat00C47Corelib4Init9Datatypes6lengthI47Corelib7Numbers7BinNums1Z00K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01C56Stdlib6ZArith6BinInt1Z6of_natK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive02K47Corelib7Numbers7BinNums8positive03C46Stdlib9micromega;ZifyClasses5mkrelC47Corelib4Init5Logic7iff_symC56Stdlib6ZArith4Znat5Nat2Z7inj_iffK47Corelib4Init5Logic2eq01C56Stdlib6ZArith4Znat5Nat2Z9is_nonnegK47Corelib7Numbers7BinNums1Z01K47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t02I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr02K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr01K47Corelib7Numbers7BinNums8positive01K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega5Tauto8GFormula03K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundI47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findI47Corelib4Init5Logic3and00I47Corelib5Lists7ListDef6Forall00K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8codetype02K99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<InflateState8codetype03".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition ty_ok (ty : codetype) (ll : list Z) (bits : Z) : Prop :=
  match ty with
  | CODES => NC ll <= 19 /\ 7 <= bits /\ Forall (fun l => l <= 7) ll
  | LENS => NC ll <= 288
  | DISTS => NC ll <= 32
  end.

Section AbsProps.
  Variable wl : list Z.
Variable ll : list Z.
Variable table : Z.
Variable bits : Z.
  Hypothesis Hll : Forall (fun l => 0 <= l <= 15) ll.
  Hypothesis Ewl : wl = wl_of ll.
  Hypothesis Hbits : 1 <= bits <= 15.
  #[local] Set Default Proof Using "Hll Ewl Hbits".

  Lemma HWa : forall l, 0 <= W wl l.
  Proof. rewrite Ewl. apply (W_of_nonneg ll Hll). Qed.
  Lemma HLa : length wl = 16%nat.
  Proof. rewrite Ewl. apply (wl_of_length ll Hll). Qed.
  Let HW := HWa.
  Let HL := HLa.

  Local Notation W := (W wl).
  Local Notation NZ := (NZ wl).
  Local Notation MAXL := (MAXL wl).
  Local Notation MINL := (MINL wl).
  Local Notation TM := (TM wl).
  Local Notation LEFT := (LEFT wl).

  Lemma nsyms_ok : forall ty, ty_ok ty ll bits -> NC ll <= nsyms ty.
  Proof. ltac2:(KReplay.run1 (kr_t_ItTable ()) [] "p%1p'2g0000S10g001PS11f0p,2llp,4bitsO3S12Q10Q12g002fS13g003BS14p,2llO1g004TS15f1O1O2i203HtypB1120f1Q11g0063S16p,2llp,4bitsO3g007Sg008:S17g008TS18g0093g009SS19p,2wlO2S1:g00:1S1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;Q1;g00:PO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1<O3Q17Q19g00:oS1=Q1:O1S1>g00;OS1?g00;mS1@Q1@Q1@Q1@g00<RS1AO1O1S1BO1O1S1CO1S1DO3S1Eg00=7Q18Q19Q17Q18O1Q1=Q17Q19O1Q18Q18g00=\Q17Q19Q1=f1O1Q1=f0O1O3Q17Q18f1f0O3g00>9f1f0O2O3i211ypB0121i221xpB0122Q1:Q1>g00>\S1FQ19Q1>O2Q1<Q1DQ1FQ19Q1DO2O<p,2HLO4S1GQ1Eg00?6Q1:O1S1HQ13g00?[S1IQ1>O2S1Jp-0Q19g00@9S1Kg00@YS1LO1g00AES1MQ1LO1g00AeQ19f1O2S1Ng00BCS1OQ19O1g00BaS1Pg00CES1QQ19O1g00D0S1Rg00DOS1SQ1Sg00DoS1Tg00EOQ1QQ19O1Q1RQ1SQ1SQ1Tg00F3S1UQ1QQ19O1Q1RQ1SQ1SQ1Tg00FWS1VQ19g00GBQ19Q1AO2S1Wg00GeS1Xg00HLS1YQ19Q1?g00HoS1ZQ1ZQ1BO1S1[O1O1S1\O2O4g00ITS1]O7S1^g00J4Q1QQ19O1Q1RQ1SQ1SQ1Tf3O6O7g00JXS1_Q1SO1Q1^O8g00K:Q1QQ19O1Q1TO2S1`g00K\f0f2Q1Fg00LNS1ag00LnS1bO2Q17Q1ag00MNf0f2O2Q1bO3dg00N:Q19Q1If1O3O4S1ci234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__p1pB0127p-0Q19g00NYS1dQ13f0Q1\O2f1O2Q13f1Q1\O2pB1000pB1126pB1127f0Q1dQ13Q1?Q1ZQ1ZQ1AO1O1O1S1ep,4bitsO2g00O4Q19Q19Q13f0Q1eO2i281lpB0128p,2llO3O2Q14p,2llO1f3O3i297__arithpB2129i2:4cstrpB212:i2;3HL0pB212;Q13Q14p,2llO1Q15Q16O1O2epB0120Q11g00OUS1fp,2llp,4bitsO3Q1GQ1EQ1HQ1JQ19Q1KQ1LO1Q1MQ1LO1Q1NQ1OQ19O1Q1PQ1QQ19O1Q1RQ1SQ1SQ1TQ1UQ1QQ19O1Q1RQ1SQ1SQ1TQ1VQ19Q1WQ1XQ1YQ19Q1?Q1@Q1@Q1@Q1@Q1@Q1[O1O1O1O1O1O1S1gO2O4Q1]O7S1hQ1_Q1SO1Q1hO8Q1`Q1cpB2123pB2124pB2125pB0126Q19Q13f0Q1gO2Q13f1Q1gO2pB1000pB1126f0Q14p,2llO1f3O2S1ipB2129pB212:pB212;Q13Q14p,2llO1Q15Q1fO1O2epB0120Q11g00Q5S1jp,2llp,4bitsO3Q1GQ1EQ1HQ1JQ19Q1KQ1LO1Q1MQ1LO1Q1NQ1OQ19O1Q1PQ1QQ19O1Q1RQ1SQ1SQ1TQ1UQ1QQ19O1Q1RQ1SQ1SQ1TQ1VQ19Q1WQ1XQ1YQ19Q1?Q1@Q1CO1O1S1kO2O4Q1]O7S1lQ1_Q1SO1Q1lO8Q1`Q1cpB2123pB2124pB2125pB0126Q19Q13f0Q1kO2Q13f1Q1kO2pB1000pB1126Q1ipB2129pB212:pB212;Q13Q14p,2llO1Q15Q1jO1O2epB0120i2<1cn0112<0003010101f0O1pB0120i2=2typB012=o").
Qed.

  Lemma room_enough : forall ty u, it_not_enough ty u = false -> ty <> CODES -> u <= it_room ty.
  Proof.
    intros ty u H Hn. destruct ty; cbn [it_not_enough it_room] in *; [congruence| |]; apply Z.ltb_ge in H; exact H.
  Qed.

  Lemma countz_zero : forall x l, Forall (fun v => v <> x) l -> countz x l = 0.
  Proof.
    intros x l H. induction l as [|a l IH]; [reflexivity|].
    apply Forall_cons_iff in H as [Ha Hl]. rewrite countz_cons, (IH Hl).
    destruct (Z.eqb_spec x a); [congruence | reflexivity].
  Qed.

  Lemma codes_short : ty_ok CODES ll bits -> 1 <= MAXL -> ROOT wl bits = MAXL /\ MAXL <= 7.
  Proof.
    intros Hty HM. destruct Hty as [_ [Hb H7]].
    pose proof (MAXL_spec wl HW HL) as [M1 [M2 M3]]. pose proof (MINL_spec wl HW HL HM) as [A _].
    assert (HM7 : MAXL <= 7).
    { destruct (Z.le_gt_cases MAXL 7) as [X|X]; [exact X|]. exfalso.
      specialize (M3 HM). replace (W MAXL) with (ItDefs.W (wl_of ll) MAXL) in M3 by (rewrite <- Ewl; reflexivity).
      rewrite (W_of ll Hll) in M3 by lia.
      rewrite countz_zero in M3; [lia|]. apply Forall_impl with (P := fun l => l <= 7); [intros v Hv; lia | exact H7]. }
    split; [|exact HM7]. unfold ROOT. lia.
  Qed.

  Lemma incomplete_facts : 0 < LEFT -> MAXL = 1 ->
    MINL = 1 /\ W 1 = 1 /\ NZ = 1 /\ ROOT wl bits = 1 /\ TM MAXL <= 2 ^ MAXL.
  Proof.
    intros HLp HM. pose proof (MAXL_spec wl HW HL) as [M1 [M2 M3]]. pose proof (MINL_spec wl HW HL ltac:(lia)) as [A [B C]].
    pose proof (LEFT_sign wl HW HL) as [_ [_ LS]]. apply (proj1 LS) in HLp.
    pose proof (TM_step' wl HW HL 1 ltac:(lia)) as T1. replace (1 - 1) with 0 in T1 by lia. rewrite (TM_0 wl HW HL) in T1.
    pose proof (OFF_MAXL wl HW HL ltac:(lia)) as OM.
    rewrite HM in HLp, T1, A, OM. rewrite (OFF_1 wl HW HL) in OM.
    replace (2 ^ (1 - 1)) with 1 in T1 by reflexivity. change (2 ^ 1) with 2 in HLp.
    assert (E1 : MINL = 1) by lia. rewrite E1 in B.
    assert (W1 : W 1 = 1) by lia.
    repeat split; try lia; unfold ROOT; rewrite ?HM, ?E1; try lia.
    all: match goal with |- ?g => idtac "REMAIN" g end.
  Qed.

  Local Notation len_at := (len_at wl).
  Local Notation hf := (hf wl).

  Lemma first_fail_eq : forall root ty,
    first_fail wl root ty = zsearch (fails_at wl root ty) 0 (Z.to_nat (NZ - 1)).
  Proof. intros root ty. exact (@eq_refl Z (zsearch (fails_at wl root ty) 0 (Z.to_nat (NZ - 1)))). Qed.

  Theorem it_abs_props : forall ty, ty_ok ty ll bits ->
    let '(ret, ws, toff, bits', ww) := it_abs wl ll ty table bits in
    ret = 0 ->
    1 <= bits' <= 15 /\ table + 2 ^ bits' <= toff <= table + it_room ty /\
    (forall i v, In (i, v) ws -> table <= i < toff) /\
    (forall i, table <= i < toff -> In i (map fst ws)) /\
    (forall i v, In (i, v) ws -> entry_shape ty bits' (toff - table) (i - table) v).
  Proof.
    intros ty Hty. pose proof (MAXL_spec wl HW HL) as [M1 [M2 M3]]. pose proof (nsyms_ok ty Hty) as NS.
    assert (HR : 2 <= it_room ty) by (destruct ty; cbn; unfold ENOUGH_LENS, ENOUGH_DISTS; lia).
    unfold it_abs.
    destruct (Z.eqb_spec MAXL 0) as [HM0|HM0].
    {
      intros _. change (2 ^ 1) with 2. split; [lia|]. split; [lia|]. split; [|split].
      - intros i v [H|[H|[]]]; injection H; intros; subst; lia.
      - intros i Hi. cbn [map fst]. assert (i = table \/ i = table + 1) as [->| ->] by lia; [left|right; left]; reflexivity.
      - intros i v Hin. right; right.
        assert (v = code_pack 64 1 0) as -> by (destruct Hin as [H|[H|[]]]; injection H; intros; subst; reflexivity).
        rewrite code_op_pack, code_bits_pack, code_val_pack. cbn. repeat split; reflexivity. }
    assert (HM1 : 1 <= MAXL) by lia.
    pose proof (MINL_spec wl HW HL HM1) as [MA [MB MC]].
    destruct (Z.ltb_spec LEFT 0) as [HL0|HL0]; [intros X; discriminate X|].
    pose proof (LEFT_sign wl HW HL) as [LS1 [LS2 LS3]].
    assert (HK : TM MAXL <= 2 ^ MAXL) by lia.
    destruct ((0 <? LEFT) && (codetype_eqb ty CODES || negb (MAXL =? 1))) eqn:Hinc; [intros X; discriminate X|].
    set (root := ROOT wl bits).
    assert (RR : MINL <= root <= MAXL) by (subst root; unfold ROOT; lia).
    pose proof (root_range wl HW HL root RR HM1) as RR2.
    destruct (it_not_enough ty (2 ^ root)) eqn:NE0; [intros X; discriminate X|].
    unfold loop_abs.
    destruct (Z.ltb_spec (first_fail wl root ty) (NZ - 1)) as [FF|FF]; [intros X; discriminate X|].
    intros _.
    pose proof (NZ_pos wl HW HL HM1) as NP.
    assert (Hnf : forall k, 0 <= k < NZ - 1 -> fails_at wl root ty k = false).
    { intros k Hk. rewrite first_fail_eq in FF. apply (zsearch_before (fails_at wl root ty) 0 (Z.to_nat (NZ - 1))). lia. }
    pose proof (used_lower wl HW HL root RR HM1 (NZ - 1) ltac:(lia)) as UL.
    pose proof (used_enough wl root ty HW HL RR HM1 HK NE0 Hnf (NZ - 1) ltac:(lia)) as UE.

    assert (HU : 2 ^ root <= used wl root (NZ - 1) <= it_room ty).
    { split; [exact UL|]. destruct (codetype_eqb ty CODES) eqn:TC.
      - assert (ty = CODES) as -> by (destruct ty; cbn in TC; congruence).
        destruct (codes_short Hty HM1) as [E7 M7]. fold root in E7.
        pose proof (lay_inv wl HW HL root RR HM1 (NZ - 1) ltac:(lia)) as [LI _].
        assert (HS : islong wl root (NZ - 1) = false).
        { unfold islong. apply Z.ltb_ge. rewrite (len_at_last wl HW HL HM1). lia. }
        destruct (LI HS) as [_ [_ ->]]. cbn [it_room]. rewrite E7.
        change 128 with (2 ^ 7). apply Z.pow_le_mono_r; lia.
      - apply room_enough; [exact UE|]. destruct ty; cbn in TC; congruence. }
    assert (HU2 : used wl root (NZ - 1) < 65536).
    { assert (it_room ty <= 852) by (destruct ty; cbn; unfold ENOUGH_LENS, ENOUGH_DISTS; lia). lia. }
    destruct (Z.eq_dec LEFT 0) as [HC0|HC0].
    -
      assert (HC : TM MAXL = 2 ^ MAXL) by (apply (proj1 LS2); exact HC0).
      unfold final_writes. rewrite (hf_NZ_complete wl root ty HW HL RR HM1 HK HC Hnf NE0). cbn [Z.eqb]. rewrite app_nil_r.
      replace (table + used wl root (NZ - 1) - table) with (used wl root (NZ - 1)) by lia.
      split; [lia|]. split; [lia|]. split; [|split].
      + intros i v Hin. eapply (trips_writes_range wl ll root ty table HW HL RR HM1 HK NZ); [lia | exact Hin].
      + intros i Hi. apply (coverage wl ll root ty table HW HL RR HM1 HK HC Hnf NE0). exact Hi.
      + intros i v Hin. apply (trips_shape wl ll root ty table Hll Ewl RR HM1 HK NS HU2). exact Hin.
    -
      assert (HLp : 0 < LEFT) by lia.
      destruct (Z.ltb_spec 0 LEFT); [|lia]. cbn [andb] in Hinc. apply Bool.orb_false_iff in Hinc as [TC HMx].
      apply Bool.negb_false_iff in HMx. apply Z.eqb_eq in HMx.
      destruct (incomplete_facts HLp HMx) as (Emin & W1 & NZ1 & R1 & _). fold root in R1.
      pose proof (here_shape wl ll root ty Hll Ewl RR HM1 HK NS HU2) as HS.
      unfold final_writes. rewrite NZ1 in *. change (1 - 1) with 0 in *.
      pose proof (lay_0 wl HW HL root RR HM1) as L0.
      assert (E0 : noff wl root 0 = 0 /\ curr wl root 0 = root /\ used wl root 0 = 2 ^ root).
      { unfold noff, curr, used. rewrite L0. repeat split; reflexivity. }
      destruct E0 as (En & Ec & Eu).
      pose proof (len_at_0 wl HW HL HM1) as EL. rewrite Emin in EL.
      assert (Ed : drop wl root 0 = 0).
      { unfold drop, islong. rewrite EL, R1. reflexivity. }
      assert (Ehf0 : hf 0 = 0) by reflexivity.
      assert (Ehf1 : hf 1 = 1).
      { unfold ItDefs.hf. cbn [Z.eqb]. change (1 - 1) with 0. rewrite (code_0 wl HW HL HM1), EL. reflexivity. }
      rewrite Ehf1. cbn [Z.eqb]. assert (P2 : 2 ^ root = 2) by (rewrite R1; reflexivity).
      rewrite ?Eu, ?En, ?EL, ?Ed, ?P2 in *.

      assert (ET : trips_writes wl ll root ty table 1 = fill_writes wl ll root ty table 0).
      { unfold trips_writes. change (Z.to_nat 1) with 1%nat. cbn [seq flat_map]. rewrite app_nil_r.
        change (Z.of_nat 0) with 0. unfold trip_writes, link_writes. rewrite NZ1. cbn [Z.add Z.ltb andb]. apply app_nil_r. }
      rewrite ET.
      assert (HF : forall i v, In (i, v) (fill_writes wl ll root ty table 0) <-> i = table /\ v = here wl ll root ty 0).
      { intros i v. rewrite (In_fill_writes wl ll root ty table HW HL RR HM1 HK 0 i v) by (rewrite EL, Ed, Ec, R1; lia).
        rewrite EL, Ed, Ec, En, Ehf0, R1. change (2 ^ (1 - (1 - 0))) with 1. change (2 ^ 0) with 1. change (0 / 1) with 0.
        split.
        - intros [-> [j [Hj ->]]]. split; [lia|reflexivity].
        - intros [-> ->]. split; [reflexivity|]. exists 0. lia. }
      replace (table + 2 - table) with 2 by lia.
      split; [lia|]. split; [lia|]. split; [|split].
      + intros i v Hin. apply in_app_iff in Hin as [Hin|[Hin|[]]].
        * apply HF in Hin as [-> _]. lia.
        * injection Hin; intros; subst. lia.
      + intros i Hi. rewrite map_app. apply in_app_iff.
        assert (i = table \/ i = table + 1) as [->| ->] by lia.
        * left. eapply in_map_fst. apply (proj2 (HF table (here wl ll root ty 0))). split; reflexivity.
        * right. left. cbn. lia.
      + intros i v Hin. apply in_app_iff in Hin as [Hin|[Hin|[]]].
        * apply HF in Hin as [-> ->]. rewrite Z.sub_diag.
          apply HS; [lia| |]; unfold islong; rewrite ?EL, ?R1; cbn; intros; lia.
        * injection Hin; intros; subst. right; right.
          rewrite code_op_pack, code_bits_pack, code_val_pack. cbn. repeat split; try reflexivity. exact R1.
  Qed.
End AbsProps.
