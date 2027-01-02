(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/OverlayExcess.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 1 tactic proof replaced by a replay proof (KReplay) that rebuilds the same proof term; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayHuff2.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayHuff3.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayHuff4.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayTF.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayTrees.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayBlock.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import OverlayDamage.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit Require KReplay.
Ltac2 kr_t_OverlayExcess () := "C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<OverlayIface4histI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK47Corelib7Numbers7BinNums1Z01C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess5TreeX3c1hI47Corelib4Init5Logic2eq00C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess2GsK47Corelib7Numbers7BinNums1Z02K47Corelib7Numbers7BinNums8positive03I47Corelib4Init5Logic3and00K47Corelib7Numbers7BinNums8positive01K47Corelib7Numbers7BinNums8positive02C56Stdlib6ZArith6BinInt1Z3addC56Stdlib6ZArith6BinInt1Z2ltC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess3levC56Stdlib6ZArith6BinInt1Z3mulC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z<OverlayIface3fibC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess9lev_rangeC47Corelib4Init5Logic8eq_ind_rK47Corelib4Init9Datatypes4list01I46Stdlib9micromega:ZMicromega;ZArithProof00I47Corelib4Init9Datatypes4list00K46Stdlib9micromega6VarMap1t03K46Stdlib9micromega6VarMap1t02K46Stdlib9micromega6VarMap1t01I46Stdlib9micromega6VarMap1t00K46Stdlib9micromega5Tauto8GFormula08I46Stdlib9micromega=RingMicromega7Formula00C46Stdlib9micromega5Tauto5eKindI47Corelib4Init9Datatypes4unit00K46Stdlib9micromega5Tauto4kind01K46Stdlib9micromega5Tauto8GFormula05K46Stdlib9micromega5Tauto8GFormula04K46Stdlib9micromega=RingMicromega7Formula01K46Stdlib9micromega7EnvRing5PExpr01K46Stdlib9micromega=RingMicromega3Op203K46Stdlib9micromega7EnvRing5PExpr02K47Corelib4Init9Datatypes4unit01K46Stdlib9micromega=RingMicromega3Op205K47Corelib4Init9Datatypes6option02C46Stdlib9micromega5Tauto8BFormulaC46Stdlib9micromega:ZMicromegaCZTautoChecker_soundK47Corelib4Init5Logic2eq01I47Corelib4Init9Datatypes4bool00K47Corelib4Init9Datatypes4bool01C46Stdlib9micromega:ZMicromega=ZTautoCheckerC46Stdlib9micromega6VarMap4findC47Corelib4Init9Datatypes4andbC56Stdlib6ZArith6BinInt1Z3lebC56Stdlib6ZArith6BinInt1Z3ltbC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess2szC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess7Gs_monoK46Stdlib9micromega5Tauto8GFormula03K46Stdlib9micromega7EnvRing5PExpr03C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess7Gs_stepC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess6lev_eqC47Corelib4Init5Logic6eq_indC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess5Gs_16C:9OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess5TreeX3HR1C47Corelib4Init5Logic5proj1C56Stdlib6ZArith6BinInt1Z3maxC56Stdlib6ZArith6BinInt1Z3subC47Corelib4Init5Logic5proj2C56Stdlib6ZArith6BinInt1Z;lt_ge_casesI47Corelib4Init5Logic2or00C47Corelib4Init5Logic6eq_symK47Corelib4Init9Datatypes4bool02C56Stdlib6ZArith6BinInt1Z6leb_gtC56Stdlib6ZArith6BinInt1Z8max_specC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess6ar_lowC47Corelib4Init9Datatypes?andb_true_introK47Corelib4Init5Logic3and01C56Stdlib6ZArith6BinInt1Z6leb_leC56Stdlib6ZArith6BinInt1Z6ltb_ltC56Stdlib6ZArith6BinInt1Z6eq_decI47Corelib4Init6Specif7sumbool00C47Corelib4Init5Logic3notK46Stdlib9micromega5Tauto8GFormula07K46Stdlib9micromega=RingMicromega3Op201I47Corelib4Init5Logic5False00K47Corelib4Init9Datatypes4list02K46Stdlib9micromega:ZMicromega;ZArithProof02K46Stdlib9micromega=RingMicromega5Psatz06K46Stdlib9micromega=RingMicromega5Psatz02K47Corelib4Init9Datatypes3nat02K47Corelib4Init9Datatypes3nat01K46Stdlib9micromega:ZMicromega;ZArithProof01K46Stdlib9micromega=RingMicromega5Psatz04K46Stdlib9micromega7EnvRing3Pol01K47Corelib7Numbers7BinNums1Z03K46Stdlib9micromega5Tauto8GFormula06K46Stdlib9micromega7EnvRing5PExpr04C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess5ar_X2C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess8sz_factsC56Stdlib6ZArith6BinInt1Z3powC56Stdlib6ZArith6BinInt1Z>pow_pos_nonnegI47Corelib4Init5Logic4True00C56Stdlib6ZArith6BinInt1Z:pow_nonnegC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess8slack540C99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess:ar_touchedC56Stdlib6ZArith6BinInt1Z6ltb_geC99OSSVerify6Proofs4zlib?compress_fuzzer3libIasan_ubsan_halts_any_exit1Z=OverlayExcess8ar_plainC46Stdlib4Bool4Bool<andb_false_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Lemma zsum_point : forall (x v : Z) lo n, lo <= x < lo + Z.of_nat n -> zsum (fun b => if b =? x then v else 0) lo n = v.
Proof.
  intros x v lo n Hx. rewrite (zsum_single (fun b => if b =? x then v else 0) lo n x); [rewrite Z.eqb_refl; reflexivity | exact Hx |].
  intros i Hi Ni. replace (i =? x) with false by (symmetry; apply Z.eqb_neq; exact Ni). reflexivity.
Qed.

Lemma zsum_point_out : forall (x v : Z) lo n, ~ (lo <= x < lo + Z.of_nat n) -> zsum (fun b => if b =? x then v else 0) lo n = 0.
Proof. intros x v lo n Hx. apply zsum_0. intros i Hi. replace (i =? x) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.

Definition sz (l : Z) : Z := 2 ^ (15 - l) - 1.

Lemma pow15_pos : forall l, l <= 15 -> 1 <= 2 ^ (15 - l).
Proof. intros. pose proof (Z.pow_pos_nonneg 2 (15 - l) ltac:(lia) ltac:(lia)). lia. Qed.

Lemma sz_facts : forall l, 1 <= l <= 14 -> 1 <= sz l /\ sz l = 2 * sz (l + 1) + 1 /\ 2 ^ (15 - l) = 2 * 2 ^ (15 - (l + 1)).
Proof.
  intros l Hl. unfold sz. replace (15 - l) with (Z.succ (15 - (l + 1))) by lia. rewrite Z.pow_succ_r by lia.
  pose proof (pow15_pos (l + 1) ltac:(lia)). lia.
Qed.

Lemma find_spec : forall fuel (a : hist) bits u,
  u <= bits -> bits - u < Z.of_nat fuel -> a u <> 0 -> (forall l, u < l <= bits -> a l = 0) ->
  rep_find fuel a bits = u.
Proof.
  induction fuel as [|fuel IH]; intros a bits u Hu Hf Au Z0; [lia|]. cbn [rep_find].
  destruct (Z.eqb_spec (a bits) 0) as [E|NE].
  - assert (u <> bits) by (intros ->; exact (Au E)). apply IH; [lia|lia|exact Au|intros; apply Z0; lia].
  - destruct (Z.eq_dec u bits) as [->|N]; [reflexivity|]. exfalso. apply NE. apply Z0. lia.
Qed.

Definition rstep (a : hist) (u : Z) : hist := rep_step 15 a u.

Lemma rstep_get : forall a u b, 1 <= u <= 14 ->
  rstep a u b = (if b =? 15 then (if u =? 14 then a 15 + 1 else a 15 - 1)
                 else if b =? u then a u - 1 else if b =? u + 1 then a (u + 1) + 2 else a b).
Proof.
  intros a u b Hu. unfold rstep, rep_step.
  destruct (Z.eqb_spec b 15) as [->|N15].
  - replace (15 =? u) with false by (symmetry; apply Z.eqb_neq; lia).
    destruct (Z.eqb_spec u 14) as [->|N14]; [change (15 =? 14 + 1) with true; cbn; lia|].
    replace (15 =? u + 1) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - destruct (Z.eqb_spec b u) as [->|Nu]; [reflexivity|].
    destruct (Z.eqb_spec b (u + 1)) as [->|Nu1]; [|reflexivity].
    replace (u + 1 =? 15) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Definition levels_ok (a : hist) : Prop := forall b, 0 <= a b /\ ((b < 1 \/ 15 < b) -> a b = 0).

Section Repair15.
Variable c1 : hist.
Variable nl : Z.
Variable K : Z.
Hypothesis C1OK : levels_ok c1.
Hypothesis C1T : zsum c1 1 15 = nl.
Hypothesis C1K : zsum (fun b => c1 b * 2 ^ (15 - b)) 1 15 = 2 ^ 15 + K.
Hypothesis C1C : K + 1 <= c1 15.
Hypothesis HK : 1 <= K.
Hypothesis Hnl : 2 <= nl <= 286.

Let C1N : forall b, 0 <= c1 b := fun b => proj1 (C1OK b).

Definition Rm (a : hist) (v : Z) : Z := zsum (fun l => a l * sz l) (v + 1) (Z.to_nat (14 - v)).
Definition Tc (v : Z) : Z := zsum (fun l => c1 l * sz l) (v + 1) (Z.to_nat (14 - v)).

Record RINV (t : Z) (a : hist) : Prop := {
  ri_ok : levels_ok a;
  ri_tot : zsum a 1 15 = nl;
  ri_kr : zsum (fun b => a b * 2 ^ (15 - b)) 1 15 = 2 ^ 15 + K - t;
  ri_kc : K + 1 - t <= a 15;
  ri_prof : exists v tau, 1 <= v <= 14 /\ 1 <= tau <= c1 v /\ 0 <= Rm a v <= 2 ^ (15 - v) - 2 /\
            (forall b, 1 <= b < v -> a b = c1 b) /\ a v = c1 v - tau /\
            t = Tc v + tau * sz v - Rm a v /\ 2 ^ (15 - v) + 1 <= nl }.

Lemma level_le_tot : forall (a : hist) b, levels_ok a -> zsum a 1 15 = nl -> 1 <= b <= 15 -> a b <= nl.
Proof.
  intros a b OK T Hb. rewrite <- T. apply (zsum_ge_point a 1 15 b); [intros j Hj; apply (proj1 (OK j)) | lia].
Qed.

Lemma kraft_split : forall (a : hist) u, (forall b, 0 <= a b) -> 0 <= u <= 14 -> (forall l, u < l <= 14 -> a l = 0) ->
  let Q := zsum (fun b => a b * 2 ^ (u - b)) 1 (Z.to_nat u) in
  0 <= Q /\ zsum (fun b => a b * 2 ^ (15 - b)) 1 15 = Q * 2 ^ (15 - u) + a 15.
Proof.
  intros a u B Hu Z0 Q. split.
  { apply zsum_nonneg. intros b Hb. pose proof (B b). pose proof (Z.pow_nonneg 2 (u - b)). nia. }
  replace 15%nat with (Z.to_nat u + (Z.to_nat (14 - u) + 1))%nat at 1 by lia.
  rewrite zsum_split, zsum_split. change (zsum (fun b : Z => a b * 2 ^ (15 - b)) (1 + Z.of_nat (Z.to_nat u) + Z.of_nat (Z.to_nat (14 - u))) 1)
    with (0 + a (1 + Z.of_nat (Z.to_nat u) + Z.of_nat (Z.to_nat (14 - u)) + Z.of_nat 0) * 2 ^ (15 - (1 + Z.of_nat (Z.to_nat u) + Z.of_nat (Z.to_nat (14 - u)) + Z.of_nat 0))).
  rewrite (zsum_0 _ (1 + Z.of_nat (Z.to_nat u)) (Z.to_nat (14 - u))) by (intros l Hl; rewrite Z0 by lia; lia).
  replace (1 + Z.of_nat (Z.to_nat u) + Z.of_nat (Z.to_nat (14 - u)) + Z.of_nat 0) with 15 by lia.
  rewrite Z.sub_diag, Z.pow_0_r.
  enough (E : zsum (fun b => a b * 2 ^ (15 - b)) 1 (Z.to_nat u) = zsum (fun b => 2 ^ (15 - u) * (a b * 2 ^ (u - b))) 1 (Z.to_nat u)) by (rewrite zsum_scale in E; lia).
  apply zsum_ext. intros b Hb. replace (15 - b) with ((15 - u) + (u - b)) by lia. rewrite Z.pow_add_r by lia. lia.
Qed.

Lemma max_level : forall (a : hist) u, (forall b, 0 <= a b) -> (exists b, 1 <= b <= u /\ 1 <= a b) ->
  exists u', 1 <= u' <= u /\ 1 <= a u' /\ forall l, u' < l <= u -> a l = 0.
Proof.
  intros a u B. remember (Z.to_nat u) as n eqn:En. revert u En. induction n as [|n IH]; intros u En (b & Hb & Ab); [lia|].
  destruct (Z.le_gt_cases 1 (a u)).
  - exists u. split; [lia|]. split; [assumption|]. intros; lia.
  - destruct (IH (u - 1) ltac:(lia)) as (u' & H1 & H2 & H3).
    + exists b. split; [|exact Ab]. destruct (Z.eq_dec b u) as [->|]; lia.
    + exists u'. split; [lia|]. split; [exact H2|]. intros l Hl. destruct (Z.eq_dec l u) as [->|]; [pose proof (B u); lia|apply H3; lia].
Qed.

Lemma deepest_level : forall (a : hist) t u,
  levels_ok a -> zsum a 1 15 = nl -> zsum (fun b => a b * 2 ^ (15 - b)) 1 15 = 2 ^ 15 + K - t ->
  K + 1 - t <= a 15 -> 0 <= t < K -> 0 <= u <= 14 -> (forall l, u < l <= 14 -> a l = 0) ->
  exists u', 1 <= u' <= u /\ 1 <= a u' /\ (forall l, u' < l <= 14 -> a l = 0) /\ 2 ^ (15 - u') + 1 <= nl.
Proof.
  intros a t u OK T KR KC Ht Hu Z0.
  assert (B0 : forall b, 0 <= a b) by (intros b; apply (proj1 (OK b))).
  pose proof (level_le_tot a 15 OK T ltac:(lia)) as A15.
  destruct (max_level a u B0) as (u' & H1 & H2 & H3).
  { destruct (Z.lt_ge_cases 0 (zsum (fun b => zind (1 <=? a b)) 1 (Z.to_nat u))) as [POS|ZE].
    - destruct (zsum_pos_has (fun b => 1 <=? a b) 1 (Z.to_nat u) POS) as (b & Hb & Pb & _).
      apply Z.leb_le in Pb. exists b. split; [lia|exact Pb].
    - exfalso. pose proof (kraft_split a 0 B0 ltac:(lia)) as KS. cbv zeta in KS.
      destruct KS as [_ E].
      { intros l Hl. destruct (Z.le_gt_cases l u); [|apply Z0; lia].
        pose proof (zsum_nonneg (fun b => zind (1 <=? a b)) 1 (Z.to_nat u) ltac:(intros; apply (proj1 (zind_le1 _)))).
        destruct (Z.le_gt_cases 1 (a l)); [|pose proof (B0 l); lia].
        pose proof (zsum_ind_ge1 (fun b => 1 <=? a b) 1 (Z.to_nat u) l ltac:(lia) ltac:(apply Z.leb_le; assumption)). lia. }
      rewrite KR in E. change (Z.to_nat 0) with 0%nat in E. cbn [zsum] in E. change (2 ^ (15 - 0)) with 32768 in E. change (2 ^ 15) with 32768 in E. lia. }
  exists u'. split; [exact H1|]. split; [exact H2|]. split.
  { intros l Hl. destruct (Z.le_gt_cases l u); [apply H3; lia|apply Z0; lia]. }
  pose proof (kraft_split a u' B0 ltac:(lia)) as KS. cbv zeta in KS. destruct KS as [QN E].
  { intros l Hl. destruct (Z.le_gt_cases l u); [apply H3; lia|apply Z0; lia]. }
  rewrite KR in E.
  set (Q := zsum (fun b => a b * 2 ^ (u' - b)) 1 (Z.to_nat u')) in *.
  assert (P : 2 ^ 15 = 2 ^ u' * 2 ^ (15 - u')) by (rewrite <- Z.pow_add_r by lia; f_equal; lia).
  pose proof (pow15_pos u' ltac:(lia)) as PP.
  assert (D : (2 ^ u' - Q) * 2 ^ (15 - u') = a 15 - (K - t)) by lia.
  assert (1 <= 2 ^ u' - Q) by nia.
  clearbody Q. nia.
Qed.

Lemma rstep_wsum : forall a u (wgt : Z -> Z) lo n, 1 <= u <= 14 -> 1 <= lo ->
  zsum (fun b => rstep a u b * wgt b) lo n =
  zsum (fun b => a b * wgt b) lo n
  + (if (lo <=? 15) && (15 <? lo + Z.of_nat n) then (if u =? 14 then wgt 15 else - wgt 15) else 0)
  + (if (lo <=? u) && (u <? lo + Z.of_nat n) then - wgt u else 0)
  + (if (lo <=? u + 1) && (u + 1 <? lo + Z.of_nat n) && negb (u =? 14) then 2 * wgt (u + 1) else 0).
Proof.
  intros a u wgt lo n Hu Hlo.
  transitivity (zsum (fun b => a b * wgt b + ((if b =? 15 then (if u =? 14 then wgt 15 else - wgt 15) else 0) + (if b =? u then - wgt u else 0)
                        + (if b =? u + 1 then (if negb (u =? 14) then 2 * wgt (u + 1) else 0) else 0))) lo n).
  { apply zsum_ext. intros b Hb. rewrite rstep_get by assumption.
    destruct (Z.eqb_spec b 15) as [->|N15].
    - replace (15 =? u) with false by (symmetry; apply Z.eqb_neq; lia).
      destruct (Z.eqb_spec u 14) as [->|NU]; [change (15 =? 14 + 1) with true; cbn [negb]; lia|].
      replace (15 =? u + 1) with false by (symmetry; apply Z.eqb_neq; lia). lia.
    - destruct (Z.eqb_spec b u) as [->|NU]; [replace (u =? u + 1) with false by (symmetry; apply Z.eqb_neq; lia); lia|].
      destruct (Z.eqb_spec b (u + 1)) as [->|NU1]; [|lia].
      destruct (Z.eqb_spec u 14) as [->|N14]; [exfalso; lia|]. cbn [negb]. lia. }
  rewrite !zsum_add.
  assert (PT : forall x v, zsum (fun b => if b =? x then v else 0) lo n = if (lo <=? x) && (x <? lo + Z.of_nat n) then v else 0).
  { intros x v. destruct (Z.leb_spec lo x); destruct (Z.ltb_spec x (lo + Z.of_nat n)); cbn [andb];
      first [apply zsum_point; lia | apply zsum_point_out; lia]. }
  rewrite !PT. destruct (u =? 14); cbn [negb]; rewrite ?Bool.andb_true_r, ?Bool.andb_false_r;
    destruct ((lo <=? u + 1) && (u + 1 <? lo + Z.of_nat n)); lia.
Qed.

Lemma rstep_ok : forall a u, levels_ok a -> 1 <= u <= 14 -> 1 <= a u -> (u = 14 \/ 1 <= a 15) ->
  zsum a 1 15 = nl ->
  levels_ok (rstep a u) /\ zsum (rstep a u) 1 15 = nl /\
  zsum (fun b => rstep a u b * 2 ^ (15 - b)) 1 15 = zsum (fun b => a b * 2 ^ (15 - b)) 1 15 - 1.
Proof.
  intros a u OK Hu Au A15 T.
  assert (B : forall b, 0 <= a b) by (intros b; apply (proj1 (OK b))).
  assert (NN : forall b, 0 <= rstep a u b).
  { intros b. rewrite rstep_get by assumption. pose proof (B b). pose proof (B 15). pose proof (B (u + 1)). pose proof (B u).
    destruct (b =? 15); [destruct (Z.eqb_spec u 14); lia|]. destruct (b =? u); [lia|]. destruct (b =? u + 1); lia. }
  assert (T' : zsum (rstep a u) 1 15 = nl).
  { pose proof (rstep_wsum a u (fun _ => 1) 1 15 Hu ltac:(lia)) as W.
    rewrite (zsum_ext (fun b => rstep a u b * 1) (rstep a u)) in W by (intros; lia).
    rewrite (zsum_ext (fun b => a b * 1) a) in W by (intros; lia).
    rewrite W, T. change (Z.of_nat 15) with 15.
    replace ((1 <=? 15) && (15 <? 1 + 15)) with true by reflexivity.
    replace ((1 <=? u) && (u <? 1 + 15)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    destruct (Z.eqb_spec u 14) as [->|NU]; cbn [negb]; [rewrite Bool.andb_false_r; lia|].
    replace ((1 <=? u + 1) && (u + 1 <? 1 + 15) && true) with true by (symmetry; rewrite Bool.andb_true_r; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    lia. }
  split; [|split; [exact T'|]].
  - intros b. split; [apply NN|]. intros Hb. rewrite rstep_get by assumption. pose proof (proj2 (OK b) Hb).
    destruct (Z.eqb_spec b 15); [lia|]. destruct (Z.eqb_spec b u); [lia|]. destruct (Z.eqb_spec b (u + 1)); lia.
  - rewrite (rstep_wsum a u (fun b => 2 ^ (15 - b)) 1 15 Hu ltac:(lia)). change (Z.of_nat 15) with 15.
    replace ((1 <=? 15) && (15 <? 1 + 15)) with true by reflexivity.
    replace ((1 <=? u) && (u <? 1 + 15)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    change (2 ^ (15 - 15)) with 1.
    destruct (Z.eqb_spec u 14) as [->|NU]; cbn [negb]; [rewrite Bool.andb_false_r; change (2 ^ (15 - 14)) with 2; lia|].
    replace ((1 <=? u + 1) && (u + 1 <? 1 + 15) && true) with true by (symmetry; rewrite Bool.andb_true_r; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    pose proof (sz_facts u ltac:(lia)) as (_ & _ & P). lia.
Qed.

Lemma Rm_nonneg : forall a v, (forall b, 0 <= a b) -> 1 <= v <= 14 -> 0 <= Rm a v.
Proof. intros a v B Hv. unfold Rm. apply zsum_nonneg. intros l Hl. pose proof (B l). pose proof (sz_facts l ltac:(lia)). nia. Qed.

Lemma Rm_zero : forall a v, (forall b, 0 <= a b) -> 1 <= v <= 14 -> Rm a v = 0 -> forall l, v < l <= 14 -> a l = 0.
Proof.
  intros a v B Hv R l Hl. unfold Rm in R.
  pose proof (zsum_ge_point (fun l => a l * sz l) (v + 1) (Z.to_nat (14 - v)) l
                ltac:(intros j Hj; pose proof (B j); pose proof (sz_facts j ltac:(lia)); nia) ltac:(lia)) as X.
  cbv beta in X. pose proof (B l). pose proof (sz_facts l ltac:(lia)). nia.
Qed.

Lemma Rm_of_zero : forall a v, 1 <= v <= 14 -> (forall l, v < l <= 14 -> a l = 0) -> Rm a v = 0.
Proof. intros a v Hv Z0. unfold Rm. apply zsum_0. intros l Hl. rewrite Z0 by lia. lia. Qed.

Lemma Rm_inner : forall a u v, 1 <= u <= 14 -> 1 <= v < u -> Rm (rstep a u) v = Rm a v - 1.
Proof.
  intros a u v Hu Hv. unfold Rm. rewrite (rstep_wsum a u sz (v + 1) (Z.to_nat (14 - v)) Hu ltac:(lia)).
  replace ((v + 1 <=? 15) && (15 <? v + 1 + Z.of_nat (Z.to_nat (14 - v)))) with false
    by (symmetry; rewrite Bool.andb_false_iff; right; apply Z.ltb_ge; lia).
  replace ((v + 1 <=? u) && (u <? v + 1 + Z.of_nat (Z.to_nat (14 - v)))) with true
    by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
  destruct (Z.eqb_spec u 14) as [->|NU]; cbn [negb].
  - rewrite Bool.andb_false_r. unfold sz. change (2 ^ (15 - 14)) with 2. lia.
  - replace ((v + 1 <=? u + 1) && (u + 1 <? v + 1 + Z.of_nat (Z.to_nat (14 - v))) && true) with true
      by (symmetry; rewrite Bool.andb_true_r; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    pose proof (sz_facts u ltac:(lia)) as (_ & E & _). lia.
Qed.

Lemma Rm_touch : forall a u, 1 <= u <= 14 -> (forall l, u < l <= 14 -> a l = 0) -> Rm (rstep a u) u = sz u - 1.
Proof.
  intros a u Hu Z0. unfold Rm. rewrite (rstep_wsum a u sz (u + 1) (Z.to_nat (14 - u)) Hu ltac:(lia)).
  fold (Rm a u). rewrite (Rm_of_zero a u) by (lia || exact Z0).
  replace ((u + 1 <=? 15) && (15 <? u + 1 + Z.of_nat (Z.to_nat (14 - u)))) with false
    by (symmetry; rewrite Bool.andb_false_iff; right; apply Z.ltb_ge; lia).
  replace ((u + 1 <=? u) && (u <? u + 1 + Z.of_nat (Z.to_nat (14 - u)))) with false
    by (symmetry; rewrite Bool.andb_false_iff; left; apply Z.leb_gt; lia).
  destruct (Z.eqb_spec u 14) as [->|NU]; cbn [negb].
  - rewrite Bool.andb_false_r. unfold sz. change (2 ^ (15 - 14)) with 2. lia.
  - replace ((u + 1 <=? u + 1) && (u + 1 <? u + 1 + Z.of_nat (Z.to_nat (14 - u))) && true) with true
      by (symmetry; rewrite Bool.andb_true_r; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
    pose proof (sz_facts u ltac:(lia)) as (_ & E & _). lia.
Qed.

Lemma Tc_split : forall u v, 1 <= u -> u < v <= 14 -> (forall l, u < l < v -> c1 l = 0) -> Tc u = c1 v * sz v + Tc v.
Proof.
  intros u v Hu Hv Z0. unfold Tc.
  replace (Z.to_nat (14 - u)) with (Z.to_nat (v - 1 - u) + S (Z.to_nat (14 - v)))%nat by lia.
  rewrite zsum_split, zsum_shift.
  rewrite (zsum_0 _ (u + 1) (Z.to_nat (v - 1 - u))) by (intros l Hl; rewrite Z0 by lia; lia).
  replace (u + 1 + Z.of_nat (Z.to_nat (v - 1 - u))) with v by lia. lia.
Qed.

Lemma Tc_14_zero : forall u, 1 <= u <= 14 -> (forall l, u < l <= 14 -> c1 l = 0) -> Tc u = 0.
Proof. intros u Hu Z0. unfold Tc. apply zsum_0. intros l Hl. rewrite Z0 by lia. lia. Qed.

Lemma Tc_nonneg : forall v, 1 <= v <= 14 -> 0 <= Tc v.
Proof. intros v Hv. unfold Tc. apply zsum_nonneg. intros l Hl. pose proof (C1N l). pose proof (sz_facts l ltac:(lia)). nia. Qed.

Definition rnext (a : hist) : hist := rstep a (rep_find (Z.to_nat 15) a (15 - 1)).

Lemma rinv_step : forall t a, RINV t a -> t < K -> RINV (t + 1) (rnext a).
Proof.
  intros t a [OK T KR KC (v & tau & Hv & Ht & HR & LOW & AV & ET & NB)] TK. unfold rnext. change (15 - 1) with 14.
  assert (B0 : forall b, 0 <= a b) by (intros b; apply (proj1 (OK b))).
  assert (T0 : 0 <= t).
  { pose proof (Rm_nonneg a v B0 ltac:(lia)). pose proof (Tc_nonneg v ltac:(lia)). pose proof (pow15_pos v ltac:(lia)). unfold sz in *. nia. }
  assert (A15 : 1 <= a 15) by lia.
  destruct (Z.lt_ge_cases 0 (Rm a v)) as [RP|RZ].
  -
    assert (EX : exists b, 1 <= b <= 14 /\ 1 <= a b /\ v < b).
    { unfold Rm in RP.
      destruct (Z.lt_ge_cases 0 (zsum (fun l => zind (1 <=? a l)) (v + 1) (Z.to_nat (14 - v)))) as [P|Z0].
      - destruct (zsum_pos_has (fun l => 1 <=? a l) (v + 1) (Z.to_nat (14 - v)) P) as (b & Hb & Pb & _).
        apply Z.leb_le in Pb. exists b. lia.
      - exfalso. rewrite (zsum_0 _ (v + 1)) in RP; [lia|].
        intros l Hl. pose proof (zsum_nonneg (fun l => zind (1 <=? a l)) (v + 1) (Z.to_nat (14 - v)) ltac:(intros; apply (proj1 (zind_le1 _)))).
        destruct (Z.le_gt_cases 1 (a l)); [|pose proof (B0 l); replace (a l) with 0 by lia; lia].
        pose proof (zsum_ind_ge1 (fun l => 1 <=? a l) (v + 1) (Z.to_nat (14 - v)) l Hl ltac:(apply Z.leb_le; assumption)). lia. }
    destruct EX as (b & Hb & Ab & Vb).
    destruct (max_level a 14 B0 ltac:(exists b; split; [lia|exact Ab])) as (u & U1 & U2 & U3).
    assert (Vu : v < u) by (destruct (Z.lt_ge_cases v u); [assumption|]; exfalso; pose proof (U3 b ltac:(lia)); lia).
    rewrite (find_spec (Z.to_nat 15) a 14 u) by (first [lia | intros; apply U3; lia]).
    destruct (rstep_ok a u OK ltac:(lia) U2 ltac:(lia) T) as (OK' & T' & KR').
    constructor; [exact OK'|exact T'|rewrite KR', KR; lia| |].
    + rewrite rstep_get by lia. destruct (Z.eqb_spec u 14); change (15 =? 15) with true; cbv iota; lia.
    + exists v, tau. rewrite (Rm_inner a u v ltac:(lia) ltac:(lia)).
      split; [lia|]. split; [lia|]. split; [lia|]. split.
      { intros b' Hb'. rewrite rstep_get by lia.
        destruct (Z.eqb_spec b' 15); [lia|]. destruct (Z.eqb_spec b' u); [lia|]. destruct (Z.eqb_spec b' (u + 1)); [lia|]. apply LOW. lia. }
      split; [|split; [lia|exact NB]].
      rewrite rstep_get by lia.
      destruct (Z.eqb_spec v 15); [lia|]. destruct (Z.eqb_spec v u); [lia|]. destruct (Z.eqb_spec v (u + 1)); [lia|]. exact AV.
  -
    assert (RZ0 : Rm a v = 0) by (pose proof (Rm_nonneg a v B0 ltac:(lia)); lia).
    pose proof (Rm_zero a v B0 ltac:(lia) RZ0) as EMP.
    destruct (deepest_level a t v OK T KR KC ltac:(lia) ltac:(lia) EMP) as (u & U1 & U2 & U3 & U4).
    rewrite (find_spec (Z.to_nat 15) a 14 u) by (first [lia | intros; apply U3; lia]).
    destruct (rstep_ok a u OK ltac:(lia) U2 ltac:(lia) T) as (OK' & T' & KR').
    constructor; [exact OK'|exact T'|rewrite KR', KR; lia| |].
    + rewrite rstep_get by lia. destruct (Z.eqb_spec u 14); change (15 =? 15) with true; cbv iota; lia.
    + pose proof (Rm_touch a u ltac:(lia) U3) as RT.
      destruct (Z.eq_dec u v) as [->|NE].
      * exists v, (tau + 1). rewrite RT. pose proof (sz_facts v ltac:(lia)) as (S1 & S2 & S3).
        split; [lia|]. split; [lia|]. split; [unfold sz; lia|]. split.
        { intros b' Hb'. rewrite rstep_get by lia.
          destruct (Z.eqb_spec b' 15); [lia|]. destruct (Z.eqb_spec b' v); [lia|]. destruct (Z.eqb_spec b' (v + 1)); [lia|]. apply LOW. lia. }
        split; [|split; [unfold sz in *; lia|exact NB]].
        rewrite rstep_get by lia. destruct (Z.eqb_spec v 15); [lia|]. rewrite Z.eqb_refl. lia.
      * assert (Uv : u < v) by lia.
        assert (AV0 : a v = 0) by (apply U3; lia).
        exists u, 1. rewrite RT. pose proof (sz_facts u ltac:(lia)) as (S1 & S2 & S3).
        split; [lia|]. split; [rewrite <- (LOW u) by lia; lia|]. split; [unfold sz; lia|]. split.
        { intros b' Hb'. rewrite rstep_get by lia.
          destruct (Z.eqb_spec b' 15); [lia|]. destruct (Z.eqb_spec b' u); [lia|]. destruct (Z.eqb_spec b' (u + 1)); [lia|]. apply LOW. lia. }
        split.
        { rewrite rstep_get by lia. destruct (Z.eqb_spec u 15); [lia|]. rewrite Z.eqb_refl. rewrite (LOW u) by lia. lia. }
        split; [|exact U4].
        rewrite (Tc_split u v) by (first [lia | intros l Hl; rewrite <- (LOW l) by lia; apply U3; lia]).
        unfold sz in *. lia.
Qed.

Lemma rinv_first : RINV 1 (rnext c1).
Proof.
  unfold rnext. change (15 - 1) with 14.
  assert (KR : zsum (fun b => c1 b * 2 ^ (15 - b)) 1 15 = 2 ^ 15 + K - 0) by (rewrite C1K; lia).
  assert (KC : K + 1 - 0 <= c1 15) by lia.
  destruct (deepest_level c1 0 14 C1OK C1T KR KC ltac:(lia) ltac:(lia) ltac:(intros; lia)) as (u & U1 & U2 & U3 & U4).
  rewrite (find_spec (Z.to_nat 15) c1 14 u) by (first [lia | intros; apply U3; lia]).
  destruct (rstep_ok c1 u C1OK ltac:(lia) U2 ltac:(lia) C1T) as (OK' & T' & KR').
  constructor; [exact OK'|exact T'|rewrite KR', C1K; lia| |].
  - rewrite rstep_get by lia. destruct (Z.eqb_spec u 14); change (15 =? 15) with true; cbv iota; lia.
  - exists u, 1. rewrite (Rm_touch c1 u ltac:(lia) U3). pose proof (sz_facts u ltac:(lia)) as (S1 & S2 & S3).
    split; [lia|]. split; [lia|]. split; [unfold sz; lia|]. split.
    { intros b' Hb'. rewrite rstep_get by lia.
      destruct (Z.eqb_spec b' 15); [lia|]. destruct (Z.eqb_spec b' u); [lia|]. destruct (Z.eqb_spec b' (u + 1)); [lia|]. reflexivity. }
    split.
    { rewrite rstep_get by lia. destruct (Z.eqb_spec u 15); [lia|]. rewrite Z.eqb_refl. lia. }
    split; [|exact U4].
    rewrite (Tc_14_zero u) by (first [lia | intros l Hl; apply U3; lia]). unfold sz in *. lia.
Qed.

Lemma rep_iter_rnext : forall n a, rep_iter (S n) 15 a = rep_iter n 15 (rnext a).
Proof. reflexivity. Qed.

Lemma rinv_iter : forall n t a, RINV t a -> t + Z.of_nat n <= K -> RINV (t + Z.of_nat n) (rep_iter n 15 a).
Proof.
  induction n as [|n IH]; intros t a R Hn; [rewrite Z.add_0_r; exact R|].
  rewrite rep_iter_rnext. replace (t + Z.of_nat (S n)) with (t + 1 + Z.of_nat n) by lia. apply IH; [|lia]. apply rinv_step; [exact R|lia].
Qed.

Theorem repair_profile :
  let a2 := repair 15 c1 in
  levels_ok a2 /\ zsum a2 1 15 = nl /\ zsum (fun b => a2 b * 2 ^ (15 - b)) 1 15 = 2 ^ 15 /\
  exists v tau, 1 <= v <= 14 /\ 1 <= tau <= c1 v /\ 2 ^ (15 - v) + 1 <= nl /\
    (forall b, 1 <= b < v -> a2 b = c1 b) /\ a2 v = c1 v - tau /\
    Tc v + (tau - 1) * sz v <= K - 1.
Proof.
  cbv zeta.
  assert (EK : kraftZ 15 c1 - 2 ^ 15 = K) by (unfold kraftZ; change (Z.to_nat 15) with 15%nat; rewrite C1K; lia).
  unfold repair. rewrite EK. replace (Z.to_nat K) with (S (Z.to_nat (K - 1))) by lia. rewrite rep_iter_rnext.
  pose proof (rinv_iter (Z.to_nat (K - 1)) 1 _ rinv_first ltac:(lia)) as R.
  replace (1 + Z.of_nat (Z.to_nat (K - 1))) with K in R by lia.
  destruct R as [OK T KR KC (v & tau & Hv & Ht & HR & LOW & AV & ET & NB)].
  split; [exact OK|]. split; [exact T|]. split; [rewrite KR; lia|]. exists v, tau.
  split; [exact Hv|]. split; [exact Ht|]. split; [exact NB|]. split; [exact LOW|]. split; [exact AV|].
  unfold sz in *. lia.
Qed.
End Repair15.

Definition Gs (a : hist) (Lv : Z) : Z := zsum a Lv (Z.to_nat (16 - Lv)).
Definition lev (a : hist) (i : Z) : Z := zsum (fun Lv => zind (i <? Gs a Lv)) 1 15.

Lemma Gs_step : forall a Lv, Lv <= 15 -> Gs a Lv = a Lv + Gs a (Lv + 1).
Proof.
  intros a Lv HL. unfold Gs. replace (Z.to_nat (16 - Lv)) with (S (Z.to_nat (16 - (Lv + 1)))) by lia.
  rewrite zsum_shift. reflexivity.
Qed.
Lemma Gs_16 : forall a, Gs a 16 = 0.
Proof. reflexivity. Qed.
Lemma Gs_mono : forall a Lv Lv', (forall b, 0 <= a b) -> Lv <= Lv' <= 16 -> Gs a Lv' <= Gs a Lv.
Proof.
  intros a Lv Lv' B H. remember (Z.to_nat (Lv' - Lv)) as n eqn:En. revert Lv H En. induction n as [|n IH]; intros Lv H En; [replace Lv with Lv' by lia; lia|].
  rewrite (Gs_step a Lv) by lia. pose proof (B Lv). specialize (IH (Lv + 1) ltac:(lia) ltac:(lia)). lia.
Qed.
Lemma Gs_nonneg : forall a Lv, (forall b, 0 <= a b) -> 0 <= Gs a Lv.
Proof. intros a Lv B. unfold Gs. apply zsum_nonneg. intros; apply B. Qed.
Lemma Gs_1 : forall a, Gs a 1 = zsum a 1 15.
Proof. reflexivity. Qed.

Lemma lev_eq : forall a i b, (forall b, 0 <= a b) -> 1 <= b <= 15 -> Gs a (b + 1) <= i < Gs a b -> lev a i = b.
Proof.
  intros a i b B Hb Hi. unfold lev.
  replace 15%nat with (Z.to_nat (b - 1) + S (Z.to_nat (15 - b)))%nat by lia. rewrite zsum_split, zsum_shift.
  rewrite (zsum_ext _ (fun _ => 1) 1 (Z.to_nat (b - 1))), zsum_const1.
  2:{ intros Lv HL. pose proof (Gs_mono a Lv b B ltac:(lia)). replace (i <? Gs a Lv) with true by (symmetry; apply Z.ltb_lt; lia). reflexivity. }
  replace (1 + Z.of_nat (Z.to_nat (b - 1))) with b by lia.
  replace (i <? Gs a b) with true by (symmetry; apply Z.ltb_lt; lia). cbn [zind].
  rewrite (zsum_0 _ (b + 1)); [lia|].
  intros Lv HL. pose proof (Gs_mono a (b + 1) Lv B ltac:(lia)). replace (i <? Gs a Lv) with false by (symmetry; apply Z.ltb_ge; lia). reflexivity.
Qed.

Lemma lev_range : forall a i, (forall b, 0 <= a b) -> 0 <= i < Gs a 1 -> 1 <= lev a i <= 15 /\ Gs a (lev a i + 1) <= i < Gs a (lev a i).
Proof.
  intros a i B Hi.
  assert (EX : exists b, 1 <= b <= 15 /\ Gs a (b + 1) <= i < Gs a b).
  { assert (GEN : forall n b, Z.of_nat n = b - 1 -> 1 <= b <= 15 -> Gs a (b + 1) <= i -> exists b', 1 <= b' <= b /\ Gs a (b' + 1) <= i < Gs a b').
    { induction n as [|n IH]; intros b En Hb Hle.
      - exists b. assert (b = 1) by lia. subst b. split; [lia|]. lia.
      - destruct (Z.lt_ge_cases i (Gs a b)); [exists b; split; [lia|lia]|].
        destruct (IH (b - 1) ltac:(lia) ltac:(lia) ltac:(replace (b - 1 + 1) with b by lia; lia)) as (b' & H1 & H2). exists b'. split; [lia|exact H2]. }
    destruct (GEN 14%nat 15 eq_refl ltac:(lia) ltac:(rewrite Gs_16; lia)) as (b' & H1 & H2). exists b'. split; [lia|exact H2]. }
  destruct EX as (b & Hb & Hib). rewrite (lev_eq a i b B Hb Hib). split; [exact Hb|exact Hib].
Qed.

Lemma Gs_cnt : forall (L : list Z) (v : Z -> Z) Lv, (forall i, In i L -> 1 <= v i <= 15) -> 1 <= Lv <= 16 ->
  Gs (fun b => cnt (fun i => v i =? b) L) Lv = cnt (fun i => Lv <=? v i) L.
Proof.
  intros L v Lv Hv HL. unfold Gs, cnt. rewrite <- lsum_zsum_swap. apply lsum_ext. intros i Hi. pose proof (Hv i Hi).
  destruct (Z.leb_spec Lv (v i)).
  - rewrite (zsum_single (fun b => zind (v i =? b)) Lv (Z.to_nat (16 - Lv)) (v i)); [rewrite Z.eqb_refl; reflexivity | lia |].
    intros b Hb Nb. replace (v i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - cbn [zind]. apply zsum_0. intros b Hb. replace (v i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

Lemma cnt_eq_one : forall (L : list Z) i, NoDup L -> In i L -> cnt (fun k => k =? i) L = 1.
Proof.
  intros L i ND Hi. unfold cnt. induction L as [|x L IH]; [destruct Hi|]. inversion ND; subst. cbn [lsum].
  destruct Hi as [->|Hi].
  - rewrite Z.eqb_refl. cbn [zind]. enough (lsum (fun k => zind (k =? i)) L = 0) by lia.
    etransitivity; [apply lsum_ext | apply lsum_zero]. intros k Hk. replace (k =? i) with false by (symmetry; apply Z.eqb_neq; intros ->; tauto). reflexivity.
  - replace (x =? i) with false by (symmetry; apply Z.eqb_neq; intros ->; tauto). cbn [zind]. rewrite IH by assumption. reflexivity.
Qed.

Lemma cnt_at : forall (P : Z -> bool) (L : list Z) i, NoDup L -> In i L ->
  cnt P L = cnt (fun k => P k && negb (k =? i)) L + zind (P i).
Proof.
  intros P L i ND Hi. rewrite (cnt_split P (fun k => negb (k =? i)) L). f_equal.
  rewrite (cnt_ext (fun k => P k && negb (negb (k =? i))) (fun k => P i && (k =? i)) L).
  2:{ intros k Hk. destruct (Z.eqb_spec k i) as [->|N]; cbn [negb]; [destruct (P i); reflexivity | rewrite !Bool.andb_false_r; reflexivity]. }
  destruct (P i); cbn [zind andb]; [apply cnt_eq_one; assumption|].
  unfold cnt. etransitivity; [apply lsum_ext; intros; reflexivity | apply lsum_zero].
Qed.

Section Ranks.
Variable L : list Z.
Variable w : Z -> Z.
Variable lam : Z -> Z.
Hypothesis ND : NoDup L.

Hypothesis LR : forall i j, In i L -> In j L -> w j < w i -> lam i <= lam j.

Definition before (j i : Z) : bool :=
  (w j <? w i) || ((w j =? w i) && ((lam i <? lam j) || ((lam j =? lam i) && (j <? i)))).
Definition rank (i : Z) : Z := cnt (fun j => before j i) L.
Definition nR : Z := Z.of_nat (length L).

Lemma before_irrefl : forall i, before i i = false.
Proof. intros i. unfold before. rewrite Z.ltb_irrefl, Z.eqb_refl, Z.ltb_irrefl, Z.eqb_refl, Z.ltb_irrefl. reflexivity. Qed.

Lemma before_trans : forall i j k, before i j = true -> before j k = true -> before i k = true.
Proof.
  intros i j k A B. unfold before in *.
  repeat match goal with
  | H : (_ || _) = true |- _ => apply Bool.orb_true_iff in H; destruct H as [H|H]
  | H : (_ && _) = true |- _ => apply Bool.andb_true_iff in H; destruct H as [H ?]
  | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
  | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H
  end;
  apply Bool.orb_true_iff;
  first [ left; apply Z.ltb_lt; lia
        | right; apply Bool.andb_true_iff; split; [apply Z.eqb_eq; lia|]; apply Bool.orb_true_iff;
          first [ left; apply Z.ltb_lt; lia | right; apply Bool.andb_true_iff; split; [apply Z.eqb_eq; lia | apply Z.ltb_lt; lia] ] ].
Qed.

Lemma before_total : forall i j, i <> j -> before i j = true \/ before j i = true.
Proof.
  intros i j N. unfold before.
  destruct (Z.lt_total (w i) (w j)) as [A|[A|A]].
  - left. apply Bool.orb_true_iff. left. apply Z.ltb_lt. exact A.
  - destruct (Z.lt_total (lam i) (lam j)) as [B|[B|B]].
    + right. apply Bool.orb_true_iff. right. apply Bool.andb_true_iff. split; [apply Z.eqb_eq; lia|]. apply Bool.orb_true_iff. left. apply Z.ltb_lt. exact B.
    + destruct (Z.lt_total i j) as [C|[C|C]]; [| lia |].
      * left. apply Bool.orb_true_iff. right. apply Bool.andb_true_iff. split; [apply Z.eqb_eq; lia|]. apply Bool.orb_true_iff. right. apply Bool.andb_true_iff. split; [apply Z.eqb_eq; lia | apply Z.ltb_lt; lia].
      * right. apply Bool.orb_true_iff. right. apply Bool.andb_true_iff. split; [apply Z.eqb_eq; lia|]. apply Bool.orb_true_iff. right. apply Bool.andb_true_iff. split; [apply Z.eqb_eq; lia | apply Z.ltb_lt; lia].
    + left. apply Bool.orb_true_iff. right. apply Bool.andb_true_iff. split; [apply Z.eqb_eq; lia|]. apply Bool.orb_true_iff. left. apply Z.ltb_lt. exact B.
  - right. apply Bool.orb_true_iff. left. apply Z.ltb_lt. exact A.
Qed.

Lemma before_w : forall j i, before j i = true -> w j <= w i.
Proof.
  intros j i A. unfold before in A. apply Bool.orb_true_iff in A. destruct A as [A|A]; [apply Z.ltb_lt in A; lia|].
  apply Bool.andb_true_iff in A. destruct A as [A _]. apply Z.eqb_eq in A. lia.
Qed.

Lemma before_lam : forall j i, In i L -> In j L -> before j i = true -> lam i <= lam j.
Proof.
  intros j i Hi Hj A. unfold before in A. apply Bool.orb_true_iff in A. destruct A as [A|A]; [apply Z.ltb_lt in A; exact (LR i j Hi Hj A)|].
  apply Bool.andb_true_iff in A. destruct A as [_ A]. apply Bool.orb_true_iff in A. destruct A as [A|A]; [apply Z.ltb_lt in A; lia|].
  apply Bool.andb_true_iff in A. destruct A as [A _]. apply Z.eqb_eq in A. lia.
Qed.

Lemma rank_range : forall i, In i L -> 0 <= rank i <= nR - 1.
Proof.
  intros i Hi. unfold rank, nR. split; [apply cnt_nonneg|].
  rewrite (cnt_at (fun j => before j i) L i ND Hi). rewrite before_irrefl. cbn [zind].
  pose proof (cnt_le_length (fun k => before k i && negb (k =? i)) L).
  pose proof (cnt_at (fun _ => true) L i ND Hi) as T. rewrite cnt_true in T. cbn [zind andb] in T.
  pose proof (cnt_mono (fun k => before k i && negb (k =? i)) (fun k => negb (k =? i)) L ltac:(intros k Hk X; apply Bool.andb_true_iff in X; tauto)). lia.
Qed.

Lemma rank_lt : forall i j, In i L -> In j L -> before i j = true -> rank i < rank j.
Proof.
  intros i j Hi Hj B. unfold rank.
  rewrite (cnt_at (fun k => before k j) L i ND Hi). rewrite B. cbn [zind].
  pose proof (cnt_mono (fun k => before k i) (fun k => before k j && negb (k =? i)) L) as M.
  specialize (M ltac:(intros k Hk X; apply Bool.andb_true_iff; split; [exact (before_trans k i j X B)|];
                    destruct (Z.eqb_spec k i) as [->|N]; [rewrite before_irrefl in X; discriminate|reflexivity])). lia.
Qed.

Lemma rank_inj : forall i j, In i L -> In j L -> rank i = rank j -> i = j.
Proof.
  intros i j Hi Hj E. destruct (Z.eq_dec i j) as [->|N]; [reflexivity|]. exfalso.
  destruct (before_total i j N) as [B|B]; [pose proof (rank_lt i j Hi Hj B) | pose proof (rank_lt j i Hj Hi B)]; lia.
Qed.

Lemma rank_once : forall r, 0 <= r < nR -> cnt (fun i => rank i =? r) L = 1.
Proof.
  assert (LE1 : forall r, cnt (fun i => rank i =? r) L <= 1).
  { intros r. destruct (Z_lt_le_dec 1 (cnt (fun i => rank i =? r) L)) as [A|A]; [|exact A]. exfalso.
    destruct (cnt_pigeon (fun i => rank i =? r) (fun _ => false) L ltac:(pose proof (cnt_nonneg (fun i => rank i =? r) L); unfold cnt at 1; rewrite (lsum_ext (fun i => zind false) (fun _ => 0)), lsum_zero by (intros; reflexivity); lia)) as (i & Hi & Ri & _).
    apply Z.eqb_eq in Ri. rewrite (cnt_at (fun k => rank k =? r) L i ND Hi) in A. rewrite Ri, Z.eqb_refl in A. cbn [zind] in A.
    destruct (cnt_pigeon (fun k => (rank k =? r) && negb (k =? i)) (fun _ => false) L) as (j & Hj & Rj & _).
    { unfold cnt at 1. rewrite (lsum_ext (fun k => zind false) (fun _ => 0)), lsum_zero by (intros; reflexivity). lia. }
    apply Bool.andb_true_iff in Rj. destruct Rj as [Rj Nj]. apply Z.eqb_eq in Rj. apply Bool.negb_true_iff in Nj. apply Z.eqb_neq in Nj.
    apply Nj. apply (rank_inj j i Hj Hi). lia. }

  assert (SUM : zsum (fun r => cnt (fun i => rank i =? r) L) 0 (Z.to_nat nR) = nR).
  { unfold cnt. rewrite <- lsum_zsum_swap. transitivity (lsum (fun _ => 1) L); [| unfold nR; clear; induction L; cbn [lsum length]; lia].
    apply lsum_ext. intros i Hi.
    pose proof (rank_range i Hi). rewrite (zsum_single (fun r => zind (rank i =? r)) 0 (Z.to_nat nR) (rank i)); [rewrite Z.eqb_refl; reflexivity | lia |].
    intros r Hr Nr. replace (rank i =? r) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  intros r Hr. destruct (Z.eq_dec (cnt (fun i => rank i =? r) L) 1) as [E|N]; [exact E|]. exfalso.
  pose proof (LE1 r).
  pose proof (zsum_mono (fun r => cnt (fun i => rank i =? r) L) (fun r' => if r' =? r then 0 else 1) 0 (Z.to_nat nR)
                ltac:(intros r' Hr'; cbv beta; destruct (Z.eqb_spec r' r) as [->|Nr]; [lia | apply LE1])) as M.
  rewrite SUM in M.
  pose proof (zsum_mono (fun r' => if r' =? r then 0 else 1) (fun r' => 1 - (if r' =? r then 1 else 0)) 0 (Z.to_nat nR) ltac:(intros r' _; cbv beta; destruct (r' =? r); lia)) as M2.
  rewrite <- zsum_sub, zsum_const1, zsum_point in M2 by lia. lia.
Qed.

Theorem sum_by_rank : forall f : Z -> Z, lsum (fun i => f (rank i)) L = zsum f 0 (Z.to_nat nR).
Proof.
  intros f.
  transitivity (lsum (fun i => zsum (fun r => zind (rank i =? r) * f r) 0 (Z.to_nat nR)) L).
  - apply lsum_ext. intros i Hi. pose proof (rank_range i Hi).
    rewrite (zsum_single (fun r => zind (rank i =? r) * f r) 0 (Z.to_nat nR) (rank i)); [rewrite Z.eqb_refl; cbn [zind]; lia | lia |].
    intros r Hr Nr. replace (rank i =? r) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - rewrite lsum_zsum_swap. apply zsum_ext. intros r Hr.
    transitivity (f r * cnt (fun i => rank i =? r) L); [| rewrite rank_once by lia; lia].
    unfold cnt. rewrite <- lsum_scale. apply lsum_ext. intros; lia.
Qed.

Definition hlam (b : Z) : Z := cnt (fun j => lam j =? b) L.

Lemma lev_hlam : (forall i, In i L -> 1 <= lam i <= 15) -> forall i, In i L -> lev hlam (rank i) = lam i.
Proof.
  intros Hl i Hi. pose proof (Hl i Hi) as Ri.
  assert (B : forall b, 0 <= hlam b) by (intros; unfold hlam; apply cnt_nonneg).
  apply (lev_eq hlam (rank i) (lam i) B Ri). unfold hlam. rewrite !Gs_cnt by (try exact Hl; lia). split.
  -
    unfold rank. apply cnt_mono. intros j Hj X. apply Z.leb_le in X.
    destruct (Z.eq_dec j i) as [->|N]; [lia|].
    destruct (before_total j i N) as [Bf|Bf]; [exact Bf|]. exfalso. pose proof (before_lam i j Hj Hi Bf). lia.
  -
    unfold rank. rewrite (cnt_at (fun j => lam i <=? lam j) L i ND Hi). rewrite Z.leb_refl. cbn [zind].
    pose proof (cnt_mono (fun j => before j i) (fun k => (lam i <=? lam k) && negb (k =? i)) L) as M.
    specialize (M ltac:(intros k Hk X; apply Bool.andb_true_iff; split; [apply Z.leb_le; exact (before_lam k i Hi Hk X)|];
                      destruct (Z.eqb_spec k i) as [->|Nk]; [rewrite before_irrefl in X; discriminate|reflexivity])). lia.
Qed.

Lemma rank_rarity : forall (kap : Z -> Z) (Wt : Z),
  (forall i, In i L -> 1 <= kap i <= 15) -> (forall i, In i L -> 0 <= w i) ->
  (forall i, In i L -> w i * fib (kap i + 1) <= Wt) ->
  forall i, In i L -> w i * fib (lev (fun b => cnt (fun j => kap j =? b) L) (rank i) + 1) <= Wt.
Proof.
  intros kap Wt Hk Hw FIB i Hi.
  set (hk := fun b => cnt (fun j => kap j =? b) L).
  assert (B : forall b, 0 <= hk b) by (intros; subst hk; apply cnt_nonneg).
  assert (G1 : Gs hk 1 = nR) by (subst hk; rewrite Gs_cnt by (try exact Hk; lia); unfold nR; rewrite <- cnt_true; apply cnt_ext; intros j Hj; symmetry; symmetry; apply Z.leb_le; pose proof (Hk j Hj); lia).
  pose proof (rank_range i Hi) as RR.
  destruct (lev_range hk (rank i) B ltac:(lia)) as (LV & GA & GB).
  set (lv := lev hk (rank i)) in *.

  assert (GB' : cnt (fun j => before j i) L < cnt (fun j => lv <=? kap j) L) by (unfold rank in GB; subst hk; rewrite Gs_cnt in GB by (try exact Hk; lia); exact GB).
  destruct (cnt_pigeon (fun j => lv <=? kap j) (fun j => before j i) L GB') as (j & Hj & Kj & Bj).
  apply Z.leb_le in Kj.
  assert (Wij : w i <= w j).
  { destruct (Z.eq_dec j i) as [->|N]; [lia|]. destruct (before_total j i N) as [Bf|Bf]; [congruence|]. exact (before_w i j Bf). }
  pose proof (FIB j Hj). pose proof (fib_mono (lv + 1) (kap j + 1) ltac:(lia)). pose proof (fib_nonneg (lv + 1)). pose proof (Hw i Hi). nia.
Qed.
End Ranks.

Definition hexL (c L : Z) : Z := if (257 <=? c) && (c <=? 285) then Z.max 0 (L + xl_of_lcode c - 9) else 0.
Definition hexD (d L : Z) : Z := if (0 <=? d) && (d <=? 29) then Z.max 0 (L + xd_of_dcode d - 15) else 0.

Definition ML_l : list Z := [14; 14; 14; 14; 14; 14; 14; 14; 23; 23; 23; 23; 37; 37; 37; 37; 59; 59; 59; 59; 96; 96; 96; 96; 154; 154; 154; 154; 14].
Definition MD_l : list Z := [0; 0; 0; 0; 2; 2; 3; 3; 4; 4; 6; 6; 9; 9; 14; 14; 23; 23; 37; 37; 59; 59; 96; 96; 154; 154; 250; 250; 400; 400].
Definition MofL (c : Z) : Z := if (257 <=? c) && (c <=? 285) then nth (Z.to_nat (c - 257)) ML_l 0 else 0.
Definition MofD (d : Z) : Z := if (0 <=? d) && (d <=? 29) then nth (Z.to_nat d) MD_l 0 else 0.

Lemma forallb_seq : forall (f : Z -> bool) s n, forallb (fun k => f (Z.of_nat k)) (seq s n) = true ->
  forall x, Z.of_nat s <= x < Z.of_nat s + Z.of_nat n -> f x = true.
Proof.
  intros f s n H x Hx. rewrite forallb_forall in H. specialize (H (Z.to_nat x) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in H by lia. exact H.
Qed.

Lemma hexL_rarity : forall c L, 1 <= L <= 15 -> 1000 * hexL c L <= MofL c * fib (L + 1).
Proof.
  intros c L HL. unfold hexL, MofL.
  destruct (Z.leb_spec 257 c); destruct (Z.leb_spec c 285); cbn [andb]; try lia.
  pose proof (forallb_seq (fun c => forallb (fun L => 1000 * Z.max 0 (Z.of_nat L + xl_of_lcode c - 9) <=? nth (Z.to_nat (c - 257)) ML_l 0 * fib (Z.of_nat L + 1)) (seq 1 15)) 257 29
                ltac:(vm_compute; reflexivity) c ltac:(lia)) as X. cbv beta in X.
  rewrite forallb_forall in X. specialize (X (Z.to_nat L) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in X by lia. apply Z.leb_le in X. exact X.
Qed.

Lemma hexD_rarity : forall d L, 1 <= L <= 15 -> 1000 * hexD d L <= MofD d * fib (L + 1).
Proof.
  intros d L HL. unfold hexD, MofD.
  destruct (Z.leb_spec 0 d); destruct (Z.leb_spec d 29); cbn [andb]; try lia.
  pose proof (forallb_seq (fun d => forallb (fun L => 1000 * Z.max 0 (Z.of_nat L + xd_of_dcode d - 15) <=? nth (Z.to_nat d) MD_l 0 * fib (Z.of_nat L + 1)) (seq 1 15)) 0 30
                ltac:(vm_compute; reflexivity) d ltac:(lia)) as X. cbv beta in X.
  rewrite forallb_forall in X. specialize (X (Z.to_nat L) ltac:(apply in_seq; lia)). rewrite Z2Nat.id in X by lia. apply Z.leb_le in X. exact X.
Qed.

Lemma MofL_nonneg : forall c, 0 <= MofL c.
Proof.
  intros c. unfold MofL. destruct (Z.leb_spec 257 c); destruct (Z.leb_spec c 285); cbn [andb]; try lia.
  pose proof (forallb_seq (fun c => 0 <=? nth (Z.to_nat (c - 257)) ML_l 0) 257 29 ltac:(vm_compute; reflexivity) c ltac:(lia)) as X. apply Z.leb_le in X. exact X.
Qed.
Lemma MofD_nonneg : forall d, 0 <= MofD d.
Proof.
  intros d. unfold MofD. destruct (Z.leb_spec 0 d); destruct (Z.leb_spec d 29); cbn [andb]; try lia.
  pose proof (forallb_seq (fun d => 0 <=? nth (Z.to_nat d) MD_l 0) 0 30 ltac:(vm_compute; reflexivity) d ltac:(lia)) as X. apply Z.leb_le in X. exact X.
Qed.

Lemma MofL_sum : zsum MofL 0 (Z.to_nat 286) = 1602.
Proof. vm_compute. reflexivity. Qed.
Lemma MofD_sum : zsum MofD 0 (Z.to_nat 30) = 2114.
Proof. vm_compute. reflexivity. Qed.

Lemma hexL_facts : forall c L L', 0 <= hexL c L /\ (L <= L' -> hexL c L <= hexL c L') /\ hexL c L' <= hexL c L + Z.max 0 (L' - L).
Proof. intros. unfold hexL. destruct (_ && _); lia. Qed.
Lemma hexD_facts : forall d L L', 0 <= hexD d L /\ (L <= L' -> hexD d L <= hexD d L') /\ hexD d L' <= hexD d L + Z.max 0 (L' - L).
Proof. intros. unfold hexD. destruct (_ && _); lia. Qed.

Lemma slack540 : forall L, 7 <= L <= 14 -> 540 * (15 - L) <= fib (L + 1) * sz L.
Proof.
  intros L HL. unfold sz.
  pose proof (forallb_seq (fun L => 540 * (15 - L) <=? fib (L + 1) * (2 ^ (15 - L) - 1)) 7 8 ltac:(vm_compute; reflexivity) L ltac:(lia)) as X.
  apply Z.leb_le in X. exact X.
Qed.

Lemma ar_HR1 : forall W M h fb F, 0 <= W -> 0 <= M -> 1000 * h <= M * fb -> W * fb <= F -> 1000 * (W * h) <= M * F.
Proof.
  intros W M h fb F HW HM H1 H2. transitivity (W * (M * fb)).
  - replace (1000 * (W * h)) with (W * (1000 * h)) by lia. apply Z.mul_le_mono_nonneg_l; [exact HW|exact H1].
  - replace (W * (M * fb)) with (M * (W * fb)) by lia. apply Z.mul_le_mono_nonneg_l; [exact HM|exact H2].
Qed.

Lemma ar_X2 : forall W D fb S F, 0 <= W -> 0 <= S -> 540 * D <= fb * S -> W * fb <= F -> 540 * (W * D) <= F * S.
Proof.
  intros W D fb S F HW HS H1 H2. transitivity (W * (fb * S)).
  - replace (540 * (W * D)) with (W * (540 * D)) by lia. apply Z.mul_le_mono_nonneg_l; [exact HW|exact H1].
  - replace (W * (fb * S)) with ((W * fb) * S) by lia. apply Z.mul_le_mono_nonneg_r; [exact HS|exact H2].
Qed.

Lemma ar_touched : forall W F h1 h2 M S L1 L2,
  0 <= W -> 0 <= h1 -> 1000 * (W * h1) <= M * F -> 540 * (W * (15 - L1)) <= F * S ->
  h2 <= h1 + Z.max 0 (L2 - L1) -> L2 <= 15 -> L1 <= 14 ->
  540000 * (W * h2) <= 540 * (M * F) + 1000 * F * S.
Proof.
  intros W F h1 h2 M S L1 L2 HW Hh1 X1 X2 LIP HL2 HL1.
  assert (A : W * h2 <= W * (h1 + (15 - L1))) by (apply Z.mul_le_mono_nonneg_l; lia). lia.
Qed.

Lemma ar_low : forall W F h2 h15 M, 0 <= W -> h2 <= h15 -> 1000 * (W * h15) <= M * F ->
  540000 * (W * h2) <= 540 * (M * F) + 1000 * F * 0.
Proof. intros W F h2 h15 M HW Hh X1. assert (A : W * h2 <= W * h15) by (apply Z.mul_le_mono_nonneg_l; lia). lia. Qed.

Lemma ar_plain : forall W F h M, 1000 * (W * h) <= M * F -> 540000 * (W * h) <= 540 * (M * F) + 1000 * F * 0.
Proof. intros. lia. Qed.

Lemma ar_total : forall T tau s K c15 nl, 0 <= T -> T + (tau - 1) * s <= K - 1 -> s <= nl - 2 -> 1 <= s -> 1 <= tau ->
  K + 1 <= c15 -> c15 <= nl -> 0 <= T + tau * s <= 2 * nl.
Proof. intros. nia. Qed.

Lemma lev_ext : forall (a a' : hist) i, (forall b, 1 <= b <= 15 -> a b = a' b) -> lev a i = lev a' i.
Proof.
  intros a a' i E. unfold lev. apply zsum_ext. intros Lv HL. f_equal. f_equal. unfold Gs. apply zsum_ext. intros b Hb. apply E. lia.
Qed.

Lemma Gs_prefix : forall (a : hist) Lv, 1 <= Lv <= 16 -> Gs a Lv = Gs a 1 - zsum a 1 (Z.to_nat (Lv - 1)).
Proof.
  intros a Lv HL. unfold Gs. replace (Z.to_nat (16 - 1)) with (Z.to_nat (Lv - 1) + Z.to_nat (16 - Lv))%nat by lia.
  rewrite zsum_split. replace (1 + Z.of_nat (Z.to_nat (Lv - 1))) with Lv by lia. lia.
Qed.

Lemma block_sum : forall (a1 : hist) (nl v tau : Z),
  (forall b, 0 <= a1 b) -> Gs a1 1 = nl -> 1 <= v <= 14 -> 0 <= tau <= a1 v ->
  zsum (fun i => if (Gs a1 15 <=? i) && (i <? Gs a1 (v + 1) + tau) then sz (lev a1 i) else 0) 0 (Z.to_nat nl)
  = zsum (fun l => a1 l * sz l) (v + 1) (Z.to_nat (14 - v)) + tau * sz v.
Proof.
  intros a1 nl v tau B G1 Hv Ht.
  pose proof (Gs_mono a1 1 v B ltac:(lia)) as M1. pose proof (Gs_mono a1 (v + 1) 15 B ltac:(lia)) as M2.
  pose proof (Gs_step a1 v ltac:(lia)) as SV. pose proof (Gs_nonneg a1 15 B) as P15.
  set (A := Gs a1 15) in *. set (Bv := Gs a1 (v + 1)) in *.
  replace (Z.to_nat nl) with (Z.to_nat A + (Z.to_nat (Bv - A) + (Z.to_nat tau + Z.to_nat (nl - Bv - tau))))%nat by lia.
  rewrite !zsum_split.
  rewrite (zsum_0 _ 0 (Z.to_nat A)) by (intros i Hi; replace (A <=? i) with false by (symmetry; apply Z.leb_gt; lia); reflexivity).
  replace (0 + Z.of_nat (Z.to_nat A)) with A by lia.
  replace (A + Z.of_nat (Z.to_nat (Bv - A))) with Bv by lia.
  replace (Bv + Z.of_nat (Z.to_nat tau)) with (Bv + tau) by lia.
  rewrite (zsum_0 _ (Bv + tau) (Z.to_nat (nl - Bv - tau))) by (intros i Hi; replace (i <? Bv + tau) with false by (symmetry; apply Z.ltb_ge; lia); rewrite Bool.andb_false_r; reflexivity).
  rewrite (zsum_ext _ (fun _ => sz v) Bv (Z.to_nat tau)).
  2:{ intros i Hi. replace ((A <=? i) && (i <? Bv + tau)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; lia).
      rewrite (lev_eq a1 i v B ltac:(lia)) by (subst Bv; lia). reflexivity. }
  assert (CS : forall m lo c, zsum (fun _ => c) lo m = Z.of_nat m * c) by (induction m; intros; [reflexivity | rewrite zsum_snoc, IHm; lia]).
  rewrite CS. replace (Z.of_nat (Z.to_nat tau)) with tau by lia.
  enough (FB : forall n m, Z.of_nat n = 15 - m -> v + 1 <= m <= 15 ->
            zsum (fun i => if (A <=? i) && (i <? Bv + tau) then sz (lev a1 i) else 0) A (Z.to_nat (Gs a1 m - A))
            = zsum (fun l => a1 l * sz l) m n).
  { rewrite <- (FB (Z.to_nat (14 - v)) (v + 1)) by lia. subst Bv. lia. }
  induction n as [|n IH]; intros m En Hm.
  - assert (m = 15) by lia. subst m. subst A. rewrite Z.sub_diag. reflexivity.
  - rewrite zsum_shift.
    pose proof (Gs_step a1 m ltac:(lia)) as SM. pose proof (Gs_mono a1 (v + 1) m B ltac:(lia)) as MM. pose proof (Gs_mono a1 (m + 1) 15 B ltac:(lia)) as MM2.
    pose proof (B m) as Bm.
    replace (Z.to_nat (Gs a1 m - A)) with (Z.to_nat (Gs a1 (m + 1) - A) + Z.to_nat (a1 m))%nat by (subst A; lia).
    rewrite zsum_split. rewrite (IH (m + 1)) by lia.
    replace (A + Z.of_nat (Z.to_nat (Gs a1 (m + 1) - A))) with (Gs a1 (m + 1)) by (subst A; lia).
    rewrite (zsum_ext _ (fun _ => sz m) (Gs a1 (m + 1)) (Z.to_nat (a1 m))).
    2:{ intros i Hi. replace ((A <=? i) && (i <? Bv + tau)) with true by (symmetry; apply andb_true_intro; split; [apply Z.leb_le|apply Z.ltb_lt]; subst A Bv; lia).
        rewrite (lev_eq a1 i m B ltac:(lia)) by lia. reflexivity. }
    rewrite CS. replace (Z.of_nat (Z.to_nat (a1 m))) with (a1 m) by lia. lia.
Qed.

Section TreeX.
Variable z : ztree.
Variable E : Z.
Variable F : Z -> Z.
Variable Fl : list Z.
Variable hex : Z -> Z -> Z.
Variable M : Z -> Z.
Variable SM : Z.
Hypothesis TF : tree_facts z E 15 F Fl.
Hypothesis HE : E <= 286.
Hypothesis HW : g_W (zt_g z) < fib 24.
Hypothesis HEXF : forall c L L', 0 <= hex c L /\ (L <= L' -> hex c L <= hex c L') /\ hex c L' <= hex c L + Z.max 0 (L' - L).
Hypothesis HEXR : forall c L, 1 <= L <= 15 -> 1000 * hex c L <= M c * fib (L + 1).
Hypothesis M0 : forall c, 0 <= M c.
Hypothesis MS : zsum M 0 (Z.to_nat E) = SM.

Local Notation g := (zt_g z).
Let GG : gtree_ok g := G z E 15 F Fl TF.
Let ZOK : ztree_ok z := tf_ok z E 15 F Fl TF.
Local Notation W := (ffreq F Fl).
Local Notation Lv := (leaves g).
Local Notation wt := (g_wt g).
Local Notation dp := (g_depth g).
Definition kap (i : Z) : Z := Z.min (dp i) 15.
Definition lnz (i : Z) : Z := zt_len z (g_code g i).
Local Notation cd := (g_code g).

Lemma ML15 : zt_ML z = 15. Proof. exact (tf_ML z E 15 F Fl TF). Qed.
Lemma Lv_in' : forall i, In i Lv <-> (g_lo g <= i <= g_hi g /\ g_leaf g i = true).
Proof. intros i. exact (leaves_in g GG i). Qed.
Lemma E0 : 0 <= E. Proof. exact (E_nonneg z E 15 F Fl TF). Qed.

Lemma leaf_facts : forall i, In i Lv -> 1 <= wt i /\ 1 <= dp i <= 22 /\ 1 <= lnz i <= 15 /\ 0 <= cd i < E /\ wt i = W (cd i).
Proof.
  intros i Hi. apply Lv_in' in Hi. destruct Hi as [P L].
  destruct (leaf_W z E 15 F Fl TF i P L) as [C Wc].
  split; [exact (go_wt_leaf g GG i P L)|]. split.
  - split; [| apply (depth_le_of_W z E 15 F Fl TF 22); [exact HW | lia | exact P | exact L]].
    apply (depth_pos g GG). destruct (Z.eq_dec i (g_lo g)) as [->|N]; [rewrite (root_internal g GG) in L; discriminate | lia].
  - split; [| auto]. unfold lnz. rewrite <- ML15. apply (zo_len_used z ZOK (g_code g i) i). split; [exact P | split; [exact L | reflexivity]].
Qed.

Lemma nLv : 2 <= Z.of_nat (length Lv) <= E.
Proof.
  pose proof (tused_two z E 15 F Fl TF) as T2. rewrite (reindex z E 15 F Fl TF (fun _ => 1)) in T2.
  pose proof E0.
  assert (LEN : lsum (fun _ : Z => 1) Lv = Z.of_nat (length Lv)) by (clear; induction (leaves g); cbn [lsum length]; lia).
  rewrite LEN in T2. split; [exact T2|].
  rewrite <- LEN, <- (reindex z E 15 F Fl TF (fun _ => 1)).
  pose proof (zsum_mono (fun c => if W c =? 0 then 0 else 1) (fun _ => 1) 0 (Z.to_nat E) ltac:(intros; cbv beta; destruct (_ =? 0); lia)). rewrite zsum_const1 in H0. lia.
Qed.

Lemma code_sumX : forall h : Z -> Z -> Z, zsum (fun c => W c * h c (zt_len z c)) 0 (Z.to_nat E) = lsum (fun i => wt i * h (cd i) (lnz i)) Lv.
Proof.
  intros h. transitivity (zsum (fun c => if W c =? 0 then 0 else W c * h c (zt_len z c)) 0 (Z.to_nat E)).
  - apply zsum_ext. intros c Hc. destruct (Z.eqb_spec (W c) 0) as [Ez|N]; [rewrite Ez; lia | reflexivity].
  - rewrite (reindex z E 15 F Fl TF (fun c => W c * h c (zt_len z c))). apply lsum_ext. intros i Hi.
    destruct (leaf_facts i Hi) as (_ & _ & _ & _ & Wc). rewrite Wc. reflexivity.
Qed.

Lemma M_sum : lsum (fun i => M (cd i)) Lv <= SM.
Proof.
  rewrite <- MS, <- (reindex z E 15 F Fl TF M). apply zsum_mono. intros c Hc. pose proof (M0 c). destruct (_ =? 0); lia.
Qed.

Lemma HR1 : forall Wc c L Fz, 0 <= Wc -> 1 <= L <= 15 -> Wc * fib (L + 1) <= Fz -> 1000 * (Wc * hex c L) <= M c * Fz.
Proof. intros Wc c L Fz W0 HL WF. apply (ar_HR1 Wc (M c) (hex c L) (fib (L + 1)) Fz W0 (M0 c) (HEXR c L HL) WF). Qed.

Lemma bound_from_leaves : forall (extra : Z -> Z) (X : Z),
  (forall i, In i Lv -> 540000 * (wt i * hex (cd i) (lnz i)) <= 540 * (M (cd i) * g_W g) + 1000 * g_W g * extra i) ->
  (forall i, In i Lv -> 0 <= extra i) -> lsum extra Lv <= X -> 0 <= X <= 2 * E ->
  540000 * zsum (fun c => W c * hex c (zt_len z c)) 0 (Z.to_nat E) <= g_W g * (540 * SM + 2000 * E).
Proof.
  intros extra X PL EN ES XB. rewrite (code_sumX hex).
  pose proof (W_leaves g GG) as WL. pose proof (lsum_nonneg wt Lv ltac:(intros j Hj; pose proof (leaf_facts j Hj); lia)) as W0. rewrite <- WL in W0.
  transitivity (lsum (fun i => 540 * g_W g * M (cd i) + 1000 * g_W g * extra i) Lv).
  - rewrite <- lsum_scale. apply lsum_le. intros i Hi. pose proof (PL i Hi). lia.
  - rewrite lsum_add, !lsum_scale. pose proof M_sum. nia.
Qed.

Definition c1h (b : Z) : Z := cnt (fun j => kap j =? b) Lv.
Definition Kx : Z := zsum (fun b => c1h b * 2 ^ (15 - b)) 1 15 - 2 ^ 15.

Lemma kap_range : forall i, In i Lv -> 1 <= kap i <= 15.
Proof. intros i Hi. pose proof (leaf_facts i Hi). unfold kap. lia. Qed.

Lemma c1h_ok : levels_ok c1h /\ zsum c1h 1 15 = Z.of_nat (length Lv) /\ (forall b, 0 <= c1h b).
Proof.
  assert (B : forall b, 0 <= c1h b) by (intros; unfold c1h; apply cnt_nonneg).
  split; [|split; [|exact B]].
  - intros b. split; [apply B|]. intros Hb. unfold c1h, cnt.
    etransitivity; [apply lsum_ext; intros j Hj; replace (kap j =? b) with false by (symmetry; apply Z.eqb_neq; pose proof (kap_range j Hj); lia); reflexivity | apply lsum_zero].
  - unfold c1h. rewrite <- (Gs_1 (fun b => cnt (fun j : Z => kap j =? b) Lv)). rewrite (Gs_cnt Lv kap 1 kap_range ltac:(lia)).
    rewrite <- cnt_true. apply cnt_ext. intros j Hj. pose proof (kap_range j Hj). symmetry. symmetry. apply Z.leb_le. lia.
Qed.

Lemma Kx_ok : forall i0, In i0 Lv -> 15 < dp i0 -> 1 <= Kx /\ Kx + 1 <= c1h 15.
Proof.
  intros i0 Hi0 D0.
  assert (KRb : zsum (fun b => c1h b * 2 ^ (15 - b)) 1 15 = lsum (fun i => 2 ^ (15 - kap i)) Lv).
  { unfold c1h, cnt. rewrite (zsum_ext _ (fun b => lsum (fun i => zind (kap i =? b) * 2 ^ (15 - b)) Lv)) by (intros; rewrite Z.mul_comm, <- lsum_scale; apply lsum_ext; intros; lia).
    rewrite <- lsum_zsum_swap. apply lsum_ext. intros i Hi. pose proof (kap_range i Hi).
    rewrite (zsum_single (fun b => zind (kap i =? b) * 2 ^ (15 - b)) 1 15 (kap i)); [rewrite Z.eqb_refl; cbn [zind]; lia | lia |].
    intros b Hb Nb. replace (kap i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. }
  pose proof (kraft_eq g GG 22 ltac:(intros i P L; pose proof (leaf_facts i ltac:(apply Lv_in'; auto)); lia)) as KR22.
  assert (MC : cnt (fun i => 15 <? dp i) Lv <= c1h 15).
  { unfold c1h. apply cnt_mono. intros i Hi X. apply Z.ltb_lt in X. apply Z.eqb_eq. unfold kap. lia. }
  assert (M1 : 1 <= cnt (fun i => 15 <? dp i) Lv).
  { unfold cnt. pose proof (lsum_ge_member (fun i => zind (15 <? dp i)) Lv i0 ltac:(intros; apply (proj1 (zind_le1 _))) Hi0) as X.
    cbv beta in X. replace (15 <? dp i0) with true in X by (symmetry; apply Z.ltb_lt; exact D0). cbn [zind] in X. exact X. }
  assert (E7 : 128 * lsum (fun i => 2 ^ (15 - kap i)) Lv = lsum (fun i => 2 ^ (22 - dp i)) Lv + lsum (fun i => zind (15 <? dp i) * (128 - 2 ^ (22 - dp i))) Lv).
  { rewrite <- lsum_scale, <- lsum_add. apply lsum_ext. intros i Hi. pose proof (leaf_facts i Hi) as (_ & Di & _). unfold kap.
    destruct (Z.ltb_spec 15 (dp i)); cbn [zind].
    - rewrite Z.min_r by lia. change (2 ^ (15 - 15)) with 1. lia.
    - rewrite Z.min_l by lia. replace (22 - dp i) with (7 + (15 - dp i)) by lia. rewrite Z.pow_add_r by lia. change (2 ^ 7) with 128. lia. }
  rewrite KR22 in E7. change (2 ^ 22) with (128 * 2 ^ 15) in E7.
  assert (LO : 64 * cnt (fun i => 15 <? dp i) Lv <= lsum (fun i => zind (15 <? dp i) * (128 - 2 ^ (22 - dp i))) Lv).
  { unfold cnt. rewrite <- lsum_scale. apply lsum_le. intros i Hi. pose proof (leaf_facts i Hi) as (_ & Di & _).
    destruct (Z.ltb_spec 15 (dp i)); cbn [zind]; [|lia].
    assert (P6 : 2 ^ (22 - dp i) <= 2 ^ 6) by (apply Z.pow_le_mono_r; lia). change (2 ^ 6) with 64 in P6. lia. }
  assert (HI : lsum (fun i => zind (15 <? dp i) * (128 - 2 ^ (22 - dp i))) Lv <= 127 * cnt (fun i => 15 <? dp i) Lv).
  { unfold cnt. rewrite <- lsum_scale. apply lsum_le. intros i Hi. pose proof (leaf_facts i Hi) as (_ & Di & _).
    destruct (Z.ltb_spec 15 (dp i)); cbn [zind]; [|lia]. pose proof (pow15_pos (dp i - 7) ltac:(lia)) as PP. replace (15 - (dp i - 7)) with (22 - dp i) in PP by lia. lia. }
  unfold Kx. rewrite KRb.
  revert E7 LO HI M1 MC. generalize (lsum (fun i => 2 ^ (15 - kap i)) Lv) as S1. generalize (lsum (fun i => zind (15 <? dp i) * (128 - 2 ^ (22 - dp i))) Lv) as S2.
  generalize (cnt (fun i => 15 <? dp i) Lv) as m. generalize (c1h 15) as c15. intros. lia.
Qed.

Lemma per_leaf : forall (a2 : hist) (v tau n : Z) (r L1 L2 Wi c Fz : Z),
  (forall b, 0 <= c1h b) -> (forall b, 0 <= a2 b) ->
  Gs c1h 1 = n -> Gs a2 1 = n -> 7 <= v <= 14 -> 1 <= tau <= c1h v ->
  (forall Lx, 1 <= Lx <= v -> Gs a2 Lx = Gs c1h Lx) -> Gs a2 (v + 1) = Gs c1h (v + 1) + tau ->
  0 <= r < n -> L1 = lev c1h r -> L2 = lev a2 r -> 1 <= Wi -> 1 <= L2 <= 15 ->
  Wi * fib (L1 + 1) <= Fz ->
  540000 * (Wi * hex c L2)
    <= 540 * (M c * Fz) + 1000 * Fz * (if (Gs c1h 15 <=? r) && (r <? Gs c1h (v + 1) + tau) then sz L1 else 0).
Proof.
  ltac2:(KReplay.run1 (kr_t_OverlayExcess ()) [] "p%1p%2p%3p%4p%5p%6p'2p'3g0000g001JS10Q10Q10Q10Q10Q10Q10Q10Q10Q10g001hS11g002DS12g002bS13f0O1O2i201bpB1120Q10Q11Q12f;f0O1O2pB1120g004BS14Q10g004\S15Q13g0065S16g006SS17O1O2S18f8O3Q14Q10Q15f<Q16Q17O1O2f9O3g0078S19Q11Q16g007SS1:Q1:Q17O1O1S1;O1S1<f<O2Q11f<Q16g0088S1=Q1;O1S1>O1S1?O2O2Q19Q11Q16Q17O1f<O2S1@Q11f<Q13f=O1O2O2Q10Q19Q11Q16Q17O1f0O2S1AQ11f0f?O2O2Q14Q10Q15fAf1O2Q15Q13f1O2O3pB1000i212LxpB1121Q14Q10Q15f@g008]S1Bf?Q16Q17O1O2S1CO2Q1BQ15Q13Q1CO2f>O2O3Q19Q11Q12f=O2g009:S1Df=f>O2O2Q14Q10f=g009VS1EQ13f>O2O3Q14Q10f=Q1EfCf?O2O3Q11Q16Q17O1f=O2Q19Q11Q16Q17O1f?O2Q11f?Q16Q1:Q1;O1S1FO1S1GO2O2Q11g00;0S1Hf?g00;MS1IQ1BfAQ16Q17O1O2O1O2f=O2g00<fS1JfGfCf<g00>FS1KQ10fDQ10Q19Q11Q12fDO2Q1DfDf0O2O2i221zpB0122Q10Q10g00>dS1Lg00?DS1MO1g00@0S1NQ1MO1g00@PS1OQ10g00@nS1PQ10f2O2S1Qf1g00ALS1RQ10O1O4S1Sg00AjS1TQ10O1g00BHS1Ug00BlS1VQ10O1g00CWS1Wg00D6S1XQ1Xg00DVS1Yg00E6S1ZQ1VQ10O1Q1WQ1XQ1XQ1Yg00EZS1[Q1VQ10O1Q1WQ1XQ1XQ1Yg00F>S1\Q10g00FiS1]Q10Q12O2S1^g00GLS1_g00H3S1`Q10Q17O2S1aO4g00HVS1bO7S1cQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1ag00I6S1dQ1`Q10Q1=Q17O1O2S1eO4Q1bO7S1fO7S1gg00I]S1hQ1XO1Q1gO8g00J?Q1VQ10O1Q1YO2S1ig00JaS1jf0f2g00KSg00KmS1kg00LMS1lO2S1mQ14Q1kg00Lmf0f2O2Q1lO3dg00MYQ10Q12f1O3S1nO4S1oi234__ffpB2123i248__varmappB2124i255__witpB2125i264__x1pB0126i274__x2pB0127S1pQ10Q10Q19Q11Q12f0O2Q1Df0f1O2S1qO2Q19Q11Q12f1O2S1rQ1Df1f2O2S1sO2pB1000pB1126pB1127S1tf0fEfDf6O3i287__arithpB2128Q15fGQ16Q17O1O2f:O6O4Q19Q19Q11Q16Q17O1Q1EfGfCO2S1uO2Q11Q1uQ1GO2O2Q19Q11Q15fGQ1BQ1uQ16Q17O1O2O2fCO2Q1DfCQ15fGQ1uO2O2O2O2Q19Q19Q11Q16Q17O1Q1EfHfDO2S1vO2Q11Q1vQ1GO2O2Q19Q11Q15fHQ1BQ1vQ16Q17O1O2O2fDO2Q1DfDQ15fHQ1vO2O2O2Q11Q1HQ16Q1=Q1=Q1=Q1=Q1=Q1:Q1:Q1=Q1:Q1=Q1:Q1:Q1:Q1:Q1=Q1=Q1=Q1=Q1=Q17O1O1S1wO1S1xO1S1yO1O1O1O1O1O1O1O1O1O1O1O1O1O1O1O1S1zQ1HfBp,3hexfAfCO2O2O2Q1BQ1HQ16Q1=Q1=Q1:Q1:Q1:Q1yO1O1O1O1O1O1S1{Q1Hp,1MfAO1f@O2O2Q1HQ1HQ16Q1=Q1=Q1=Q1:Q1=Q1:Q1FO1O1O1O1O1O1O1S1|f@O2Q1kQ10g00N8S1}g00NVS1~Q15Q13Q1GO2S20fEO2g00O3S21fEQ1BQ15Q13Q1BfHQ16Q17O1O2O2fGO2O2O2g00OPS22fDO1Q12n0100000020000O2O2O2f0Q19Q11Q16Q17O1Q1EfJfFO2S23O2Q11Q23Q1GO2O2Q19Q11Q15fKQ1BQ1EfKfGO2S24Q16Q17O1O2O2fGO2Q1DfGQ15fKQ24O2O2O2Q19Q11Q15fLQ1BQ1EfLfHO2S25Q16Q17O1O2O2fHO2Q1DfHQ15fLQ25O2O2Q11Q1HQ1zQ1HfFp,3hexfEfGO2O2O2Q1BQ1HQ1{Q1Hp,1MfEO1fDO2O2Q1HQ1HQ1|fDO2Q1kQ10Q1}Q1~Q20fIO2Q21fIQ1BQ15Q13Q1BfLQ16Q17O1O2O2fKO2O2O2Q22fHO1Q12n0100000020000O2O2O2f0Q11Q15fNQ1BQ1EfNfJO2Q16Q17O1O2O2fJO2Q1DfKQ15fOQ1EfOfKO2O2O2Q1KQ10Q1EfPfLO2Q10Q19Q1AQ11f0Q1GO2S26O2S27pB0122S28f5fJf<O6Q19Q11Q16Q17O1fJO2Q11fJQ1GO2O2Q1KQ10Q1EfQfMO2Q10Q11Q15fRQ1Bf0Q16Q17O1O2S29O2fNO2pB0122f2fKf=O6Q11Q15fQQ1BfKQ16Q17O1O2O2fMO2Q1KQ10Q1EfRfNO2Q10Q1DfOQ15fSf0O2O2pB0122f2fLf>O6Q1DfNQ15fRfLO2O2Q1JQ13fOfIQ1KQ10fPQ10Q19Q11Q12fPO2Q1DfPf0O2O2pB0122Q1pQ1tf0fQfPfBO3pB2128Q18fGO6O4Q19Q19Q11Q16Q17O1Q1EQ13fOO2S2:O2Q11Q2:Q1GO2O2Q19Q11Q15Q13Q1BQ2:Q16Q17O1O2O2fOO2Q1DfOQ15Q13Q2:O2O2O2O2Q19Q19Q11Q16Q17O1Q1EQ13fPO2S2;O2Q11Q2;Q1GO2O2Q19Q11Q15Q13Q1BQ2;Q16Q17O1O2O2fPO2Q1DfPQ15Q13Q2;O2O2O2Q11Q1HQ1zQ1HfNp,3hexfMfOO2O2O2Q1BQ1HQ1{Q1Hp,1MfMO1fLO2O2Q1HQ1HQ1|fLO2Q1kQ10Q1}Q1~Q20fQO2Q21fQQ1BQ15Q13Q1BfTQ16Q17O1O2O2fSO2O2O2Q22fPO1Q12n0100000020000O2O2O2f0Q19Q11Q16Q17O1Q1EQ13fRO2S2<O2Q11Q2<Q1GO2O2Q19Q11Q15Q13Q1BQ1EQ13fSO2S2=Q16Q17O1O2O2fSO2Q1DfSQ15Q13Q2=O2O2O2Q19Q11Q15Q13Q1BQ1EQ13fTO2S2>Q16Q17O1O2O2fTO2Q1DfTQ15Q13Q2>O2O2Q11Q1HQ1zQ1HfRp,3hexfQfSO2O2O2Q1BQ1HQ1{Q1Hp,1MfQO1fPO2O2Q1HQ1HQ1|fPO2Q1kQ10Q1}Q1~Q20fUO2Q21fUQ1BQ15Q13Q1BfXQ16Q17O1O2O2S2?fWO2O2O2Q22fTO1Q12n0100000020000O2O2O2f0Q11Q15Q13Q1BQ1EQ13fVO2Q16Q17O1O2O2fVO2Q1DfWQ15Q13Q1EQ13fWO2O2O2Q1KQ10Q1EQ13fXO2Q28f5fWfIO6Q19Q11Q16Q17O1fWO2Q11fWQ1GO2O2Q1KQ10Q1EQ13fYO2Q10Q11Q15Q13Q29O2S2@fZO2pB0122f2fXfJO6Q11Q2?fYO2Q1KQ10Q1EQ13fZO2Q10Q1Df[Q15Q13f0O2S2AO2pB0122f2fYfKO6Q1DfZQ15Q13fYO2O2g00PiS2BQ13Q1Bf^Q16Q17O1O2S2CQ1GfUp-0Q10Q1LQ1MO1Q1NQ1MO1Q1PQ10f1O2S2DQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1Yg00RGS2EQ1VQ10O1Q1WQ1XQ1XQ1Yf3O6S2FQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1aQ1_Q1]Q10Q1?O2S2GO4Q1bO7S2HO7S2IQ1hQ1XO1Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10g00RkS2JQ10Q1aQ1]Q10Q16Q17O1O2S2KO3S2LQ1_Q1]Q10Q1GO2S2MO4Q1bO7Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2MQ1_Q1]Q10Q16Q1yO1S2NO2S2OO4Q1bO7O7O8Q1iQ1opB2123pB2124pB2125pB0126i294__p1pB0129p-0Q10Q19f1Q11f0Q1?O2S2PO2S2QQ19Q11Q1Bf1Q16Q17O1O2Q1GO2Q11Q1GQ2NO2O2pB1000pB1126pB1129f0Q11Q1<f_O2f_fRO3pB2128O5Q11Q20Q15Q13Q2CO2O2g00SNQ13f_p-0Q10Q1LQ1MO1Q1NQ1MO1Q2DQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ2IQ1hQ1XO1Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1aQ1_Q2MO4Q1bO7S2RO8Q1iQ1opB2123pB2124pB2125pB0126pB0129p-0Q10Q2QQ11f1Q1GO2S2SpB1000pB1126pB1129f0Q11Q1<f`O2f`fSO3pB2128O3Q14Q10Q15Q13f_O2Q1BQ13f_O1Q15Q13Q1Bf_Q16Q17O1O2S2TO2S2UO2O3Q19Q11Q16Q17O1Q1Bf\Q16Q17O1O2S2VO2Q11Q2Vf`O2O2S2WQ2BQ13Q1Bf]Q16Q17O1O2S2XfafXp-0p-0Q10Q10Q1LQ1MO1Q1NQ1MO1Q1SQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2EQ1VQ10O1Q1WQ1XQ1XQ1Yf4O6Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2LQ1_Q1eO4Q1bO7S2YO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2EQ1VQ10O1Q1WQ1XQ1XQ1Yf5O6S2ZQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1eQ1_Q2GO4Q1bO7O7Q1hQ1XO1Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1eQ1_Q2OO4Q1bO7O7S2[O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB0129i2:4__p2pB012:p-0p-0Q10Q10Q19f2Q11Q29f1O2O2Q19f4Q11f2Q1?O2S2\O2Q19Q11Q1Bf2Q16Q17O1O2f3O2Q11f3Q2NO2O2pB1000pB1000pB1126pB1127pB1129pB112:f0Q11Q1<fbO2Q11Q16Q17O1Q2CO2S2]fbf^f1fUO6pB2128O5i2;3HLxpB012;Q2WQ11Q15Q13faO2Q15Q13Q2XO2O2pB112;Q19Q11Q1BfaQ16Q17O1O2f\O2Q11f\Q2NO2O2S2^Q2BfcQ1BfbQ16Q17O1O2S2_f]fXf0O5pB012;Q2^Q11Q15fcf]O2Q15fcQ2_O2O2pB112;Q19Q11Q16Q17O1f]O2Q11f]fbO2O2S2`fTf^f0O2pB012;Q2`Q14Q10Q15fdf^O2Q15Q13f^O2O3pB112;Q19Q2]Q11Q2CfcO2O2S2afUQ2Tf0O2pB012;Q2aQ14Q10Q15feQ2TO2Q2UO3pB112;g00TlS2bQ13faQ1Gf[Q1LQ1MO1Q1NQ1MO1Q1RQ10O1Q1TQ10O1Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q2MO4Q1bO7Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2MQ1_Q2MO4Q1bO7O7Q1iQ1opB2123pB2124pB2125Q19Q11Q16Q17O1Q1GO2Q11Q1GQ1GO2O2f0pB2128S2cO5Q19Q11Q15Q13Q1BQ1GQ16Q17O1O2O2faO2Q1DfaQ20O2O2Q14Q10Q1EQ13fbO2Q1GO3pB1000g00VIS2dQ10Q15Q13Q2NO2Q10Q19Q11f0fcO2Q1DfcQ20O2S2eO2Q14Q10Q1EQ13fdO2Q1GO3pB1000pB0122f0Q12g00VeQ13O1O6Q19Q11Q12fbO2Q1DfbQ20O2O2Q14Q10Q1EQ13fcO2S2fQ1GO3pB1000Q1KQ10Q2fQ10Q19Q11Q12fdO2Q1DfdQ20O2O2Q14Q10f1Q1GO3pB1000pB0122f0fbfTO6Q19Q11Q12fcO2Q2eO2Q14Q10fcQ1GO3pB1000Q2bQ13fdfbf^O4Q19Q11Q16Q17O1fbO2Q11fbQ1GO2O2Q19Q11Q15Q13Q1BfcQ16Q17O1O2O2feO2Q1DfeQ15Q13fcO2O2O2Q14Q10Q1EQ13ffO2fdO3pB1000pB1000Q1KQ10Q1EQ13feO2Q10Q19Q11Q16Q17O1fdO2Q11fdQ1GO2O2Q19Q11Q15Q13Q1BfeQ16Q17O1O2O2fgO2Q1DfgQ15Q13feO2O2O2Q14Q10f2ffO3pB1000pB1000pB0122f0fdfVO6Q19Q11Q16Q17O1fcO2Q11fcQ1GO2O2Q19Q11Q15Q13Q1BfdQ16Q17O1O2O2ffO2Q1DffQ15Q13fdO2O2O2Q14Q10fffeO3pB1000pB1000g00XAfcfbO2Q10Q10Q11Q12feO2Q19Q11Q16Q17O1f2O2Q11f2Q1GO2O2S2gQ11Q1HfgQ1IQ1Bf3Q16Q17O1O2O1O2f2O2Q11Q1HQ1|Q1Hfhp,3hexfgf4O2O2O2Q1Hp,1MfgO1f3O2O2pB1000pB1000pB1000i2<2FzpB112<i2=1LpB112=g00YaS2hQ11feQ1GO2Q11p,3hexfdffO2S2ip,3hexfdQ1GO2O2pB1000S2jQ11p,3hexfcQ1GO2Q1Bp,3hexfcfeO2S2kg00Z<S2lQ12g00ZYS2mQ1GfeO2O2O2O2S2ng00[6S2oQ11Q12Q2kO2Q19Q2jQ2nO2p,4HEXFfcfeQ1GO3O3O3Q2jQ2oQ11fgffO2Q11p,3hexfefhO2S2pp,3hexfefgO2O2pB1000S2qQ11Q2iQ1Bp,3hexfdfgO2S2rQ2lQ12Q2mfffgO2O2O2O2S2sQ2oQ11Q12Q2rO2Q19Q2qQ2sO2p,4HEXFfdfgffO3O3O3Q2sQ2hQ11Q12Q2pO2S2tQ19Q11fhQ12O2Q11p,3hexfffiO2p,3hexffQ12O2O2pB1000Q11p,3hexfeQ12O2Q1BQ2pQ2lQ12Q2mQ12fhO2O2O2O2O2p,4HEXFfefhQ12O3O3Q2tg00[QS2ufjQ20O2g00\6S2vQ1DfjQ20O2Q11Q20fjO2O2Q2vQ1DfkQ20O2Q11Q20fkO2Q11Q1HQ1zQ1Hfip,3hexfhfjO2O2O2Q1BQ1HQ1{Q1Hp,1MfhO1fgO2O2Q1HQ1HQ1|fgO2Q1kQ10Q1}Q1~Q20flO2Q21flQ1BQ15Q13Q1BfoQ16Q17O1O2O2fnO2O2O2Q22fkO1Q12n0100000020000O2O2O2f0Q1DflQ20O2g00\PS2wQ1kQ1~Q20fmO2S2xg00\lS2yQ10Q10Q19Q14Q1kQ1~f1f0O2S2zQ2yO3Q1spB1000Q1qQ14Q1kQ1~f2f1O2S2{Q2yO3pB1000S2|Q1sQ14Q1kQ1~f3f2O2S2}Q2yO3pB1000g00]Lf1f0O2f0n2001000000120000000i2>1ypB012>i2?1xpB012?Q10Q10Q2|pB112>pB112?f0Q20fnf1O3i2@1HpB212@O4Q14Q1kQ2yQ2xO3Q2dQ1kQ2yQ1kQ11Q1HQ1zQ1Hflp,3hexfkfmO2S2~O2O2S30Q1BQ1HQ1{Q1Hp,1MfkO1fjO2O2S31Q1HQ1HQ1|fjO2S32Q1kQ10Q1}f0Q21foQ1BQ15Q13Q1BfrQ16Q17O1O2O2S33fqO2S34O2S35O2Q22fnO1Q12n0100000020000O2O2O2pB0120f:g00]lS36Q12Q2mflfmO2S37O2Q2vQ19Q1DQ12Q37O2Q14Q10Q2lQ12Q37O2S38Q37O3O2Q19Q11Q37Q12O2Q14Q10Q38Q12O3O2O2Q2lQ12Q2mfmfnO2S39O2S3:Q10p-0p-0Q10Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q1OQ10Q1OQ10Q1OQ10Q1OQ10Q1PQ10f3O2S3;f4Q1RQ10O1O4f4Q1RQ10O1O4S3<f2Q1OQ10Q1OQ10Q1PQ10f4O2S3=f4Q1RQ10O1O4f4Q1RQ10O1O4S3>O4f1Q1RQ10O1O4Q1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1fQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q1`Q10Q1yO2S3?O4Q1bO7S3@Q2EQ1VQ10O1Q1WQ1XQ1XQ1Yf6O6S3AO7S3BQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q1`Q10Q1=Q1:Q1wO1O1O2S3CO4Q1bO7Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q3CQ1_Q2MO4Q1bO7O7S3DQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1cQ2EQ1VQ10O1Q1WQ1XQ1XQ1Yf7O6S3EO7Q1hQ1XO1Q1gO8O8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127i2A4__x3pB012Ai2B4__x4pB012BpB0129pB012:p-0p-0Q10Q10Q10Q10Q1qQ19Q11Q16Q17O1f3O2S3Ff5O2Q19Q11Q16Q17O1f5O2S3GQ11f5Q1GO2O2S3HQ19Q11Q12f3O2f8O2Q19Q11Q12f4O2S3IQ1Df4f5O2O2pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB1129pB112:f0Q1DfqfrO2Q11fpQ1GO2fofpQ20fqf4fHf_fcO:pB2128i2C3z22pB212Ci2D3H22pB212DO1Q14Q10fmQ1GO3g00^NflfjQ2~p,3hexfkQ1GO2p,1MfkO1Q36Q12Q39O2S3JQ2vQ19Q1DQ12Q39O2Q14Q10Q3:Q39O3O2Q19Q11Q39Q12O2Q14Q10Q3:Q12O3O2O2S3KQ2lQ12Q2mfnfoO2O2S3LQ10Q10Q1LQ1MO1Q1NQ1MO1Q2DQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q1aO4Q1bO7S3MQ1hQ1XO1Q1cO8S3NQ1iQ1jf0f2Q1mQ1nO4S3OpB2123pB2124pB2125pB0126S3PQ10Q1AQ1rpB1000pB1126S3Qf0fofaO2S3RpB2128pB212CpB212Df7Q3JQ3KQ3LQ10p-0Q10Q1LQ1MO1Q1NQ1MO1Q2DQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2FQ2RO7Q1hQ1XO1Q2RO8S3SQ1iQ3OpB2123pB2124pB2125pB0126pB0129p-0Q10Q19f1Q26O2Q2SpB1000pB1126pB1129S3Tf0Q11Q16Q17O1fpO2fpf`O3pB2128pB212CpB212DO1f8Q1GfjQ3JQ3KQ3LQ10Q10Q1LQ1MO1Q1NQ1MO1Q2DQ1TQ10O1Q3NQ1iQ1opB2123pB2124pB2125pB0126S3UQ3QQ3RpB2128pB212CpB212DQ3JQ3KQ3LQ10Q2cpB212CpB212DQ2dQ10fnQ10Q11Q1HfmQ1IQ29O1S3VO2fkO2pB0122f\Q1Gf0O6O5O8i2E2E1pB212EQ11Q1HQ1zQ1Hfkp,3hexfjflO2O2O2Q1BQ1HQ1{Q1Hp,1MfjO1fiO2O2Q1HQ1HQ1|fiO2Q1kQ10Q1}Q2yQ21fnQ1BQ15Q13Q1BfqQ16Q17O1O2O2S3WfpO2S3XO2O2Q22fmO1Q12n0100000020000O2O2O2eQ1~Q20fnO2f0O6pB212@i2F4LOWRpB012Ff0O1Q11Q20flO2Q2ufmQ1BQ15Q13Q1BfpQ16Q17O1O2O2S3YfoO2S3ZO2Q2vQ1DfmQ3ZO2Q11Q3ZfmO2O2Q2vQ1DfnQ3XO2Q11Q3XfnO2Q11Q30Q1BQ31Q1HQ32Q1kQ10Q1}Q1~Q20foO2Q35O2Q22fnO1Q12n0100000020000O2O2O2f0Q1DfoQ34O2Q2wQ1kQ1}Q1~Q20fpO2S3[Q21fpQ1BQ15Q13Q1BfsQ16Q17O1O2S3\O2S3]frO2O2S3^O2S3_Q1lg00_kQ3[Q3^g00`TS3`Q14Q1kQ3[Q1lO3Q14Q1kQ3^Q1lO3Q10Q10Q19Q14Q1kQ2zQ1lO3Q11f2f1O2S3apB1000Q11f1f0O2Q14Q1kQ2{Q1lO3pB1000S3bQ3aQ14Q1kQ2}Q1lO3pB1000g00`of1f0O2f0n2001000000120000000i2G1mpB012Gi2H1npB012HQ10Q10Q3bpB112GpB112Hf0Q20fqf4O3pB212@Q10Q10Q19Q14Q1kQ21f1f0O2S3cQ1lO3Q1Df2f1O2S3dpB1000Q1Df1f0O2Q14Q1kQ21f2f1O2S3eQ1lO3pB1000S3fQ3dQ14Q1kQ21f3f2O2S3gQ1lO3pB1000g00aOf1f0O2f0n2001000000120000000pB012GpB012HQ10Q10Q3fpB112GpB112Hf0fqQ1BQ15Q13Q1BftQ16Q17O1O2O2S3hfsO2S3if1O3S3jpB212@O4O3O4Q14Q1kQ1lQ3_O3Q2dQ1kQ1lQ1kQ11Q1HQ1zQ1Hfop,3hexfnfpO2O2O2S3kQ1BQ1HQ1{Q1Hp,1MfnO1fmO2O2S3lQ1HQ1HQ1|fmO2S3mQ1kQ10f0Q22fqO1Q12n0100000020000O2O2O2pB0120S3ng00aoS3ofpQ1GO2g00bOS3pQ14Q10fpQ1GO3S3qg00boS3rQ3qO1O2Q3pQ14Q10fqQ1GO3S3sQ3rQ3sO1Q11frQ1?O2f0Q14Q10frQ1GO3S3tQ2dQ10fsQ10Q1DfuQ2AO2i2I2L1pB012IfIQ1Gf0O6Q1DftQ20O2Q36Q12Q2mfsftO2S3uO2S3vQ2vQ19Q1DQ12Q3uO2Q14Q10Q2lQ12Q3uO2S3wQ3uO3O2Q19Q11Q3uQ12O2Q14Q10Q3wQ12O3O2O2S3xQ2lQ12Q2mftfuO2S3yO2S3zQ10p-0Q10Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q1OQ10Q1RQ10O1f1Q1OQ10Q1OQ10Q1OQ10Q3;f4Q3=O4f4Q1RQ10O1O4f4Q1OQ10Q1RQ10O1f4Q1QO4S3{O4O4Q1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1`Q10Q1:Q1=Q1=Q1:Q17O1O1S3|O1S3}O1O2S3~Q1_Q1`Q10Q1FO2S40O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q40Q1dQ3~O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q1`Q10Q1:Q1xO1O2S41O4Q1bO7S42Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q41Q1_Q2MO4Q1bO7O7S43Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1^Q1_Q40O4Q1bO7S44Q3AO7S45Q1hQ1XO1Q2HO8O8S46O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB012BpB0129p-0Q10Q10Q10Q10Q11f3f1O2Q1Df2f4O2Q19Q11Q16Q17O1f4O2S47Q11f4Q1GO2O2S48Q19Q3If7O2S49Q11f4Q1?O2S4:pB1000pB1000S4;pB1000pB1000pB1126pB1127pB112ApB112BpB1129f0Q1DfxfyO2S4<Q20fvfxfwf;f3fffjO9pB2128pB212CpB212Di2J3G1bpB212JpB012Ef0O1Q3rQ3tO1Q36Q12Q2mfrfsO2S4=O2S4>Q2vQ19Q1DQ12Q4=O2Q14Q10Q2lQ12Q4=O2S4?Q4=O3O2Q19Q11Q4=Q12O2Q14Q10Q4?Q12O3O2O2S4@Q3wQ10p-0p-0Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q1OQ10Q1RQ10O1f1Q1OQ10Q1OQ10Q1OQ10Q3;f3Q1RQ10O1O4f3Q1RQ10O1O4f3Q1OQ10Q1RQ10O1f3Q1QO4O4O4S4AQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1Yg00cHS4BQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1ag00clS4CQ2MO4Q1bO7O6Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2ZQ2RO7Q1hQ1XO1Q46O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB0129pB012:p-0p-0Q10Q10Q10Q14Q10f0Q1GO3g00dSS4DpB1000Q19f4Q2SO2Q4;pB1000pB1000pB1126pB1127pB112ApB1129pB112:f0Q1DfwfxO2S4EQ11Q16Q17O1fvO2S4Ffufwfvf3fNfefiO9pB2128pB212CpB212Di2K2NEpB012Kf0O1i2L1si2M1en200112L00021112M1112HpB212LQ11fpQ1?O2Q2ufqfuO2Q2vQ1DfqfuO2Q11fufqO2S4GO2Q2vQ1DfrfvO2Q11fvfrO2Q11fwfsO2S4Hf0Q1DfsfwO2fGQ3vQ3xQ3zQ10p-0p-0Q10Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q1OQ10Q1Qf1Q1OQ10Q3>f4Q1OQ10Q1RQ10O1f4Q3;O4S4IO4S4JO4Q1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1fQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ3MQ3AO7S4KQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ43Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ44Q3EO7S4LQ1hQ1XO1Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q2LO4Q1bO7Q2YO7O8S4MO8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB012BpB0129pB012:p-0p-0Q10Q10Q10Q10Q1qQ19Q11Q16Q17O1f1O2S4Nf5O2Q3HQ19Q11Q12f5O2f8O2S4OQ19Q11Q16Q17O1Q1Bf4Q16Q17O1O2S4PO2Q11Q4Pf5O2S4QO2pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB1129pB112:f0Q4<Q11fwQ1GO2S4Rfvfxf{fwf3fOfffjO:pB2128i2N4z115pB212Ni2O4H115pB212OO1Q11Q15Q13fxO2Q3hO2Q36Q12Q3yO2Q2vQ19Q1DQ12Q3yO2Q14Q10Q3zQ3yO3O2Q19Q11Q3yQ12O2Q14Q10Q3zQ12O3O2O2Q2lQ12Q2mfufvO2S4SO2Q10p-0p-0p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10g00e0S4TQ1Mg00ePS4Ug00f<S4VQ10g00feS4WQ10g00gNS4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4XQ4Xg00gmS4YO1O1S4ZO1O1O1O1S4[O1S4\O1S4]O1S4^O1S4_O1O1S4`O1S4aO1S4bO1S4cO1S4dO1O2S4eQ4VQ10Q4WQ10Q4dO2S4fQ4WQ10Q4`O2S4gO3O3g00hLS4hO2S4iQ4TQ1MQ4UQ4VQ10Q4WQ10Q4bO2S4jQ4VQ10g00i8S4kQ10g00iaQ10g00jBQ17O1O2S4lQ4WQ10Q4aO2S4mO3Q4WQ10Q4[O2S4nO3O3Q4hO2S4oQ4TQ1MQ4oQ4TQ1MQ4iQ4TQ1MQ4UQ4VQ10Q4eQ4VQ10Q4fQ4mO3O3Q4hO2S4pQ4TQ1MQ4pQ4TQ1MQ4pQ4TQ1MQ4pQ4TQ1MQ4iQ4TQ1MQ4UQ4VQ10Q4WQ10Q4cO2Q4VQ10Q4WQ10Q4_O2S4qQ4VQ10Q4kQ10Q4lQ4WQ10Q4^O2O3Q4VQ10Q4WQ10Q4]O2S4rQ4WQ10Q4XQ4YO1O2S4sO3O3O3O3Q4hO2S4tQ4TQ1MQ4tQ4TQ1MQ4iQ4TQ1MQ4pQ4TQ1MQ4pQ4TQ1MQ4iQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4iQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4UQ4VQ10Q4fQ4VQ10Q4kQ10Q4lQ4jO3Q4gO3O3Q4hO2S4uQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4uQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4tQ4TQ1MQ4oQ4TQ1MQ4oQ4TQ1MQ4oQ1LQ1MO1O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3O3Q1NQ1MO1Q1OQ10Q1OQ10Q1OQ10Q1OQ10Q1RQ10O1f>Q1PQ10f;O2O4f>Q1OQ10Q1RQ10O1f4Q1PQ10f=O2O4O4f2Q1OQ10Q1RQ10O1f>Q1OQ10Q1PQ10f9O2S4vf6Q1RQ10O1O4O4O4f1Q1OQ10Q1OQ10Q1OQ10Q1PQ10f8O2S4wf>Q1RQ10O1O4f>Q1OQ10Q1RQ10O1f5Q1PQ10f>O2O4O4f>Q1OQ10Q1OQ10Q1RQ10O1f3Q1PQ10f<O2O4f>Q1OQ10Q1PQ10f:O2S4xf7Q1RQ10O1O4O4O4O4Q1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1Yg00j`S4yQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1^Q1dg00kDS4zQ10Q41Q1eO3S4{O4Q1bO7Q2EQ1VQ10O1Q1WQ1XQ1XQ1Yf@O6O7Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q4{Q1_Q1^O4Q1bO7Q2EQ1VQ10O1Q1WQ1XQ1XQ1YfAO6O7O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1eQ1dQ1aO4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q40Q1dQ2JQ10Q1`Q10Q1>O2S4|Q1`Q10Q1:Q1:Q1=Q17O1O1S4}O1S4~O2S50O3S51O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1UQ1VQ10O1Q1WQ1XQ1XQ1YQ43Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1`Q10Q1:Q1>O1O2S52Q1_Q40O4Q1bO7Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q40Q1dQ1`Q10Q1=Q1>O1O2S53O4Q1bO7O7S54Q1hQ1XO1Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1eQ4CQ41O4Q1bO7O8O8Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q2JQ10Q41Q2KO3S55O4Q1bO7Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q55Q1_Q1aO4Q1bO7O7Q1hQ1XO1Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1`Q10Q1=Q4~O1O2S56Q4CQ52O4Q1bO7O8Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ42Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q41Q1_Q1aO4Q1bO7O7Q1hQ1XO1Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1`Q10Q1:Q4~O1O2S57Q4CQ53O4Q1bO7O8Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2LQ1_Q41O4Q1bO7Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q41Q1_Q2OO4Q1bO7O7Q1hQ1XO1Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q57Q1_Q1`Q10Q1:Q3|O1S58O2S59O4Q1bO7S5:O8Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1`Q10Q1:Q58O1O2S5;Q1_Q1`Q10Q1=Q3}O1O2S5<O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q5;Q4CQ2JQ10Q1`Q10Q3}O2S5=Q4|O3O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q5<Q1_Q40O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q40Q1dQ57O4Q1bO7S5>Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q56Q1_Q40O4Q1bO7S5?Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ43Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ44Q2EQ1VQ10O1Q1WQ1XQ1XQ1YfBO6O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q59Q4CQ51O4Q1bO7S5@Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2EQ1VQ10O1Q1WQ1XQ1XQ1YfCO6Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q50Q1_Q5=O4Q1bO7O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2EQ1VQ10O1Q1WQ1XQ1XQ1YfDO6Q2HO7Q1hQ1XO1Q2EQ1VQ10O1Q1WQ1XQ1XQ1YfEO6O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB012Bi2P4__x5pB012Pi2Q4__x6pB012Qi2R4__x7pB012Ri2S4__x8pB012Si2T4__x9pB012Ti2U5__x10pB012Ui2V5__x11pB012Vi2W5__x12pB012Wi2X5__x13pB012Xi2Y5__x14pB012YpB0129pB012:i2Z4__p3pB012Zi2[4__p4pB012[i2\4__p5pB012\i2]4__p6pB012]p-0p-0p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q2vQ19Q1DQ12Q2mf7f1O2S5AO2f>O2Q19Q11Q5AQ12O2f?O2O2Q3dQ1Df8Q1Bf7f4O2O2Q19Q11Q16Q17O1f:O2Q11f:Q1GO2O2Q19Q11fAf:O2Q1Df:f@O2O2Q14Q10f6f<O3pB1000pB1000Q19Q11Q16Q17O1Q1Bf;Q16Q17O1O2S5BO2Q11Q5Bf4O2O2Q14Q10f=fBO3pB1000Q19Q1@Q11f<f5O2O2Q14Q10f?fBO3pB1000Q19Q11Q1Bf6Q16Q17O1O2f=O2Q11f=Q2NO2O2Q11f@f;O2pB1000Q11fBfAO2Q14Q10fCQ1Bf;f=O2O3Q11fCf?O2Q1Df@fCO2Q11fCfAO2Q19Q11Q16Q17O1fCO2Q11fCQ1GO2O2Q19Q11Q12fCO2fMO2Q14Q10fBQ1BfCf@O2O3Q19fPQ11fAfBO2O2Q19fRQ11f@Q1?O2O2fTpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB112PpB112QpB112RpB112SpB112TpB112UpB112VpB112WpB112XpB112YpB1129pB112:pB112ZpB112[pB112\pB112]f0Q11f|fxO2Q11Q1<f|O2Q11Q16Q17O1f{O2Q1DfyfzO2Q14Q10f1Q12O3S5CQ14Q10f1Q2mfwfxO2O3Q15Q13Q1BfwQ16Q17O1O2S5DO2Q15Q13fwO2Q15Q13f|O2Q15Q13Q1BfxQ16Q17O1O2S5EO2Q15f}fwO2Q15f}Q5DO2fwfyQ15Q13Q1Bf|Q16Q17O1O2S5FO2Q15f}Q5FO2Q13f|O1f{fxf|f2f4f9fCfHfIfJf3fLfOfZf[fgfkflfnfoOUpB2128pB212NpB212Oi2^2MApB212^i2_2LTpB012_f0O1Q4Hf0i2`2GEpB012`f0O1n200100000021100010000i2a1opB212aQ4Gf<frfnQ36Q12Q2mfqfrO2S5GO2S5HQ2vQ19Q1DQ12Q5GO2Q14Q10Q2lQ12Q5GO2S5IQ5GO3O2Q19Q11Q5GQ12O2Q14Q10Q5IQ12O3O2O2S5JQ4?Q10Q3UQ3Qf0fsfeO2pB2128S5KpB212NpB212OQ5HQ5JQ4?Q10Q10Q1LQ1MO1Q1NQ1MO1Q2DQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ3MQ2RO7S5LQ1hQ1XO1Q5LO8Q1iQ1opB2123pB2124pB2125pB0126S5MQ10Q27Q19Q4NQ2SO2S5NpB1000pB1126S5Of0fufMO2pB2128pB212NpB212Of`O5Q11Q1HQ1|Q1Hfpp,3hexfofrO2O2O2Q1Hp,1MfoO1fnO2O2g00kgfqQ2mQ1GfsO2S5PQ1IQ3\O1Q22fsO1foQ4>Q4@Q3wQ10Q3PQ3Qf0ftffO2pB2128pB212NpB212Og00mCfsQ4>Q4@Q3wQ10p-0p-0Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q4AQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ2HQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ3MQ2ZO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ43Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ45Q1hQ1XO1Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ3MQ2HO7O8O8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB0129pB012:p-0p-0Q10Q10Q10Q2PQ19Q4Nf4O2Q48Q49Q19Q47Q4:O2pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB1129pB112:f0Q4EQ11fvQ1GO2S5Qfufwfvf5fNfefiO9pB2128pB212NpB212OO2Q19Q11Q16Q17O1Q22fsO1O2Q19Q14Q10Q22fsO1Q1BQ1HQ16Q1=Q17O1O1S5RQ22Q3\O1O2Q16Q17O1O2O3Q14Q10g00nbS5SQ5RQ5PO2Q1HQ5RQ5SQ5RQ2mQ1GQ3\O2O2O2O3O2O2Q3vQ3xQ3zQ10g00o?S5TQ5RQ2mQ1GfvO2O2Q1DQ12Q5RO2S5UQ11Q12Q2mQ1GfwO2O2Q1DQ12Q5SQ5RQ2mQ1GfxO2O2O2pB1000pB1000Q11Q12Q5RO2S5Vg00ogS5Wg010CS5XQ5RQ2mQ1GfyO2S5Yf1O3pB0000i2b2HapB012bQ5VQ5WQ11Q12Q5SQ5RQ5YO2O2pB1000pB112bQ5TQ5RQ2mQ1GQ5EO2O2Q5UQ11Q12Q2mQ1GQ1BfyQ16Q17O1O2O2O2Q1DQ12Q5SQ5RQ2mQ1GQ1BfzQ16Q17O1O2O2O2O2pB1000pB1000Q5VQ5WQ5XQ5RQ2mQ1GQ1Bf{Q16Q17O1O2S5ZO2S5[f1O3pB0000pB012bQ5VQ5WQ11Q12Q5SQ5RQ5[O2S5\O2pB1000pB112bp-0p-0p-0Q10Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q1OQ10Q1OQ10Q3<f4Q3>O4f1Q1OQ10Q1RQ10O1f4Q3{O4O4Q1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ4KQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ3@Q3EO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ3DQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ44Q2EQ1VQ10O1Q1WQ1XQ1XQ1Yf8O6S5]O7Q1hQ1XO1Q1cO8O8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB012BpB0129pB012:pB012Zp-0p-0p-0Q10Q10Q10Q10Q19Q1Af4O2Q19Q3Ff6O2Q3HQ19Q3If9O2Q3IpB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB1129pB112:pB112Zf0Q1Df|f}O2Q11f{Q1GO2Q19Q14Q10Q22f{O1Q1BQ1HQ5RQ22Q5ZO1O2Q16Q17O1O2O3Q14Q10Q5SQ5RQ2mQ1Gf{O2O2Q1HQ5RQ5\O2O3O2fzf{f|Q22f{O1f7fSfjfnO;pB2128i2c8__sat116pB212ci2d8__sat117pB212di2e8__sat118pB212ei2f8__sat119pB212fpB212NpB212OpB212@g010gfsQ4>Q4@Q3wQ10p-0p-0p-0p-0p-0Q10Q10Q10Q10Q4TQ1MQ4UQ4VQ10Q4WQ10Q4\O2S5^Q4VQ10Q4sQ4WQ10Q4YO2S5_O3O3Q4hO2S5`Q4TQ1MQ5`Q1LQ1MO1O3O3Q1NQ1MO1Q1OQ10Q1OQ10Q1RQ10O1f4Q1OQ10Q1Qf4Q1RQ10O1O4O4f1Q4JO4Q1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ4yQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1^Q1dQ4zQ10Q41Q1aO3S5aO4Q1bO7Q3AO7Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q5aQ1_Q1^O4Q1bO7Q3EO7O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1`Q10Q1=Q4}O1O2S5bQ1_Q1aO4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ2HQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ3MQ5]O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ43Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ44Q2EQ1VQ10O1Q1WQ1XQ1XQ1Yf9O6S5cO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1]Q10Q1<O2S5dQ1_Q5bO4Q1bO7Q2EQ1VQ10O1Q1WQ1XQ1XQ1Yf:O6S5eO7Q1hQ1XO1Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q5dQ1_Q1aO4Q1bO7Q2HO7O8O8O8O8O8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB012BpB0129pB012:pB012ZpB012[pB012\p-0p-0p-0p-0p-0Q10Q10Q10Q10Q2vQ19Q1DQ12Q2mf3f0O2S5fO2f4O2Q19Q11Q5fQ12O2f5O2O2Q3aQ2\Q19Q3Ff9O2Q19Q11Q16Q17O1f7O2S5gQ11f7Q1GO2O2S5hQ19Q11Q12f7O2f<O2Q19Q11Q1<f7O2S5if>O2Q19Q5iQ11f7Q1?O2O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB1129pB112:pB112ZpB112[pB112\f0Q11fzQ1?O2Q4EQ5QQ5CQ14Q10f1Q4SO3fufwfzfvf2f4f5fNfefifmO@pB2128pB212NpB212OO2faO9Q11Q1HQ1{Q1HfqQ5PO2O2Q1HfoQ22fsO1O2O2g012Ffrfpp,3hexfqftO2p,3hexfqfsO2p,1MfqO1Q22ftO1ftfsQ3vQ3xQ3zQ10Q3UQ3Qf0fufgO2pB2128pB212NpB212Of;f1f0f<Q3vQ3xQ3zQ10p-0Q10Q1LQ1MO1Q1NQ1MO1Q2DQ1TQ10O1Q3SQ1iQ1opB2123pB2124pB2125pB0126pB0129Q3Tf0Q4FfvffO3pB2128pB212NpB212Of3O?i2g2X2pB212gi2h2X1pB212hi2i3L1vpB212ii2j4L114pB212jQ1}Q1~Q20fqO2S5jQ21fqQ3iO2S5kO2f0O6pB212@i2k3TOUpB012kf0O1Q11Q34foO2Q2wQ1kQ3^Q2yQ10Q10Q19Q14Q1kQ3cQ2yO3Q11f1f2O2S5lpB1000Q11f0f1O2S5mQ14Q1kQ3eQ2yO3pB1000S5nQ5lQ14Q1kQ3gQ2yO3pB1000g013gf1f0O2f0n2001000000120000000pB012>pB012?Q10Q10Q5npB112>pB112?Q3jpB212@O4Q14Q1kQ2yQ3^O3Q2dQ1kQ2yQ1kQ11Q3kQ1BQ3lQ1HQ3mQ1kQ10Q1}Q1~Q20frO2f0O2Q22fqO1Q12n0100000020000O2O2O2pB0120Q1KQ1kQ2yQ3nQ2uftfoO2Q2vQ1DftfoO2Q11foftO2S5oO2Q2vQ1DfufpO2Q11fpfuO2Q11fqfvO2S5pf0Q1DfvfqO2fEQ4>Q4@Q3wQ10p-0p-0Q10Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q1OQ10Q1OQ10Q3>f2Q1RQ10O1O4f1Q1OQ10Q1RQ10O1f4Q4IO4O4S5qQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1fQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ3BQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q1eO4Q1bO7Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1eQ1_Q2MO4Q1bO7O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ4LQ1hQ1XO1Q2[O8O8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB012BpB0129pB012:p-0p-0Q10Q10Q10Q10Q1qQ19Q47f5O2S5rQ19Q3FQ11f3Q1GO2O2S5sQ4OQ19Q4QQ11f5Q2NO2O2pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB1129pB112:f0Q4EQ5Qfvfwfufzf3fNfefiO:pB2128pB212CpB212DO1Q11Q15fxfrO2Q15fxQ5DO2O2Q3vQ3xQ3zQ10p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q4TQ1MQ4UQ4VQ10Q4qQ4VQ10Q4rQ4VQ10Q4nQ5_O3O3O3Q4hO2S5tQ4TQ1MQ5tQ4TQ1MQ5tQ1LQ1MO1O3O3O3Q1NQ1MO1Q1OQ10Q1OQ10Q1OQ10Q1OQ10Q1PQ10f6O2S5uf:Q1RQ10O1O4f:Q1OQ10Q1RQ10O1f:Q4vO4O4f:Q1OQ10Q1RQ10O1f:Q1OQ10Q1PQ10f7O2f4Q1RQ10O1O4O4O4f1Q1OQ10Q1OQ10Q1RQ10O1f:Q1OQ10Q1RQ10O1f3Q4xO4O4f:Q1OQ10Q1Qf:Q1OQ10Q4wf5Q1RQ10O1O4O4O4O4Q1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q51Q1_Q40O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1UQ1VQ10O1Q1WQ1XQ1XQ1YQ5LQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ54Q1hQ1XO1Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q3?Q4CQ1aO4Q1bO7O8O8Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ5:Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ3@Q2EQ1VQ10O1Q1WQ1XQ1XQ1Yf<O6O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ5>Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ5?Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2EQ1VQ10O1Q1WQ1XQ1XQ1Yf=O6Q2RO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ5LQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ44Q2EQ1VQ10O1Q1WQ1XQ1XQ1Yf>O6O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ5@Q1hQ1XO1Q2EQ1VQ10O1Q1WQ1XQ1XQ1Yf?O6O8O8O8O8O8O8O8O8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB012BpB012PpB012QpB012RpB012SpB012TpB012UpB0129pB012:pB012ZpB012[p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q10Q10Q10Q10Q11Q1Bf3f1O2f4O2Q5NQ19Q11f;f6O2Q1Df6f:O2O2Q14Q10f8f3O3pB1000pB1000Q11f9f4O2Q19Q11Q16Q17O1f8O2f=O2Q1Df8f;O2Q11f;f9O2Q19fAQ11f6Q1GO2O2Q5hQ19Q11Q12f<O2fDO2Q14Q10f;Q1Bf<f:O2O3fGpB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB112PpB112QpB112RpB112SpB112TpB112UpB1129pB112:pB112ZpB112[f0Q11fvf{O2Q4<Q4FQ4RQ15Q13Q1BfvQ16Q17O1O2S5vO2Q15Q13fvO2Q15f|fvO2Q15f|Q5vO2fwfxQ15Q13Q5ZO2S5wQ15f|Q5ZO2fzfvf8fBf3fOfYfZf[fffjfkOHpB2128pB212CpB212Di2l2MBpB212lpB012_f0O1Q5pf0pB012`f0O1n200100000021100010000pB212aQ5of<Q36Q12Q2mfpfqO2S5xO2S5yQ2vQ19Q1DQ12Q5xO2Q14Q10Q2lQ12Q5xO2S5zQ5xO3O2Q19Q11Q5xQ12O2Q14Q10Q5zQ12O3O2O2S5{Q5IQ10Q5MQ5Of0fsfcO2pB2128pB212CpB212DQ2dQ10Q15fvfpO2S5|Q10Q19Q11Q3WfsO2Q1Dfsf0O2O2pB0122Q3`Q11Q3YfrO2Q1DfrQ5|O2Q3ofpfuO2Q3pQ14Q10fpfuO3S5}Q3rQ5}O1O2Q3pQ14Q10fqfvO3S5~Q3rQ5~O1Q11Q33ftO2f0Q14Q10frfwO3S60Q1KQ10fxQ10Q11Q2@fvO2i2m2L2pB012mQ3vQ3xQ3zQ10p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q4TQ1MQ4UQ4VQ10Q5^Q4VQ10Q4WQ10Q4ZO2Q5_O3O3Q4hO2Q1LQ1MO1O3Q1NQ1MO1Q1OQ10Q1OQ10Q1OQ10Q1RQ10O1f6Q3=O4f2Q1RQ10O1O4f1Q1OQ10Q1OQ10Q1OQ10Q5uf6Q1RQ10O1O4f6Q1RQ10O1O4f6Q1OQ10Q3;f6Q1PQ10f5O2O4O4O4Q1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q41Q4CQ50O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q41Q1_Q50O4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2JQ10Q1aQ5=O3Q1_Q1eO4Q1bO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q40O4Q1bO7Q5]O7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ43Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1^Q1_Q1eO4Q1bO7Q5cO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q2KQ1_Q5=O4Q1bO7Q5eO7Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ2EQ1VQ10O1Q1WQ1XQ1XQ1Yf;O6Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q50Q1_Q2GO4Q1bO7O7Q1hQ1XO1Q1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1aQ1_Q1eO4Q1bO7S61O8O8O8O8O8O8O8O8Q1iQ1opB2123pB2124pB2125pB0126pB0127pB012ApB012BpB012PpB012QpB0129pB012:pB012ZpB012[p-0p-0p-0p-0Q10Q10Q10Q10Q10Q10Q14Q10f5f2O3Q11f6f3O2Q11Q1Bf2f5O2f3O2Q19Q5gf9O2Q19Q11Q16Q17O1f9O2S62Q11f9Q1GO2O2Q19Q11Q12f6O2S63f<O2Q19Q62f>O2Q19f@Q11f9Q1?O2O2Q11f8f9O2pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB112PpB112QpB1129pB112:pB112ZpB112[f0Q11Q1<f{O2Q11fzQ13f{O1O2Q4<Q4Rfvfwfzf{fxQ5wf3f6f8fOfffjfmfnOBpB2128pB212CpB212Dfsf0O6i2n2E2pB012nf0O1Q3rQ60O1Q2dQ10Q15fyQ3\O2Q10Q11f0fvO2pB0122fWQ3]fDQ3vQ3xQ3zQ10p-0p-0Q10Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q5qQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ4BQ1VQ10O1Q1WQ1XQ1XQ1YQ1[Q1VQ10O1Q1WQ1XQ1XQ1YQ1\Q10Q1aQ4CQ1eO4Q1bO7O6Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ61Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ3BQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ5LQ1hQ1XO1Q4MO8O8O8O8Q1iQ3OpB2123pB2124pB2125pB0126pB0127pB012ApB012BpB0129pB012:p-0p-0Q10Q10Q10Q10Q14Q10f0f1O3Q4DpB1000Q5lQ19Q3Gf6O2Q5sQ19Q63f9O2Q19Q11Q16Q17O1Q1Bf5Q16Q17O1O2S64O2Q11Q64f6O2O2pB1000pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB1129pB112:f0Q4<Q4Rfwfxf{fvf3f6fOfffjO;pB2128pB212CpB212DO1O6pB012Kf0O1n200112L00021112M1112HpB212LfSO4Q15Q13fpO2fBQ5yQ5{Q5IQ10p-0p-0Q10Q10Q10Q10Q1LQ1MO1Q1NQ1MO1Q5qQ1TQ10O1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ61Q1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ3BQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ5LQ1hQ1XO1Q1UQ1VQ10O1Q1WQ1XQ1XQ1YQ4LQ1hQ1XO1Q1ZQ1VQ10O1Q1WQ1XQ1XQ1YQ3MQ61O7O8O8O8O8Q1iQ3OpB2123pB2124pB2125pB0126pB0127pB012ApB012BpB0129pB012:p-0p-0Q10Q10Q10Q10Q5mQ5rQ2gQ4OQ19Q47Q11f4f5O2O2pB1000pB1000pB1000pB1000pB1126pB1127pB112ApB112BpB1129pB112:f0Q1DfufvO2Q11ftQ1GO2ftfufxfsf3fLfcfgO:pB2128pB212CpB212DO1O6O2Q14Q10fqfpO3g014Gfpfnp,3hexfofqO2p,1MfoO1f<fqfnQ5HQ5JQ4?Q10Q5KpB212CpB212DfaQ2dQ10frQ10Q11Q1HfqQ3VO2foO2pB012mf`fqf0O6O5O5i2o3E12pB212oi2p3L2vpB212pQ1}Q5jQ2yO2g015fQ5jO1O6Q5kf0O6pB212@i2q3UNTpB012qf0O1n200100001021100011000pB212ai2r3HIRpB012rf0O1n200100001021100011000pB212ai2s3HN1pB212si2t3LIPpB212ti2u2HMpB212ui2v3HRppB212vi2w3LE2pB212wpB212wi2x4LE15pB212xpB212xpB212xi2y4GE2'pB212yi2z3GE2pB212zpB212lpB212^i2{2SVpB212{i2|3M15pB212|pB212Ji2}3G1apB212}i2~3L1RpB212~pB012JpB012}f1f0O2n2001000010121000000pB012@pB012~f1f0O2n2001000010121000000pB212@i303G2bpB2130i313G2apB2131i323L2RpB2132pB0130pB0131f1f0O2n2001000010121000000pB012@pB0132f1f0O2n2001000010121000000pB212@i333RRYpB0133i343HL2pB0134i353HWipB0135i363EL2pB0136i373EL1pB0137i382RRpB0138i393GV1pB0139i3:3GEQpB013:i3;2HtpB013;i3<2HvpB013<i3=3G21pB013=i3>3G11pB013>i3?2B2pB013?i3@2B1pB013@pB012<i3A1cpB013Ai3B2WipB013BpB012mpB012Ii3C1rpB013CpB012Hi3D3taupB013Di3E1vpB013Ei3F2a2pB013Fo").
Qed.

Lemma excess_ov : forall i0, In i0 Lv -> 15 < dp i0 ->
  540000 * zsum (fun c => W c * hex c (zt_len z c)) 0 (Z.to_nat E) <= g_W g * (540 * SM + 2000 * E).
Proof.
  intros i0 Hi0 D0. pose proof nLv as NL.
  assert (W0 : forall i, In i Lv -> 0 <= wt i) by (intros i Hi; pose proof (leaf_facts i Hi); lia).
  assert (FIBd : forall i, In i Lv -> wt i * fib (dp i + 1) <= g_W g).
  { intros i Hi. apply Lv_in' in Hi. destruct Hi as [P L]. pose proof (fib_bound g GG i P). lia. }
  assert (OV : exists i, g_pos g i /\ g_leaf g i = true /\ zt_ML z < g_depth g i).
  { exists i0. rewrite ML15. apply Lv_in' in Hi0. destruct Hi0 as [P L]. auto. }
  destruct c1h_ok as (C1OK & C1T & B1). destruct (Kx_ok i0 Hi0 D0) as [K1 KC].
  destruct (repair_profile c1h (Z.of_nat (length Lv)) Kx C1OK C1T ltac:(unfold Kx; lia) KC K1 ltac:(lia)) as (OK2 & T2 & KR2 & v & tau & Hv & Ht & NB & LOW & AV & STEPS).
  remember (repair 15 c1h) as a2 eqn:Ea2.
  assert (B2 : forall b, 0 <= a2 b) by (intros b; apply (proj1 (OK2 b))).

  assert (HL : forall b, 1 <= b <= 15 -> cnt (fun j => lnz j =? b) Lv = a2 b).
  { intros b Hb. rewrite Ea2. unfold lnz. rewrite <- (g_hist_cnt z (fun i => zt_len z (g_code g i)) b). rewrite (zo_len_hist z ZOK b) by (rewrite ML15; exact Hb).
    rewrite ML15. apply d_repair_ext. intros x. rewrite (g_hist_cnt z). reflexivity. }

  assert (LR : forall i j, In i Lv -> In j Lv -> wt j < wt i -> lnz i <= lnz j).
  { intros i j Hi Hj Wij. apply Lv_in' in Hi. apply Lv_in' in Hj. destruct Hi as [Pi Li], Hj as [Pj Lj]. unfold lnz. exact (zo_len_rank z ZOK OV j i Pj Pi Lj Li Wij). }
  pose proof (leaves_nodup g) as ND.
  assert (NR : nR Lv = Z.of_nat (length Lv)) by reflexivity.
  assert (G11 : Gs c1h 1 = Z.of_nat (length Lv)) by (rewrite Gs_1; exact C1T).
  assert (G21 : Gs a2 1 = Z.of_nat (length Lv)) by (rewrite Gs_1; exact T2).
  assert (GEQ : forall Lx, 1 <= Lx <= v -> Gs a2 Lx = Gs c1h Lx).
  { intros Lx HLx. rewrite (Gs_prefix a2 Lx), (Gs_prefix c1h Lx) by lia. rewrite G11, G21.
    rewrite (zsum_ext a2 c1h); [reflexivity|]. intros b Hb. apply LOW. lia. }
  assert (GV1 : Gs a2 (v + 1) = Gs c1h (v + 1) + tau).
  { rewrite (Gs_prefix a2 (v + 1)), (Gs_prefix c1h (v + 1)) by lia. rewrite G11, G21.
    replace (Z.to_nat (v + 1 - 1)) with (S (Z.to_nat (v - 1)))%nat by lia. rewrite !zsum_snoc.
    replace (1 + Z.of_nat (Z.to_nat (v - 1))) with v by lia. rewrite AV.
    rewrite (zsum_ext a2 c1h) by (intros b Hb; apply LOW; lia). lia. }
  pose proof (Gs_mono c1h (v + 1) 15 B1 ltac:(lia)) as M15. pose proof (Gs_nonneg c1h 15 B1) as P15.
  pose proof (Gs_mono c1h 1 v B1 ltac:(lia)) as M1v. rewrite G11 in M1v.
  pose proof (Gs_step c1h v ltac:(lia)) as SV.
  assert (V7 : 7 <= v).
  { destruct (Z.lt_ge_cases v 7) as [LT|GE]; [|exact GE]. exfalso.
    assert (P9 : 2 ^ 9 <= 2 ^ (15 - v)) by (apply Z.pow_le_mono_r; lia). change (2 ^ 9) with 512 in P9. lia. }
  apply (bound_from_leaves (fun i => if (Gs c1h 15 <=? rank Lv wt lnz i) && (rank Lv wt lnz i <? Gs c1h (v + 1) + tau) then sz (lev c1h (rank Lv wt lnz i)) else 0)
           (Tc c1h v + tau * sz v)).
  -
    intros i Hi. pose proof (leaf_facts i Hi) as (Wi & Di & Li & Ci & Wc).
    pose proof (rank_range Lv wt lnz ND i Hi) as RR. rewrite NR in RR.
    pose proof (rank_rarity Lv wt lnz ND kap (g_W g) kap_range W0
                  ltac:(intros j Hj; pose proof (FIBd j Hj); pose proof (Z.mul_le_mono_nonneg_l (fib (kap j + 1)) (fib (dp j + 1)) (wt j) (W0 j Hj) (fib_mono (kap j + 1) (dp j + 1) ltac:(pose proof (kap_range j Hj); unfold kap in *; lia))); lia) i Hi) as RRY.
    pose proof (lev_hlam Lv wt lnz ND LR ltac:(intros j Hj; pose proof (leaf_facts j Hj); lia) i Hi) as EL2. unfold hlam in EL2.
    rewrite (lev_ext (fun b => cnt (fun j => lnz j =? b) Lv) a2) in EL2 by exact HL.
    apply (per_leaf a2 v tau (Z.of_nat (length Lv)) (rank Lv wt lnz i) (lev c1h (rank Lv wt lnz i)) (lnz i) (wt i) (cd i) (g_W g) B1 B2 G11 G21 ltac:(lia) Ht GEQ GV1 ltac:(lia) eq_refl (eq_sym EL2) Wi Li RRY).
  -
    intros i Hi. destruct (_ && _); [|lia]. pose proof (rank_range Lv wt lnz ND i Hi) as RR. rewrite NR in RR.
    pose proof (lev_range c1h (rank Lv wt lnz i) B1 ltac:(rewrite G11; lia)) as [LR1 _].
    destruct (Z.eq_dec (lev c1h (rank Lv wt lnz i)) 15) as [E15|N15]; [rewrite E15; unfold sz; cbn; lia|].
    pose proof (sz_facts (lev c1h (rank Lv wt lnz i)) ltac:(lia)). lia.
  -
    rewrite (sum_by_rank Lv wt lnz ND (fun r => if (Gs c1h 15 <=? r) && (r <? Gs c1h (v + 1) + tau) then sz (lev c1h r) else 0)).
    rewrite NR, <- G11. rewrite (block_sum c1h (Gs c1h 1) v tau B1 eq_refl ltac:(lia) ltac:(lia)). unfold Tc. lia.
  -
    pose proof (Tc_nonneg c1h (Z.of_nat (length Lv)) Kx C1OK C1T ltac:(unfold Kx; lia) K1 ltac:(lia) v ltac:(lia)) as T0.
    assert (SZ : sz v <= Z.of_nat (length Lv) - 2) by (unfold sz; lia). pose proof (proj1 (sz_facts v ltac:(lia))) as SP.
    assert (C15 : c1h 15 <= Z.of_nat (length Lv)) by (rewrite <- C1T; apply (zsum_ge_point c1h 1 15 15); [intros; apply B1 | lia]).
    pose proof (ar_total (Tc c1h v) tau (sz v) Kx (c1h 15) (Z.of_nat (length Lv)) T0 STEPS SZ SP ltac:(lia) KC C15). lia.
Qed.

Theorem tree_excess_gen : 540000 * zsum (fun c => W c * hex c (zt_len z c)) 0 (Z.to_nat E) <= g_W g * (540 * SM + 2000 * E).
Proof.
  pose proof nLv as NL.
  assert (W0 : forall i, In i Lv -> 0 <= wt i) by (intros i Hi; pose proof (leaf_facts i Hi); lia).
  assert (FIBd : forall i, In i Lv -> wt i * fib (dp i + 1) <= g_W g).
  { intros i Hi. apply Lv_in' in Hi. destruct Hi as [P L]. pose proof (fib_bound g GG i P). lia. }
  destruct (existsb (fun i => 15 <? dp i) Lv) eqn:OVF.
  - apply existsb_exists in OVF. destruct OVF as (i0 & Hi0 & D0). apply Z.ltb_lt in D0. exact (excess_ov i0 Hi0 D0).
  -
    assert (NOV : forall j, g_pos g j -> g_leaf g j = true -> g_depth g j <= zt_ML z).
    { intros j Pj Lj. rewrite ML15. destruct (Z_lt_le_dec 15 (g_depth g j)) as [D15|D15]; [|exact D15]. exfalso.
      apply Bool.not_true_iff_false in OVF. apply OVF. apply existsb_exists. exists j. split; [apply Lv_in'; auto | apply Z.ltb_lt; exact D15]. }
    apply (bound_from_leaves (fun _ => 0) 0); [| intros; lia | rewrite lsum_zero; lia | pose proof E0; lia].
    intros i Hi. pose proof (leaf_facts i Hi) as (Wi & Di & Li & Ci & Wc).
    assert (EQ : lnz i = dp i).
    { unfold lnz. apply Lv_in' in Hi. destruct Hi as [P L]. exact (zo_len_noovf z ZOK NOV (g_code g i) i ltac:(split; [exact P | split; [exact L | reflexivity]])). }
    rewrite EQ. apply (ar_plain (wt i) (g_W g) (hex (cd i) (dp i)) (M (cd i))).
    apply HR1; [lia| lia |]. exact (FIBd i Hi).
Qed.
End TreeX.

Theorem tree_excess_L (z : ztree) (F : Z -> Z) (Fl : list Z) :
  tree_facts z 286 15 F Fl -> g_W (zt_g z) < fib 24 ->
  540000 * zsum (fun c => ffreq F Fl c * hexL c (zt_len z c)) 0 (Z.to_nat 286)
  <= g_W (zt_g z) * (540 * 1602 + 2000 * 286).
Proof.
  intros TF HW. exact (tree_excess_gen z 286 F Fl hexL MofL 1602 TF ltac:(lia) HW hexL_facts hexL_rarity MofL_nonneg MofL_sum).
Qed.

Theorem tree_excess_D (z : ztree) (F : Z -> Z) (Fl : list Z) :
  tree_facts z 30 15 F Fl -> g_W (zt_g z) < fib 24 ->
  540000 * zsum (fun d => ffreq F Fl d * hexD d (zt_len z d)) 0 (Z.to_nat 30)
  <= g_W (zt_g z) * (540 * 2114 + 2000 * 30).
Proof.
  intros TF HW. exact (tree_excess_gen z 30 F Fl hexD MofD 2114 TF ltac:(lia) HW hexD_facts hexD_rarity MofD_nonneg MofD_sum).
Qed.
