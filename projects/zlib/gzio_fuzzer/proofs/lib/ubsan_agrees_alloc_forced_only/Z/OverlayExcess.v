(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: copied from projects/zlib/compress_fuzzer/proofs/lib/plain_halts_any_exit/Z/OverlayExcess.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff2.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff3.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff4.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayTF.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayTrees.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayBlock.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayDamage.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_OverlayExcess () := KReplay.lz_vm "#$,TI47Corelib7Numbers7BinNums1Z00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libNubsan_agrees_alloc_forced_only1Z<OverlayIface4histI:!t%j=!t%&Excess8Repair154RINV00C56Stdlib6ZArith6BinInt1Z2lt!sB<3addK!v7?2!sD=8positive03C!uY~ir155rnext!wjl!t419levels_ok!y9,4Init5Logic2eq!y5oRefDeflSafeZ4zsumK!tC19Datatypes3nat!wF/!sE71!xH=mul!sC=pow!xGG2!sh=sub!shG!to=2le!w6:x00!s@83and00!zm@1!zH~!zH$2Rm!t1~!t1%Tc!{Pz2szC!vw75proj1!wT9or00!uh~!uh$9Rm_nonneg!yD<>pow_pos!sN&!tz84True!#5_=:pow!sf&!|d<4list01I4!sj&9micromega:ZM!s1';!t#%!v$$!zj4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE!#72<!v>%1!sF<6option02!wG<8B!uI&C!z8@CZ!sT$Checker_soundK!#:T:1!x>=bool!#6I-!sF81!tZA=!tZ0C!{-<4find!#3I~ir159Tc!#3I&!#>dypow15_pos!{$F3!#3fA2K!vx@!#3f/2!z~D5Psatz06!sOK5!sOK7!sOK!trL4!|t>3Pol!|R/!#=u53!t6K3!t6C2!sGC3!wiN!#3i6!#7k+3!sD@!#63F!#5<E7!vV>N!wfF3Op2!t6G4!sIE!#6HE5!t^I5!#=a;;lt_ge_cases!~Oz5rstep!#O~x8rep_find!uW<6to_nat!#K>z!tI?3leb!tFy<zsum_pos_has!uq=of_nat!#:;A!#Ka<6leb_le!#;]9x!#:u7;ZifyClasses7rew_iff!#Mq=ax!sjB9and_morph!#H?78iff_refl!smB5mkre!sKC6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t`Eapp!#??;3nat!#E=7!t6+@!xL%_!{F%_eq!w,<8max_spec!#5xE6!w,89False_ind!sE86eq!sB$!{Rx6!{R$!#V7y;!t'$!#@~q!t008zind_le!#Tn<;le_gt!#7%q!#355ind_ge!#QT85!xO$!#QW~!#QW%max_level!#3\73and01!~H9!yz%_r!tq~!tq$8rstep_okK!#bM~!#bM'!#\g=eqb!~2=eqb!~2$!#3H;7reflect00!vn83no!#a>{!v`%get!#3wE7!x>~!x>%Rm_inner!ud{find!wQ$!#8@A;!#;U%_rev!uk~!uk$7Rm_zero!t6~!t6$=deepest!~2%!x9~!x9+touch!#@A<eq_d!{{46Specif7sum!#T^$!xyz8sz_facts!#LaM3!~AAref!vu~!vu&Tc_split!t7z5TreeX3c1h!#eezG!#L&z3lev!#L$x3fib!#4@zlev_rangeC!#Iq;and!#9S<3lt!tj{7Gs_mono!t,~!#P|o!t,16lev_eq!t+z5Gs_16!};~eX3HR1!#nx<2!#IT;sym!#P5@g!#?3z6ar_low!{0<?andb_true_intro!tu>tb_l!tu{5ar_X2!#9N{lack54!#:Vz:ar!#<F$ed!v]Age!uX{ar_plain!#Az'4Bool!s'$<!xP$false_r".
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
  ltac2:(KReplay.run1z (kr_t_OverlayExcess ()) [] "#1n7p%1p%2p%3p%4p%5p%6p%7p%8p%9p%:p%;p%<p%=p%>p%?p'2p'3g0000S10g000Ng001iS11f1f0O2Q11f2f1g003PS12f3p,1K!s=$g003lS13f4g004IS1!s-$gS15O1O2S16g005LS17f3O1O2pB1000f0g0072S18f6O1g008SS19Q!tI$8mS1:f7Q14Q15!sC$:HS1;Q!s%Lg00:gS1<O1O1S1=O1S1>O1S1?O1S1@O1S1AO1S1BO1S1CO1!s$/S1DO3p,2nlO3Q!t_$Q1:!te%;FS1Ef9f0!ta$;cS1FQ!ub$<@S1G!ty$O1S1Hg00<eS1I!sC%=BS1JQ!s%&!sI&KO1S1LO1S1Mf0O2O2S1NO2i201bpB0120!uq'Q1DO3Q1IQ13Q1FQ1HQ1MO2S1O!wC%S1Pf9O2O3g00=gS1Q!sQ%p,1K!sh'O2S1Rf:O2f9Q1MO1O2g00>CS1S!uQ$0Q!s/'g00>]S1TQ1TQ1Q!se'f!sg$UQ1Qf1!s:$GQ!u4%VO1S1WO2S1XO2S1YQ!s`40O2S1ZQ1Qf0p,2c1f1O1!ub%[!sS+g00?8S1\g00?VS1]f<!t?%^O2!sq$^!uG$!uo%IQ1Mf!sh&_Q1HO2S1`O2O2!sq$0!s+$ZQ12f0f!sJ$aO2S1b!x2%f>f1O1!tU,3!zC%pB1!w3$T!sL&<f1O1Q1I!sO+!u;%cO3!sJ,=!w&%g00A9S1d!sX%E!{5$B\S1e!u],fQ1^O2O3!u@$3Q1_!wZ,!yw%2S1gO2!s$,i213tau!xq$1O2i221v!s3$!u[$!ww3!ta$!w>%!vo,Q1\Q1]f=!ve%h!ve&hQ!vH1!v4'?!v4H=!uZ%!u|0>!u|$fQ1h!uX%!u>0!u7'!u2%Q12f=!#33'Q13f>!v#,Q17f=!~t/!uXK?!uX%i!uX&i!uX:A!uXH?!uX6@!uX'i!uX>!ty1!{e0!xq$jQ1Qf2Q!|7%kO2S1l!sP'!|$/2!yI%!uZ3@!sk%m!uZ&m!{s3!tY$S1n!{s$O!{p83!s=%!uH$B!v&H@f2!{j-2!{j%!v7/A!#4>&d!sP%Ef0Q1e!u:,m!{Z/n!{Z4!ve5Q12fA!y70B!y71A!y74!w334O2S1oQ1Qf4!w3&pO2S1q!w374!w39B!sk%r!w3&r!w334!w3%s!w3>5O2S1t!w6+D!w6HBf4!w6-4!w65C!w6,4!w6-!u=+r!w6/s!#3j5u!w9/!vZ5!u+$vQ1Qf5!vZ&wO2S1x!sP'!#8K$!tm%5!vZ9C!sk%y!vZ&y!vZ35!vZ%z!vZ>6O2S1{!vZ+E!vZHCf5!vZ-!#:M%!vZ/D!vZ,!sP$Ef1Q1e!u=,y!vZ/z!vZ6|!vX/2fE!ze0F!#<S-}Q17fE!zh1!w-07O2S1~Q1Qf7!w-%20!vh,!zz%!u>%8!w'9Ff8O2S!#3|$QQ21!w'38!w'$22!w'>9O2S23!w'+H!w'HFf8!w'-8!||%!w'/G!w',!sP$Ef4Q1e!u=+21!w'-22!w'524O!z]4!zN%!tA%9!v-9G!uE%5!v-&5!v-39!v-%6!v->:O!#5t+I!v'HGf9!v'-9!|M%!v'/H!v',!sP$Ef5Q1e!u:+25!v'/6!v'67!v%,2fI!z-0J!z--28Q17fI!z-4!yw%!tm%;!vW9Jf<O2S29!vW&9!vW3<!vW%:!vW>=!vW-L!vWHJf<!vW-<O1!zn$!vW-K!vW,!sP$Ef8Q1ef<!vW'9!vW/:!vW6;O!#594!uf$Kf=O2S2<!uf&<!uf3!uC$S2=!uf>>!uf-M!ufHKf=!uf-=O1!#Hw$!sG,L!uf,!sP$Ef9Q1e!#AC$O2Q2<!uf/=!#<59Q12fM!y:0N!y:/>Q17fM!#4B6!v7$Mf?O2S2?!v7&?!v73?!t1%!v4<A!v4-P!v4HNf@!v4-@O1f<!v41O!v4,!sP$Ef<Q1ef@!{0']!si$2!#7]-!u#-!s@$!vI<!u53B!u5-Q!u5HOfA!u5-AO1!yR$!u5-P!u5,!sP$Ef=Q1e!#@O$!u5%O!vT%!u58AO2S2@!u8:Q12fQ!xY0R!#A\0QO!#A\5!ua&D!ua-S!uaHRfD!ua-DO1!v{$!ua-S!ua,!sP$Ef@Q1efD!ua,R!tE%!ua8DO2S2!uf$B!ud:!t6+fE!tW-EO1!v_$!tW-T!tW,!sP$EfAQ1e!#<y$!tW%SfE!tW<!s@$S2C!tT6Q12fU!w80V!|k/DQ17fU!w;1!t_$UfG!u$-GO1fC!u$1W!u$,H!u$%DQ1efH!u$,VfH!u$<!s@$!t}8!t-'X!t-,I!t-%EQ1e!#8{$!t-%WfI!t-<I!t-8Q12fY!v'0Z!v'/EQ17fY!v'6Z!tZ,K!tZ%GQ1efK!tZ,YfK!tZ<L!wd%F!t]8\!t]'0g00D6S2G!#51$f]f0!td%Hg00DQS2I!{l$!|=/2Q!#Yq&!tv&^f1O1Q1\!{v'fV!sk$3!#Z-&0Q2H!|2%g00DkS2Jf]fOf0g00FUS2K!u&$MO2S2L!t+$\!#WH$2M!#6m&M!tE&\Q1O!vD'!s+%S2N!sK'!sY$Og00G=S2Pg00GYS2Q!t&%f!t\%000i232Ha!th$3S2RQ2OQ2P!si'!t'+S2S!u#$3S2TQ!to&!vs$QO2S2UO2Q!tk,!s>$RO2S2V!tu,!wN-SO2S2WO2S2X!u21!tJ&!tr&!sR$TO2S2Y!t|,!tv%!ts1!t%$2YO2S2Z!sw-123!x<%H=S2[g00H]S2\O1g00IIS2]Q!s3'iS2^Q10f!xT$_g00JGS2`Q1!#`%$JeS2ag00KIS2b!s;'L4S2cg00LSS2dQ2dg00M3S2eg00MSS2fQ!sQ&Q2cQ!sG$Q!sB$N7S2g!sB;[S2h!u#%OFS2iQ1!yz-S2jg00OiS2kg00PPS2l!sF$5O2S2mO4g00Q3S2nO7S2oQ!t29Q!t,$Q2mQ2kQ!t-&!wL$pO4Q!sa%qO7S2rg00QSS2sQ2dO1Q2rO8S2tg00R5!s},eO2S2ug00RWS2vf0f2g00SIS2wg00ScS2xg00TCS2yO2S2zQ19Q!s9%c!#_8$Q2yO3dg00UO!tW$\f1O3S2{O4S2|i244__ffpB2124i258__varmap!s8$5i265__wit!s5$6i274__x1!y2$7S2}!#:N,Qf!u\'~O2S30Q1Y!y7-7S31f0fTfLO2i287__arith!s}$8i296__sat2!s6$9i2:!s6%3!s6$:i2;!s6%4!s6$;i2<!s6%5!s6$<O4!#AS+]fOO2O2g00UnfPQ2LQ2NQ2RQ!|[+2VO2S3!|T-2W!|J+!{<0000S33!|86UO2S34!|83S35!|;634O2S36!|;1S37Q2}Q!v0$UfMO!um%8!us%!ui%!u_%!uU&2!sy'dfPO!#g1$WXfQ!uS7W!~~/2Y!uP+!tQ0!~_9!v6$8!~_F38O2S39!uJ1p-!#6l$[!~K$Q!~S&Q2_Q!~?&Q2a!|:9!}y;Y9S3:!sB7f3O6S3;Q!|S$3<Q!|N+!}CLMO2S3=!}C&O8Q2uQ2|!{j%!{^%!{U%!{M%i2=4__p!{[%=!u^&1Tf1Q!{P%>!#k+%M!v/07!s+$=f0!vY$!#3d$fVO2fVfNO3!x_H!s[%!#6t&!z4$?O2!xd7Y!xd/34!xd,9!xdDWO2S3@!xdG@O2S3A!xd4!v/'!s%0g00Y]S3BQ2\g00Z=S3Cg00ZiS3D!sD%[RS3E!s1%\;S3F!#7&&G!s%R5O1O1S3GO1S3HO1S3I!#rv0!#r~'3JO1S3KO1O2S3LQ!tK$Q!t\'\dS3M!tQ$AO2S3Ng00]MS3O!sD%^6S3P!s1&W!#8u&3QQ!sY&!v6$RO3S3SO3S3T!s|%!t0'!sJ%=O2S3U!s4'BO2S3VO3!sP'VQ3UO3O3S3WO3!s=,!sg%!tz+TQ3T!sE5!vX%!x4$X!sP-!t7%CO2S3Y!s[;!w5$!v1$1O2!sb4>O2S3Z!t^A!sP%<O2S3[!sP<g00_5S3\!s1&^S3]!s]$J!x/$!#v\'3^O1S3_g00`?S3`!sh$P!tv'!w:&aQ15!s<'\O2O4S3bO3O2!v^&!u[93J!sc%c!s?'\!s+$!tS%G!tV'!tS&dO1S3eQ!s}%S3f!uZ'?O2S3g!t35!s{+fQ!vK7!w/+!u]'!w/,YQ!x\7X!sE-!sv6Y!u`$!u^:e!t,2!wY=!z1$!sE?ZQ!zI@Z!tk8!v&+U!sdAU!tJ+!s?2[!s}&!s$Eg00``S3hO2!#9h&O3Q!#E?+aLS3i!sy$!s+4!#EW$6O2S3jf6g00ajS3kQ10O1O4f6Q!s20!sX-2O2S3lf6!s5&5O2S3mO4O4f1!t41!sf%!sO+4O2S3n!su4!yt$o!t>/O4O4!#;rC!s=:!#;??!#;9$\O2S3p!#;J,HO2S3q!#;J%!#<2+a!#<|9bH!s?7O5!#<lH!tH$g00bl!s4$qg00cOQ1LO1O3S3r!#<x'O8!tXB!ubBj!uW$!#I$$VO2S3s!uWI!u4F!s}&3IO2S3t!s}g2mg00cmS3ug00dTS3v!#5y$e7S3w!t:$tg00eZS3x!sU$!uM%JQ!#4S$yO2S3zQ!s[$Q3sQ2j!|%%!tv'_O2S3{O3!txKf!v6[3{!t1+!sS@{!sS$!t}'3q!ti+!tky!xz%3z!tk'!#Dz98O6S3|!tQ\!s|:9O6S3}!toB!wn%eO2!yt$!#P&'3~!t\/!zVFm!s`'40O8!s$/!#FVB>4__x!#}d$>i2?4__x!#Y/$?i2@4__x4!s4$@i2A4__x5!s4$Ai2B4__x!sl%B!#G<$i2C4__p!sr%C!#DD:Q2OQ2S!#Ea%1v!#[=%7O2S41!#Zn%!$5L%f8!#q9%I!$8^+O2S42O2O2f6!#_~&41!#w>%If8!#ig0~f;!s0$f=Q20O2Q41!#G--!s+D!#I6&>!s+$?!s+$@!s+$A!s+$B!#IT$!s+$C!#IZ0WO2Q1QfS!#a}$W!#]N$dfWO1Q3AQ1]fefWO2fSfWfff3f5f6f;fGfKfOO?!#J5@!vN&aO2ei2D2H1!s=$Di2E2H0!s2$Ei2F1H!s1$F!sT&^!#JP132Q33Q35Q37!wj33BQ2\Q3C!#=M&Z!s/'!#A9$;Q1<!wL%3Q3[O3S44O3Q!#<r8!#;Y74!s6'nf4!#;>-S45!#<32of2!#<x,!sT-S46!#;mE!},E1JQ3GO1S4!z<$8g00f=S49!}K'dO2S4:!#69`!~y:6O6S4;Q!~D1!#:3V!#6H$wQ10Q4:Q2jO3Q48O3!~q0!t0,o!~qG!~i%!~a%!~Y%!#RS0!s%+2f2f!xy$<Q1Tf5Q1pO2S4=!z2$!}v$3!}l/>f4O2f2!#R5/f3O2S4?!}4R!#SV1UO2S4@fUfdp,1KfcQ1MO1f7fMfYO8!|[F!sm&^!$AY+fdS4A!#\9%_fQO2S4BO2Q2I!#SX%!s4$1QQ4B!#KH$!sA-1]f`fRO2S4C!sJ&C!sJ$!#k>%b!v0/Dg00gIS4Efag00hfS4Fg00jES4G!tZ$S4HfaQ1WO3O2O2f0!t1,afSO2S4IO2Q!tw&!$E}%jeS4Jg00l@S4!$D5'fc!#jr$O1i2G1l!x<$GQ13fT!t\/LQ4!$+;$WfTO2O1O3S4M!ul0M!uH&M!ul5:!z?$JQ!tC-d!tC'!t>,U!t>/N!t>,U!t>'O!t0&O!vR&!$<O,3!#{E'!t-&e!#m?%4PQ12fW!#m#$O!#9s$0!vM/!tj6e!tj22D!t[,V!t['Q!xz$l]!se$!sb,f!sb%!uL,W!uL/R!so,WO2O1S4Sf0O4!$>j63fX!s`/T!$N#$!u/$3Q4Tg00n@S4U!sw,X!th$1!u^%S4V!#s;%2x!tp2g!v8'W!ts%f0O1Q2yO3!tN'!tK$Y!tK/Xf0O2S4Y!#yh$!s9$ZO2!t+8i!t+'[!t+&1O1g00n`S4!#q7'i2H1i!}b$HO2O2i2I1!#oY$IO!$Am3!tC&!uk$XQ!uf/Y!v_%]!ui'!uf,4W!uF22E!u7%^Q!u--!u'0!vW$S4_Q!tt,!to,!tj%!z-Ah!un'`Q12fZ!z-7!xL1[!w#/a!xL1a!u_0[!xG/!u\-[!w|5\!s{/b!s{$!uh9k!uh%!ue8!tu,4bf!#vQ$f1!tf$b!tf0\!tf:!t4,j!t4&!tv4]!tv/c!us%a!tv7l!tv<!wUAl!wU%Q12f^!wR7!tW'^!tW/df3!sY%3!ud$d!ud0^O2S4eO1S4fO1S4gO2S4h!up<m!$Bc$!up5`!t?/i!up%t!up7o!up>!t?6n!$@H$!t?5a!t?/j!t?%{!t?7p!t?:!w/Ap!{^'kQ12fb!w27!t757!ty9d!ty/l!ty$!$?y&!sh1s!ty<!|u+!sY&!$]7%!t9%Q!#?x&m!s[%S4nQ1Q!$]Z&!sX'!sJ$!sX$S4o!sO'pQ4oQ1Qf3f2!#iT&g00o@!sc%S4qf1n20010!s#$12!s-%0i2J1m!v&$Ji2K1n!s1$K!tu&4n!u+$J!s+$K!$$S+fsf:O1f!$%m&!s;/O2g00o`S4r!wY>u!{b,g!wV1f;g010:S4s!w;,f!w;/tf;O2S4uQ12f;!{k$t!{k0fO2S4vO1S4wO1S4xO2S4yO2S4z!zU%!s`0g010aS4{Q1\Q4v!tV%O2S4|g011>S4}Q4uQ4z!s[1Q10f0i2L1x!u%$L!vG${Q1\f0!u<&LS4~Q!tS$50O1S51O2S52O2g011gS53Q4uO1g012ES54!vE'2!s~$!sy'2!s=&53Q12!x1&55O1i2M1y!sK$M!t9&56f;f;Q2wQ10f;O2Q4yQ52g012jS57!t+'!s%/3!t80!s19!{]%0!s}%g01!#h}%0g0143Q13!ta%O4!uh&J!yM%S58!wV$t!s^%Q4tO2Q4xQ51g014WS59g015<S5:!t],4UQ4U!tU:5:!so'U!#@C,LS5;Q4wQ50Q59!vC$!su'4G!sd/4UQ4~g015[S5<Q4vQ4v!su'vO2O<O<OBO<O6f7O4Q!xb$6HS5=Q!$,j%WfgO2S5>!#DV%T!#Bm%!s7$1!tF$!yO%5>O2S5?Q5>O3!#5Q%QQ5>!#D0%!to%?Q1\!#G+$!s[&!t/%!#7D%0!#ud5!#u-$kO2S5@O2S5A!$/W2lO2S5BO!$/W6m!|`'!#KV+S5C!#v55nO2S5D!#~B35E!#v855D!sz0!sN$F!#T'BR!s/'!#jL$S5GO3S5HQ3hO2S5I!sV4N!s_-!#nf%hO2!sM=g!#kK'!sM,5I!#Tx+!#b'&!#T~=2Q45!#iv$o!#TBCg016jS5J!#SGN4;!#TxGGQ3yO1O2S5KQ3u!#Rv%2p!#U?+!#5W%5LO3S5M!#bS,!#b4U5MQ2kQ3p!#cyG!t_&!sS'!#cpz!#UZ$5LQ2jO3S5N!#UX1!#hQ@Q49!sg'NQ5K!#ekN!#kPKG!wI+O!#c1&5P!#fr|5L!wdIL!#eN/!ug/!tI:r!s@;5P!t9D49!wZ,!s$$8!#Z/n2IQ1Tf4Q!#ds-Wf2O2S5Q!#6Z-Q!#6Z,f3Q1\O3S5R!#Fh'QQ4>!#J40>!$d/$O2Q4?Q!$aS%!$e5$vQ12f6!sE'!#Zf7!#ZlG2!#7{+nO2O2f5fnf|fCO1fCf6f7f8ffO!#Z_$8i2N7__sat17!s7$Ni2O!s7&!#[/$Oi2P!s7&!sY%Pi2Q!s7%2!#dQ$Qi2R3z16!s3$Ri2S3H!s3&Si2T3Hb!sM%TO4i2U2Pb!s4$U!s+$Fi2V2_H!wH$V!s+$U!#=c$!#DL/!s/&!sF$Fi2W2H!$x'$W!sRC!s+$0!sL+1!sL,12L000i2X1e!tW$Xi2Y1P!sV$Yf0O1!x#$!xI%g017NS5S!#IO@!#Wo%S5TQ12fX!#Dw&S5U!tS%!sn%mS5V!sh$!#>c$E!s]%Q1e!#XU-S5WQ4RQ4S!#If%2!#CU%S5Xi2Z1z!sL$Z!z&$g018IQ!sV'Q10Q4Vg019fQ!#ZD3h!#ZD0S5YQ4XQ4!$':$TQ4^!#SV'2E!#FC/Z!#Qn/!$J9&!t+$_O1S5ZO2!{o$!$L4,g01;H!sE$!#=c/H!$>T+:Q!tN'O3!sV$<g!tx-2!#L_$I!w#/!s<'12!s1%!t<,!sQ4i!%%U$Q12!s1%!sQ,!#A9%1Efj!$lq$!$ll%!}m$!#d70!sG$O2S5[g01=!#H#$!#So-!#]N-4c!vM,]O2O1S5\f5f!#Gu'TQ4nQ4pQ4m!#MN+3!$D8'!~5%Q4qf0!#M'6!t2$!#FR%!sw&4p!#Ly9lf6O1!#Ay$212DO6!uH-!#`J+!uA1m!uA/!s2$!y9%HQ4cQ5\O3O2Q!#Lp'4df6O2S5]Q12f6Q4hO2S5^!#5B$!s;'!#Uc%!#L7$eO!#L7&5_Q4}Q5]Q5^!sQ2!#GM-~Q4eO1S5`O1S5aO2S5bO2Q53Q5]O1Q!#Kh<56f6f6!#K@%6O2Q4hQ5bQ!#K;^58!u>$d!#Hv&dO2Q4gQ5aQ59Q!#JTK;Q4fQ5`!#J<EQ5<Q4eQ4e!t?'e!#J7/5O4S5cQ5_Q!#J5-_O2S5dO2S5e!#J80d!#J82!sK$fQ5d!#:\-d!#J8/f!#J8'S5g!#J;/`O2S5!x[$!$0@$!#JA9c!sb%j!#J>2!tJ$k!#J>7eO2S5l!#;72S5m!#JA5fO2S5n!#JA4o!#JA6nO2S5p!#JD2q!$G<9!#HV0!#Hl8!s<'2_f1!#v>,5r!#I%$!#v}+!#vL`!#Cn-J!$9:%S5!$0Eg5s!#H:1!sr&3;!#AoI!#A]'Z!$H1%\O2f3!#@,9=!#]e$10Q1Eftf>!#6o$>!#6o'!#md7u!#:F0Q4tQ4wO3f8f?O!td%!#?~$N!#@+$!#?y$!#?n$!#?g$!#?`&[3Hl!#?`$[!#5d$!sw$E!#<_$2!#8O&!#8h&f>!$zv$QQ1\fk!#aT%!|}&eQ5gQ!{_55jQ5mQ5oQ5q!yh7!$M~D40!$4[aQ49Q2j!y/4!$-_A3u!#G^,!xeD!x,$Q!#?i't!#FG%!#<@2\f2O!xv6f0!xg%f8f9!$Mz/!x,B!w~%!t',lf6O1O3Q!#Au%\!s+$!yq'0!${k'!ym$!u-$ZQ!#`D-!%8?,S5uf7O2S5vQ12f7Q13Q5u!#A#%5dO1S5wO1S5xO2S5yO2S5!#`:%!sV15f!#:t&{Q4}Q5vQ5z!sI2!#:t0!t%%|O1S5}O2S5~!#:t%v!#:tB7f7!#:t%7O2Q5yQ5~!#:tb5uQ5u!#9[%5uO2Q5xQ5}!#:tQ5wQ5|!#:tI5dQ5!#<5&5d!#:t/6O4Q5{!#:q%5h!#]v2h!#:;+iQ5h!#:Y-h!#:Y/i!#]k8aO!#]k;5kO!$TQ,5l!#:<'!#9'/!$TQ8gO2S60!$TQE60O!#]?1Q!#31A!}s@x!s+$pQ2mO3!#XW/!}zF!|<&!~$&!|8&!}Z%Q1ef?!#D#$!}WQfmf7O1f0O6i2\2H!$^t$\!s+$!#6m,!#FT,21100!#NG$i2]1o!sQ$]!s+$Fi2^2H!$&/$^!#8K$O4O6!#>q&\O2S61!#?`;ZO2S62O!$kQ3[O2S63!#?`7!sx$4O2S65!x_D]O2S66!x_G6O2S67O!$_p3!#?W3!#>m$!#>i_3pQ49!#=e6!$5>82O6!#8<A=p-0Q61f!$=1+12=f0g01>oS68f!vG$!#V5$_!#Uk%!#U@$_!yJ5i2`2R!yP%`O2i2a2Z!vU%a!y&=!x}%!#Sp@c!#qf+U!#v>2!s`Ad!s`,Vf0O2S69!sc,!$2r%e!#8x,6:Q4EfdQ4FQ4Hfd!$2[/0Q5U!t,$Y!t32g!#vk%12fY!%M;$!t$&i!t$/;Q4Efh!t$&h!t$0TQ4?Q1Qf3!$\2$6<O2S6=Q1TQ5[Q12f\!#[g$!tE2!#@A&12f]f5!tC+m!#=@,4Efl!t@&l!t@0!sl,m!#yb%12f`f8O2g01?LfoQ1WfBQ!#vD14k!vY'f9g01A6S6>!tc2!%5/$f9!u@$O!$9b/o!%7/$!#B/;!$kS&>f:O!$kS-!z#6f!$TY&!xk54k!s5&55!$gA$6?!#`8%r!$zD'S6@!{T-GO2O2i2b2u'!uS$b!ykCq!yk'0Q!t'+s!t'-A!t'3!s}%!wf&r!wf1q!wf&q!z&2!tG7s!tG6u!tG-B!tG3!zm8t!zm'!t,%2f2!|$%C!vN&D!t$&v!$}l1!s}'!u>&v!u>1u!u>&u!u>$S6E!uA&!{-%!tM-w!#Yv&!tM'5f0O2!tJ&F!tJ&y!tJ<!sr0x!{i'!sr'6!sr-G!sr&z!sr8!u<&!%EN,S6HQ4Efy!u?&y!|?:z!|?'!tB'9!tB-I!tB&}!tB94Afn!|1$!%&4$!s2$S6J!|@$!#f7$!s@&of:!|W%:fo!}S%pf;O2S6Kf0Q6K!#BN%F!#c>%f;fpO2Q5SQ12fqf<O2f3fI!#<#;sO2S6LO2S6M!#<&2tO2S6NO!#<&6uO2S6OO2S6P!#Tg16Q!#<,5vO2S6R!#Tg36S!#<06RO2S6T!#Tg16U!$Qy2!#w-2g!$M;,[O3S6V!$Lz3S6W!#v}8!#U=/3Q3oO4S6X!$L`/!#UH-6Y!#U8`m!#r$/3^O1S6ZO2S6[!#r'&6\!#P%_6[Q49Q!#rz'!$MEp5O6S6]!#VgAO!$Y806^O7S6_!tWZ!#zUB6[!t<2`!#t%E!#SaD!#vZ+6aQ!u8%bO8S6c!#snW=!s+$!$Z$4Q!%+C%12!#g:$S6d!$O$$!#>8$eQ1Tf7Q1w!#5F%2f4f5O2S6f!s:$!}2/!s+2!#s+6!$Xn7v!#=10NO2S6gfvfNfAf5fEfJfn!#s5&!#<r:O!#NG%p+01@!%;2$\O3!#3{56N!#Hr-6O!#3d'!~P0!#HS8wO2S6h!#HSFhO2S6i!#HS4!#a/L!s625r!#`p0O!$X@i47!#9c$j!#O41!#~fc6!#[]&S6k!#`u]9Q10f0!#?8%lQ1U!#`{?68p+01FfOO1f5fG!#`>/!yK6!s+$E!#AH%F!#J430!#J416Jg01AQS6mQ10f!#Vq$1Q13!z2$!#=P-nQ4Ef~!#J:$!t&$Zg01AoS6of}f:fv!#;R;qO!}6$p!#;O2rO2S6q!#;O16LO!#i'26r!zt06N!#;84s!zm7!}$$t!#;82u!#G''?f;!#G'C!#Gq06pQ6rQ6sQ6u!{^:5r!{$C!$,#,!$3+93;Q5P!%0}D!yi%S6v!#gc+2If2Q1U!ui0!y^&S6w!#g^&f?Q1WO!xO$C!$Y{$6xfS!#a~/!v%7uO7Q1TQ18Q4Ef}f:O2S6yO1!s:$!#XT$:Q6y!yH'Q!%y^9Q1E!y^%;f0O3Q1N!#P8+!s_-!y8$!#}d&~!#Ba$!sP;!z`,z!#]A%!tt+~!#CW${!tt3{!ttI!#6u$<!twK!sU%!tz>S6|!t}/}!#_^$!|{'A!sB/~!tM,!#GE&8!s9&Af=O2!uH2!s@%Bf>O2!uQMCf?!uQOC!wMI!#b''!tj1Cf?!tjODf@!tjOD!tjK!w5,E!w5-70!tE,!w5'!u51EfA!u5OGfC!u5OG!u5Kg01CXS7!u:'H!u:/2!tJ,O2S73f5f1Q6m!t4$!t=1H!zc@74!s|,!sZ$!#:L&IQ1P!tG&I!tG/5O2S76!#m8'!tA,P!t;$!sl-Q1I!$&5+O2S77Q!s_-!#96:zO2S78O2S79!#992{O2S7:!#Mb7|O2S7;O2S7<!#9F17=!#A<5}O2S7>!#9P37?!#9P57>O2S7@!#9P17A!uX$!#AB;l!#L[/7B!#hkIv!s+-!%%c$rQ2mO3S7CQ5OO3!$ow$!$D>'7C!$@t&O!$A]$7D!%%Q,!#H%DS7E!u=&!wx'!s%$3Q1Of0O2S7F!$;~$!y8,IQ7FQ13!#tm-S7GO2!#j#&!#GT$S7Hf0p+01!%fM%!#9c@Q74f}O6!|e3HfD!|e?f0O6!z=&2x!$Q@$E?S7IQ1M!%FI$7J!s?%Q7IfC!#a?$7K!{9&!$nN%7L!uR2!s6-n!#A|'0!y^$M!st+Q1MfC!sW$!}8'!v+0N!sO/Q13f!%_u,S7OO2!tR+7OO1!%3y$7PQ7L!t@1!s4>1!vF$!$tC$RQ75O2f!$Vi&Zg01E\S7Q!ui&g01F>S7R!~7&!s;$3Q7KO2Q7IfD!sJ$Q2xQ!sH+E!sH%!t++!tz%!v6-S7SO2S7T!u\'!w+&f!#4U&K!vy&!$p&-7V!v|$!s90W!uW1!v|0G!v|+K!%b]$!s],X!v|3G!sD/Y!v|+KQ7Y!v|+ZQ7U!v|?S7[!w#1O2f!%'B&F!#_f$7\!#4a;~O2S7]O2S7^!#4a1p+01@O2S7_!#4d6p+01AO2S7`O2S7a!#4g2b!#4g4p+01BO2S7c!#4j4d!#4j6cO2S7e!#4j2f!~S'!#4m@oO4S7g!#pl`!#4y,2m!#4R%h!#4y%!$LB,S7i!$&ZI!#5N$hQ7DO3S7!$M0$N!$&h'!#VNLS7k!u|,!{T&3!#:N0lf1!$}w$S7m!sI&7GQ13f!#5h,S7nO2S7oQ4>O2!#V5:S7p!#5e$P!|&&qp+01Qp,1Kp+01FO4S7r!#5zA1QQ!}&+2yQ7VQ!zr5e!uQ$Xf0O1g01FaS7sQ7!xL$!zx-7^Q7bQ7dQ!xu?!xeE!wwK!wi%!w}%!$T{&7t!wwXu!t~,!wW%7oQ1I!%&s/7v!wL?wQ!w,TW!w,<Kf0O1i2c1rn10212012c01021112X1112Ki2d2!$N7%d!s+$c!#C;+Q1MO3g01G:S7x!s:,!wp19Q7=Q7?Q7A!#Q}'HfDO2S7y!u=AS7zO4O6!#su,!&?'D!tj&IfEO!$n2$7{O2!v-${!&?58!sW&KfGf1O3!%w&B!t,,f1O3S7|!&?H0!#7\%!&+C-7}!}K$fQ7{!#IC$!&B5=fx!#vY/1!#o;/!&70$!#n>$!~+$~!sJ'!&;P-yO1!u[+!v44!w=$fyO2S80!v4%8!#Ad$!#EZ,!sD$1O2S8!&#M$S83!vT/!%z^+z!s=%!v4-JfF!vb>S84!ve3HfDfyO3S85!%wA'y!&;s3Q75!#CU&dfyO!&;t+!ua'80!%tX,8!&4;586!w95ft!#Ik,]!zy%x!#DS-S8!$/S$TQ!w/,!wS,u!wS%u!w;75t!wV$Q!vW,!up/!ub2uO2S88!ueBu!ue-!v<&!uJ6ZQ!#|e3!uH$Qfx!#|e'!u>3tO2S89Q1Qft!tb%x!t4%S8:!sS-\Q87!yF&7!yF3xO2S8;O2S8<!%C+'S8!#x+$!yF0y!s@%>!u]'|!y><?Q!y>2GfCfxO3S8@!vZ+x!u3%O3S8A!vZ-2!vZ,x!vZ%tQ1e!uL'!u=$O3S8B!yD'<!yD6CO2S8DO2S8EO2S8FO2S8G!$$/1!#5'6}fu!#JBC6>Q8:Q8G!ss<!#:g9B!%k0XQ!%tuH!#oE+8HO7S8I!#;['8I!#:{HQ!#4c+!#4<$f!|Q$JO2S8K!s=$!&EI$f!xr$LO2S8M!#;$4!#4s&}O1fyfq!#`mB!vl$=Q8F!vl;!#pm+!voV!$6,D!%Bh5!#vTf4O6S8N!w~G!#?v%OQ3qO3S8!x4'!#uIa!%UP%vQ!#Fl,8P!ua+!sa?8PQ2kQ!tW-!#utO!$jX,5XQ1Tf3!$P%%If!#:&&QO!$4_,\!s@&!#7Y+R!#4T%R!#B0%!#4>%!#KX-!#B03!%EM&\!#8V%Lf}O2S8SO2Q7@Q8SfYfmO5!zHF?Q8E!u{$>!#U#-Q7I!%sG%S8!#P|'I!#QW$2!#]1+MO1S8!#Ph,Q1IQ!s6/!#Pu9f1fEO!#Pt&I!&6'$!si+!tN/3f!#as-8V!tJ-8V!#Pp%!sj%1O1!#TqK!wu%9!$Hy$!}q$2!&0o'ZS8WQ7!%v<&S8X!#TL+!s9$3S8YQ8TO2S8ZQ7!x7$!sN$[!#Tw/3!sQ&\!#80%!#TT&!uR+I!vg/M!vg&]!vg2]!vgE5fIO2S8^!vj&M!#zY$!vj55Q13f!#b&-8_!tM-8_!vj-Mf5!vjO!v_%5O1O3!#Te'4!uu&`!#Te57`!#|/-7cO!#TK9CO2S8aO2S8bO!#|GAp+01DO2S8c!#|JE8cO2S8dO!#|J2!s%+!~&&1!$0p4O!s+$QQ3gO3S8e!%W;3UQ43O3S8f!%%<+!%W,A!$1-17BO4S8gf3!s@&6Xf3!#}L-!s4/!#}VfGQ3_!x|%hQ3uQ!&#f'S8i!#8kY!$/~B8hQ49Q!$2F+8j!#~la!$2H$!uF,!$ad$8k!t/+l!$1&y8k!$1&08m!#<@r7O6S8nQ6`O7S8o!$%;+|O8S8p!$~+Y!$1<%i2e4__p!#5J$ei2f4__p!%e2$f!{s9!~8%2!~8&q!$~[%2f3!#Aj$r!}~$f2f3O2S8s!$1k%pO2S8tQ1Tf9!s3$f;!#:s1!s+5!$1l=!s+$e!s+$f!#s?'!#59'N!#6Q-R!#6Q%u!#5I-vQ1IQ!s91w!#4{6:!}g$!#K6+!#3f%!#KH-[!s51:O2f:f[!sO$f5f9fRfWf{O<!#<n@!w5$Xf0O1Q7sQ8`O1S8xQ7Q!#7|$!#9D+5fIO3Q8^!#g^$6fJ!#g]17fK!#uu'!#g6'Ip+01QfM!#8^89Q13fM!v$/yO2S8z!v]&QQ8y!#8a,Qf9!#8a@!vV%9!#8S/8fLO3S8{!#f9:p+01EO2S8|O2!#f95FO2S8}!#8l:GO2S8~O2S90!#8lFHO2S91!#8lE91O2S92!#8lF!#8o>NO3S93!$Bx,Z!%;F<!%<E'gQ!#907O3S94!#95E4!#95$95!%iL+!s@+!s6&o!%i-/96O4!%iA$!sz>3nO4S97!s_18!%jL0!$8Yh6Z!zG$99Q3uQ5K!#KkHg01H[S9:!tFU!t6%!#;9+9;O6!#8yy99!#;;09<!#;;g!vBKQ!#;J[8nQ!#:u^|!#:Z$9=!#:Z+}!#:U&S9>!%9d_B012C!#:\$!#:T?!#:W&3f2O3S9?Q8`Q68!~<%S9@Q1Tf6!$S~$2O!$E\'5O2S9AQ6fQ1Tf:Q1Qf6!#zb$9BO2S9CQ1Tf<Q9BO2f>!#:oC!t7$D!#:~?@!#;+C!#7u$VfR!#7u-!#6t$>!#:L5H!#:=0_!s51>O2S9Ef>fRf_!sT$f5f9f=fHfV!#:b$@!%xF/!#:XD{O1Q7Qf9Q8y!#:V-!s6$3Q8z!#:W$:Q2>!#:X1;Q13fO!#9},9F!#:h43p+01UQ13fQ!sP/G!#:?,Uf=!#:?2!v;%=!#:1/<Q13fP!sk/HO3S9I!#:A>IO2S9JO2S9K!#:D5!s?$L!#:D:KO2S9MO2S9N!#yW19O!#:G8LO2S9P!#yW39Q!#:J6PO2S9R!#yW19S!{p<!#9=9!#9$,97f4Q!#8f+!#K2g!#Jz%!$/Q$K!&23$!#4fH!#7}98i!#7P^!#K8/!#43~!#436Q7nO3Q!~le!{y$ZQ2D!{j'!{S$B!~h6L!~Y1c!s51BO2S9TfBfVfc!sT$f5f=fAfLfZ!~y%D!~hQ9IO1frf=!|_09KQ9OQ9QQ9!#u_&!#gOn6aO7S9U!xA,U!x=IS9V!wb'TQ1Z!%nw%!#fq$2!#fq%9W!#zp6S9X!$#8$LfBfA!#fmBO2i2g2n!%1E$gf0O1!#zQ,0!#zQ-!sV$!#zK%i2h2n!~\%h!sZK!sT$K!sT21!sT;Q7|Q!#{D$IfEf!$yO67;!#ZH/>!#5<17]O2S9Y!#HM=7_!#H@E7_O!$~`2!#nY&JfF!#nYBO4O6i2i3Hb!$nm$ii2j2!s2&jQ6>Q8AQ8D!#c`2x!#`C$9ZQ!$8h,fxfCO2Q!$8Q,fxQ7OO2Q7Pp!#vh%!#bBXQ88!$Aq'7Q!tL&!#;K+!s6$3Q9Z!#;m$y!sE%!#;m-z!sH%!#;^0!tt+G!#@&%[Q7VQ!$7A;f|fGO2S9\Q!$7,,f|Q7YO2Q7Zp+01Kf|!uXQ!#u+%|!#wZ$!#<W,{!#U}$9]!$-|:!#5|2!#M`;ZO3S9^Q8f!#_8C!#Ky%2!#L772Q7BO4!$iG-S9_O4S9`!#p``{!#Jc1a!#IN_3{Q49Q!%@9'S9b!#I/Z!#q?A!%@V$!%\W7!t6P!#`}B!&GH$!#^c+9c!t9-4;!#]ZS!#<a0!#<X2!||&!z9%dQ9W!#];$6<O2!#I^$6<O2f!#Is'e!#H}7!#pu1!#<t-!#\b4L!#\b&Q7q!#E,-fQ1I!s92g!|K9p+01BO1f}O2!#=R3B!#=C0LO2fL!s>$f5fBfHfy!$hdB!#=31]!#Hu$!~g$!#3c+|fGO3Q9\!#4+$}fH!#4'1~fI!#\L9O!&|7$!#\L3p!$Xr$3fK!uw/hO2S9i!#@J%OQ9h!#I6,O!sY$!#4'@!vP/AO1f|!#3x-p+01@fJO3S9j!#:i58a!#:i-8!#n328|O2S9k!#:i=8}!#mqF}O2S9l!#\'6Q!#5=79^Q4!#[7&S9m!$wO,9n!#55'!#4Qg!#3Z,o!#HEY9aO6S9p!sdD!#4b]!~}06]!#V$&q!#3$U!~w6f!vw$rQ8Y!#UX'Q8sQ6ef7!~h8!~n>!#TF1TfP!{o0!zh-F!~%+!~=4FO2S9sfP!s2$f5f9fFf}!&Ck/!~1Ej!~1$!}#%9h!~5-!s9+3Q9i!~9$!tU$Q13f!$Ov-9t!~L1p+01C!#Te$!~P2!}m$SQ9F!}m-Sp+01E!}m3!uu/E!ua%A!}b3DQ2>O3S9u!}c7~!}c/91!}c2!#T;$v!}c>9L!#fhFLO2S9w!}cM8e!}c,!#?l5!#?0h!#S+$s!#S+e9o!#S+,9q!#<UW!#<L67G!y2'f!&2S$!#_4+xQ8q!s5-y!#_3$4O2S9z!#_O%pO2S9{!#<r&!},]!zL$XQ4L!zL&!z2/J!|m+!}%4JO2fT!s/$!#^1%J!{|$!#<6QuO1f!%H6$!#O6;0!#NZ6!#O0z8@Q!$KN'fxQ!$J^%6>Q8BQ8C!$8uD!s%/!#HW;UO3S9|!%2y$9}!%2w29~!#n`8n!#H^+!#HX%6Q3jO4S:0!&m~-m!$$v0!%2|b!$e:'!$e7'!%O`$5L!&X\&GO2S:!#pk$:2Q4:!&g{b3|!~=B!#H?0S:3!t9/!s`?7h!uE,:2!s/&!&Xl%S:4!&%T+!#]]ZA!s+$!&c|%!y'9!#H$'I!$ge%E!#~#$O2!'Y8'f7Q9BO!$M0&7n!sR&3Q1E!%1#$!}Z$f!'U~,S:5O!%^27!~V-!&c,;f!%17/}O2S:6f}Q8SQ1e!$B#$Q1df}!~T%Mfafu!~BCf[!%-V$!%G2&]Q73fxO2g01I?!|k,!$F@=!#]l2!%W<-t!wa$vf0f2Q2zQ2{O4S:7!wp;Q31Q!$U}B!$D+v6a!{eZ2oQ8N!#e--U!zM'!u[=!#9f/!u'+4Z!#_k$f!$z;&jQ8sO2S:8!#8o@!y#$f}!#XY$:9fHf}f>fu!$@QBO5O6!x`$7i2k3KR!#\$$ki2l2T!s2%l!&%56!s/%!sF$Fi2m3OK!sS%m!sS=i2n2a!$\?$n!%G;%!t|$3g01JhS::!s8'f:!xI0!%-HD!%jGD!'8`-q!%4oO3>Q1X!w:4!}52?O2f?f;!#d8Bg01LIS:;Q1!$Qf$Wf:O2S:<Q4UQ4HO1S:=!#Cq$:<!%bb&MO2S:>O2!%fa?Q:<Q:<!%dM%:<O2Q:=Q:>!%y\RH!sZ&!%efE1MQ1M!t?&1M!%ef$S:?O<!%yQ&!u-$@!%ea/!s:%A!#5w%:>Q1M!%ed,1!&be$S:B!sG-!%yB&:C!s5$!%e[06MQ6QQ6SQ!%IPC!$?P-5G!$?B>!%HfD!&@}P!%FdE!#^}-O!&@OX3=!%w;04;O7O7S:D!#_r_!$>W%!$RKa!#@8@!%?P$!$+F&Q!%HE0!ui@!&D@'mO3!%H90:EO!%H+m!&<t$3Q8Y!zi%:B!'y5%:FQ8rQ1q!~',3!#>L$S:G!#IGE!%Gt39Q10f5!%A_$:HQ:Afvf5fAf6f7fn!#Rs/!#Hh1!%jw2O4!#6=:Q!#6:W2!#X~+!$3,V!#Ed%!#D#+I!%gkC7S:J!wE$Z!#M~&!%J'$6!#;I5S:K!#t:$Cf?!'w@$!vH-!#>t61!%Y_&;!%Y_'f3!#r]1!#3a,Q!#?1[!#[M+6b!#w8I:L!z7'TQ4ZQ1X!z2%9WQ1k!#w/7:Mf0f6fAf5!#w+D!#Ue,GO8O6i2o2Vu!sD$oi2p2U!#qX$pi2q2U!$h%$q!&ABDr2U!#x$$r!sREs1!+5#$s!sQ7!&AG$!t]$Xi2t2V!&BA$ti2u2A!s2%u!&BMG!&BsR!tR4i2v2EX!tX$!+6r$`!%9;$QQ4IQ1\O2Q2JfbfTf5!#ZZ538!#ZZ-3@O!%7W6XO2S:N!$]92!%7Q5YO2S:O!#ZkE:OO2S:P!#y>9YfQ!#y>D!sv']fbfTO2S:QO!'Pg63@O2S:R!uZ,:!%`o+:!%`Z2:S!uK062!$1O3:T!uD662O2S:!%IS03S:V!#D-[!#4PB!&4B7!#;/P40Q3;!sd-:IO!%S1QQf!'Br$!$cn'f1O2S:Wf!$vo'f2!%g'0!~m1!#Ek&]fhfZO2S:XQ1IQ:U!$d>%Q:Xf6fJ!%SZG!%jW%Q:Q!t?$g01M4fcfUf6!y$0:RQ:SQ:TQ:V!z&+ZfR!z&Cf0O5!#5<%69Q2~!uU+e!%i^7g01N\fdfefVf]f\f[f!%Aw6:NO2S:Y!zV-!%[a+!ya0!zV$Z!zV13!zV5[!zV73O2S:\!zV3]!#8s[!&7#D!#QH-!z7<6a!#XML!tz&5t!#xm$!z$&2O2Q8s!vD1!#9`-f0p,1Kfjf;f=!yXC!y91YQ:ZQ:[Q!vD%!}qVr!uwF2q!%0]DQ10!%uZ%:WQ1X!#<>0f0f[fS!zwF:!'+&3!$uO%!$|X'4P!s=$!%vS,g!%s99!'uz$!+'m,!$z&&:^O!$}v+!%y72!tB-X!tB'5T!tB3h!tB9!t$1!%td%g!#]&-_Q4Eff!#TO%fQ!%y=3!tM-Z!ui+`!tM3j!tMA!so'!$xl%[O!$r=,!#SZ%!''j%!t#'!%y=&k!vj:g!si%!uF$k!uF/`Q4Efj!uF&jQ!&%_7f]!tO6l!%yP&!tO%!%yB&n!tO:u!si6m!%yG&!si%!%y9&o!si:|!u8+o!#vJ,4Ef!#X~&nQ!%y;8o!%y;&!t6%IQ!&#x0Q24!sC+1TQ12f:!#Fz'Q!&#F0Q27!tQ&s!tQ1r!tQ&r!y$62f<!sv-!%~u/Q2;!$92$f=!sT$!t%$w!t%1v!%e?-Q6ofuf=fn!#815!#AJ$iO2S:aO2S:b!%S&2jO2S:!$$j25@O!%e=2:d!#8M/5B!#8M4e!#8M55BO!$<X1S:f!tj&2@O2S:g!t`3!+3_%!#D03CO2S:h!tg5i!tg02A!tg5j!tg02B!t_3k!$8b<UQ!'Hm5S:l!$8W9!$8g;l!$8U-O4O4S:m!$EV\!#BzF!'T`&S:!#C#\!$7yB3z!#n`1o!t9/rO8O8S:p!#y9LS:q!wQ,8K!%$g%kO2Q1l!xc/!#<U-!s+$=S:r!~>1nO2S:sfnfDf@ff!#fQB!s+$Qi2w!&jC%!&B3$w!#Ku1:bQ:dQ:eQ:fQ:gQ:iQ:jQ:kQ6vQ!%j^,D!~M$f|Q1MO1fM!#PtB!tI%!t>&m!%jd-uf=O2S:tO!%fL0:t!u['!%bH@fvf>!%jdKv!%a'>!#4&+!%ja2vf>O2S:u!tq3u!tqJw!%h3Lfw!tqM!#63%x!#:s-v!t>&O!%jO,fxf@!%jL5fy!%fNLfzfB!u9Lz!u9O!ta1zfB!taL{!%h-Lf{!taK!vr&!%nb-:w!t<&O!%j43f|fD!t~L~fF!t~@6zO3Q71Q!%y[&FO2S:x!%i8,6!+/h$!}5$!%hY&6~O2S:yO!$Ls&!%hG1@O!%hG,77Q!sP-!#<446qO2S:z!&%z,!$_e+!%y:/000S:{!#M?0!#W23S:|!#://6!#W&1S:}!#=T/JO2O2S:~!#;o2K!#;o,2F!tT2;!#Xj6MO2S;!$tA3S;2!#=P5;1O2S;3!ti2;4Q7EQ!%f+&G!%f+F!#57-Q6|fu!%f84@fG!%f8NQ!%f$-F!#we$;5Q13f~!$|q$;!#~q,Q1IQ!s6/!$Qa9Q1MfF!sT$!yw$!$E96Q1MQ1}O2!t7&}O!$2e%;6!$QvK!%e_06~!%e_-Q7Q!uC&Q7RQ7\Q;5O2Q9!%7K0HQ!%eD6D!}K-;7O2S;8!vH2f1Q13Q6!#5h-;9Q1I!s92:!v<>JO!%;D&CfJ!v?<28O!%%F&CQ28!vB'6x!vB?S;;!vE1!%d},I!uh$S;<!}N7RO2S;=!}N-h!{x+8!%r72;>!{x08!{n6!%r,08!#F82;@!}N0NO2S;AO2S;B!}Q3OO2S;CO!#FE6PO2S;DO2S;E!to3F!#FH0U!to5G!to03?!to3HQ7kQ!%as&J!{s$p+01K!%ap&@O4S;I!}fN1QQ!yb+2yQ;9Q!wq5!%a|,Q7sQ;<O!#m10;=Q;>Q;?Q;@Q;BQ;FQ;GQ;HQ7uQ7wQ!t]`:!t]<!$:hD!#jW$c!#9I%!$^+$7x!s2&!#C~0zQ:{Q:|Q:}Q:~Q;0Q;2Q;4Q:qQ!#EM2wO2fwfMfIfo!#EJH!uO%S;JO4O6g01PJ!tP$;Jf:O!'47%Q1]Q:x!#4L%Q1e!#4M0O3g01R3fGfqO2g01RSS;K!|J&GfqO3S;L!w]$L!}b$!sB+HfrO3S;M!sB$MO1!#Y#,!%a2KDfK!%a2%;NO2!wd$N!%a2?Ff!+NG$!%W68!#A&+!t,+f1O3!%a/17!#=\$fQ;NO!%`uB!#?}+fIfsO3S;O!#Sb%t!uW'!#Z7%!#W2%!$C@/Ef!&Sn13!#Tb+!s{$p+01H!#]@?!~W-!#Ga%!w~'!+T9'!&10&Hf4!#Eb$!#A|+p+01I!&[`$!#B#F!~I$f7!&,2NK!#D,L!zI'!t6+O2f7!zR+7!zR1!ydWNf:!yd'P!yd&P!yd@Pf<!ydNNf:!yd6!$[a&!#;K,Q!yv'P!yvFi2x2RT!t@$x!s+$k!s+$l!s+$mi2y2U4!s2$y!s+$!'1{$q!s+$r!sj$sQ1TQ!%aO%ft!zD6Dfu!zD1w!zD6G!zD?6i!z5>Gfx!z57H!%i|$!z5KJf{!z5OJ!z5[Jf{O2f{!z5+{!z52!%o#UMf~!z5'!%W{%;R!z5@!$ao$!z82S;S!z;?Mf~!z;<!+n3-;T!z;'R!z;Df|!%o&2:6Q:9O2S;U!ua'!%no-}O!%no=Lf}O2f}O2S;V!u|&!&&b$@!%[V$;W!v//!%h:+~!s=%!|v/p+01@!}O>S;X!v=3Lf}f}O3S;Y!$r?'}!%n]4!%Vx'!vM,!+dO,}O!%no+!ua';V!$T?'3!uA$!{m2S;[!v~5Q:v!#P<,ef|!yz/!uu&!w$,!}b+Q13fy!tj/\!vf&\!wE7!%ny&!vv,!v4/!u~1Q;\!v#1!um5Q;\!un-!vW&!uS6Zg01S3S;]f|!$IC0!%}{,!#z5%p+01BfyO!$%<B!#l01!vP&O!#Wh-!vb&3Q1EQ1HQ1eQ:w!sI%!~H47<!sK'!#<%+Q:w!u;&!#\m+!t>0}!t>4}!t>213f}!wb/^!tM;@!tM6;^!tM,!xe4f~!xU$f~Q!%rX9Q6!%:x%6H!x@%~!}>7!z$$~!z$/S;!%;I%;_Q1IQ9Y!%e;'!s]$!}</!}$$!s@$!#44D~O3!yr+~!tl&!yr0!+rp,!t^$EQ6H!tk&!t1%_!|b-9Y!|b4!s$/!#GC/Q1e!tw%!ws2p!$pk$!wv06~!wg;a!wg66~!wg2!t$-B!xx4!s<$!w-/`!t:;e!x{7`!t:'!xX4p!%a9$Q1Q!s0$!y#<!#V>$!tN,a!xV&a!$b,'C!y9;!sC&!sd/b!sd&bQ1IQ8b!y<A!+zi,!y&&!$jn$!#A~M!uS%!tW%3!$d2-CO1Q;a!#7Y6!+|Z,S;c!yv+!uC+EQ;a!uS,!y|%b!y|-8b!y|D!x`-D!x`2;7!xN:9k!xN670!xN+!%}{$9s!x?&F!x?<;`!wJ&`!$q:-O2O2S;d!x39!#O&/S;e!sg&e!~I$l!x3+S;f!x68G!sC%g!w`0Vp!#KV%3S;h!#<k;i!x?3T!t^$!tc%3S;j!$sQ1!{X%3S;k!xE3!&B=-;l!xE0F!xE&`!ue,!xE%e!sr%m!#3F&l!xH4S;nO2S;oO2S;pO2S;qO2S;r!$;`79!tI$s!$qp,JO!#Yk&9!&k01S;t!#YV/9M!#YV4u!#YV/!%G$/!sF$v!#[G-Q7}!wL%w!#[E1!v=&!%#p-;x!yP%!#[U2Q7SO2S;yO!#zu2;z!#f>4Q;ZO2S;{!u-5|!#f?6{O2S;}!u93~!#=v-!%]g&!#WPM<0Q6>Q;dQ;r!#[+0sQ;tQ;uQ;vQ;wQ;zQ;|Q;~!%E-5!&wwG4Q3o!%5S0!#|K34Q97O!'N8oLO2S<1!$?{J!s}?<1!$j`+5OQ2m!+UXcoQ4;!sdE!%k:,!$Ut\7h!tz+!$m<A!&-P-!'kScB!+Qk94!$58&4Q1I!+,R$!#9Y%jf6O2Q1Tf8!&vj+!#<U,!sC$QQ16!$lz$!|n/!s+2!$lp<!&v{6!|H$O2S<!#>%&!#6-+!,>,$+01[!s4&!|t%!sE-!sV$fFftp+01A!}6%:!}6M!}3$fQ;q!}3Z!+rk%1TSS<3!$`;,[O3!$-u,!+iI-HO2!sE&!%fz08e!+gN'Q3!+#/$!%@v;!~93!s69n!$w80!~Q8!$/v'!%fL/O!$wegx!t%$q!'wf-!~c`3s!&xpP!$BJ9;!t4D!&2c-3qO3S<4!}K+!$1qZnQ!$1D0!$dSV!&4M,8P!$y4$<5!#3bG<5Q2kQ!u=-O8S<6!#3ew!#3b$0!#D9$f3O2O3Q5R!%+j%Qf4Q!&4y'f8!%+{$<7!#CW0If!&iK,S<8!s3/!,ON%<9!sM&!&5>8!#4:R<2!tM']!#3s,2S<:O2Q;}Q<:!s8$!#?P-!sI+;O2S<<f7fgf|!#4,T;feQ6>Q;iQ;pQ10Q;g!#}0/!&67,p!&mY$!%z~+V!#}3$<!,Me,Q1IQ!s6/!#yu9f1p!%gG&!%gz$!s5%!&6@972!tA-72O!%8J+Vf!&61P8WQ8XQ8ZQ!&5A'!&54;p!&c;$!ud,Z!ud&>!ud2>!udE5p!%e+%<?!ug&Z!s8%!&5=97S!tD-7S!ug-Z!&5-^!&4y7!yb+NO2S<@O!%{M6OO2S<AO!%h/9PO2S<BO!$_pCp+01QO2S<C!#Fn2!#Fk5<CO!#}D1!#Hx/!v;%!%jd-<DO2S<E!u64!sQ&Q!sQ/FO2S<G!#I57;c!~-5!#I/5!s{%S!s{/HO2S<I!uQGI!uQ3!%W/A9|Q!+g:K!$ED12_!#HB12!sU@3lO4S<J!sX3!#=-+S<K!#=/B9;!$E3\!%z3G!$xu;!$uQ/4;O8S<LO8S<M!%U3j8Y!$EX$4!%T{%5Q1kO2!%I09!$Eg1!#89$!s+$!%Tr4!yc&!#3s+a!#3s%N!#3s1N!#3s:!~H%<!%kC5SO2S<O!s;-f<O2f<!sA$f7f;p+01K!%IhD!#9%+!v:$!$+L$!&2H%!#4{$!&2K-!s8%3Q<?!&2N%p!#:L$Q!&2Q/!#3}$!%I\3!v,$^!#3a$!&2W9!~L%!'#F&^Q<D!#5{,^!&2HWp+01OO3S<Q!#5|>RO2S<R!#5|7!w/$S!#5|:T!#3^Fp+01UO2S<T!#3NFT!#5yE!+h_-<U!#IK$!#5v0;l!#Wp9!#={'!sg'!#5pM!+f@,O2S<V!uEGV!#5mH9mQ9n!#5U?<J!#5P9!s2'!#Jz`!&C,&!&2J%<WQ3u!%&_,!#4mA!$~>V!t1%!%-a+6!$Tmy<W!&2B/!uC-<LO!%dSs1f0O3Q9y!%dO%dO2S<XQ!%d@&S<Y!#6OU!#3B$e!zA$O!&,|3@!#5u5WO2S<Z!#5u-@O2f@!sA$f7f;f?!~w%9!#5wW7sQ<Q!&,o&<D!&,o0<DO3Q<P!&,o&<F!#5v1;Q;c!#5t4!|n$bQ<U!#5H,b!&,QJ<HO3S<[!#58>!}=$S<\!#585W!#308p+01X!~{5S<]!#588YO2S<^!#c{3<_!~t7^!~t3S<`!#5>5X!#4U0S<a!#D68Y!sN1!#5M;Z!#5M>S<b!#5P;!+nb-<cO2S<d!u`5!$dH6<d!u`5!%tQ3!%ei,!#BhD!~J@!&>y%wQ!'Yq%!%[2c!t<F!#3`+!#4p+<M!#3^sQ7!$4E'f2f1O3S<g!%eD+!#3^X!xJ$iQ<cO!&-k-D!#3W5!&Ml1DO2S<hfD!sA$f7f;fCp+01S!#3W][!t7%@!&-a1<\Q<]Q<_Q<`Q<aQ<bQ<eQ<fQ9VQ!&+[&[fDfCO!$b_MO!$,<$!&+aD!$Gc%!sT$h!sTP!$HgL;h!%\Q%!#un&!#sG6L!#@p-9!,m=+!&9Z/!#@I2<;!#@/?<<!#BF7;y!t:/;{!#P_8TO2S<i!#ApE;QO2S<j!#AaFj!#312!#rb-Op!#yF$!xTN4O!|x%i!s+$jQ6>Q;kQ;o!&-21p!#{{$MO2S<k!s<3!#L'+T!#L'%!#xY,S<mQ1IQ!s91n!#X~9p!#z]+!#[g&!#zq$O!%x7:F!tH&!-8Q-<o!t_-<o!#;t,!ss'!#\#M!#b5-!#m3+GO!#<~&C!#8}/!$ao&7Q!vP,!%oD/!$Pl%<k!%o{'GQ!#M52p!#_U$!&0B<p!$U%$!w>,X!w>&p!vD-1IQ!s6/!w8>Jp!&D9%<q!w;&X!s8%!w;;JQ7}!tJ-7}!w%-!sa'!w%O!%j[/Q<oO!%qe1I!v'$S<r!~U7PO2S<!#~v,<;!}D2<!$za4<!#~~0<!$xx4<u!}47A!#=?4!$#-&<iO2S<!#~~,<j!tV3E!tV5x!tV1G!tV5y!tV7G!tV5z!#;V+!%jc:!%sF$[!&49J!#rQ81!#Mv$!+L_O9!%`gZ3;!%}'08N!%=mKB!#m:09dQ1Tf2Q1XO2f4!#>F9!%rF2!{Z/Q!|~/_!|~&{!|~2{!|~<!{J-QO1Q;Z!$5&'!#>~+QO2S<|!s0$!#Xp$I!$\#N!#>i1rO1Q6mQ2xQ2y!u?$!#3P,!#MD&Yp+01!&/k<KQ;x!ui+YQ;x!~E-!sa'!~7KK!#6/'!'MK-<}!#62'!%\M0<sQ<tQ<uQ<vQ<wQ<xQ<yQ!{J$Q!#rO-!%rV4l!zu+97!%r4P!&,2D!#yoF!$+U&5L!$+Ub4!{b2!tL@8P!tL1N!%qO/!#vg[!w528\!%|N+<~!#HC'1I!%qF%3!#vi%wO!%q@'v!#v'%3f5!xf-=0O!%q24!}B1!#v25f0Q!|,&p!$&i/Q!|M%_!s2&f7f!&J7$!#caNQ<qg01U?S=!#9~&!#AO%!#E{Mj!#E{%!$<4,Q<0!%{T&;mQ;n!$'qI!w<01!#7{69^Q5G!&6z&=!&k]4ZQ9}!&kR5!#^z8n!$6[8!#8F/6Q3mO4f3Q:0!$''c!$5i%!'{vh!%|^?!%zW%1!$$@$=!$-a$<1!%|^e!}RM!%|1-!tp3NQ!tb&!sE%=3!,g\&!}sd!%|FE:H!}y-Q!'V[$Ef3Q<8O2!,`c,f8Q9BO2S=!$nC&4!-hC$3f4Q1EQ=0Q:!%|O&Q:!~D05!~DV!%|V2<2!$%9'<<!~5$!$E-%!$6?%\fgfpp!$%3Tmefh!%|_+O4i2z2S!#:%$zi2{2S!#R^${!%]@11!%_?4|2S!%_k$|!%v}1!sR0!%U-$!$jR+|O2!s&$0!%xP$!sg$!,<t$k!s+$!&1X$!,@]$!,;l$p!s+$q!s+$rfJf0fFfBf>f=f9f5f4f3O!xt%!$v}+OO!$v}G!y4,!%SJT!%hc\!$>l+6S=!#iN]8HO7S=!}B,6a!#\EQ!#_I+r!#:}+=8!%n8%LO2S=9Q8s!{$@!%z11QO2f{fQf7fM!#CINQ12fJftO2f?f!&?A66h!#Vu-8!#LW+8!#Vb>7!-8QF78O2S=:!#X<8C!#X</D!tE+!%#\/!tE32!#rYF2VO2S=;O!#r\5!zQ\!ycE=!#8FC!+@:,6b!#ogXS=<!u?0=8Q=9Q6eQ1TQ9zQ1!+bE1!yo;!s+$CS=!yx2|O!#bJ/RO2S=>f|fRf8fNftO7!z4MO!$sC,DfuO!%rN%!$pNUGfN!$pN%=!-]b%=?!$pN?If!&s3$!$WG+S=!%SC-!$\`3GfNf!$~F5!$rb$fQ=?!#:R$!$p9>L!'`==!,e+$fM!$Z}%S=A!sJ'!$pL-MO!$_y5!uz'FfMO2fMO2S=!&XO%=BQ1IQ;!'LH$S=CO!$_x6fNO!$_u2HfO!v;2!v8/S=D!v;3FfMfMO3S=E!$fU'M!$pI4<!'cb$3Q1d!'5u$!$p7%!uL'=!&OS+3!u+$!#=f&!$Z3&=F!v|5!sL'!$p</!$:D0!ue%!vp,!$N\,!#>p+G!#Rq-!w36!$p:&!vd,!u}/!uo1!s~,!uuA!tV,!u{+!vR&!u`6ZQ;]fL!#7B58!&n,/81!#5{'!#6S/!#7B3:!#7BF:O2!#7?8D!tB/2U!tB,;!#7?>W!tB@!-VX/!+G_+!#\F5g!$9S?!%W<E!#>cA49!-+\,!#tIu!#JY%z!#tI4:p!#8@PS=!#A{,4ZQ9!,Bv$!/,L$!%1e%4=Q1q!#8@7!#8F7S=If0Q:6f}fSf8f9fOfu!#7|R!$us2!%7^$1!$us,!}Y$!$j?,9tO!$j?82F!$j?59t!|&&!$w39M!t>4M!t>28y!t>:;3!t>68y!t>,!~o&6gQ1Q!'F{%!s;+!#3M5N!#7Z6IQ1efN!#400JO!#7[$J!sE$!tK$;AO2S=K!$p]<!-WH$Q!#:YDNO!$vp+N!#4P:!'j--N!#4P3!u?'=J!#7M,=K!#7M3!s$/!$vz2fO!w_4P!xw3H!w_;E!xw7H!w_2!s}'Q!s}3G!s}:3?!s}7G!s}'!xG'>Q1QfR!x\DR!x\<!'98/S=!',6%=LQ1IQ=;!xQ>SO!#=62MfT!#=6=!xm3KfRfR!xm-R!xm<!-r/,R!xm4!uP'=L!xm/;!xmD!wW'SO!%%D3!$KR,!wc:2Z!wc64L!wc+!$ut$4@Q1QfU!wcDU!u9%S=M!wf6U!wf1!%D:%=NQ1IQ3!/+q+S=O!wi5!$4-$=P!w>0PfWf1O3S=Q!#B#;R!wr3NfUfUO3S=S!wu+!tf0O3S=T!s[,!%=}%!wx$U!wx4!ue$S=UO2Q=N!sb%V!w~&3!/,N5=WO2S=XO2S=YO2S=ZO2S=[O!$uI67cO2S=!$6m,8aO!#Ox'd!#sq1=!$6Q08|!#sq3=^!#>F/!&sW/!sF$_!tF&:OO2S=`!tF,62!tF+!&&~/!tF$a!tF06!-e=4=b!tF0!,&m/!sF$c!$7\/4a!xU%d!$7M24bO!tV,!zh0!vF$eO!#v|2=f!ti0!sS&dO2S=g!tt5h!#Bx5=gO2S=!+bH1S=jQ=HQ=I!$m@3IO2S=k!#Lg$^fCfDfZp+01A!#=nNi2}!%mp%!$'m$}i2~!s7&!$1T$~S=lQ6>Q=MQ=[!,;8$!{:&O!%[z$!}K%Z!#FO'!yo/=\Q=]Q=^Q=_Q=`Q=aQ=bQ=cQ=dQ=fQ=hQ=jQ1!&E^a!$t<\!,@;,o!&,IH1Z!uf'!+\[1!$/W$Wf^!-fC$!wFM!w;%!w0%!~y+fkfU!vfW!#X-y!'~J,!&]a+!#FHBS=!#Ny$0Q=8Q8MQ!&]I<S=n!v]%If^fDfZ!&:3G!v]6O2!#p$$=OQ=!zET!$=U0!#Kf,!$tz'3S!$tz2[Q3V!$tQ+!#L=2!,q@'Z!'o/$=o!#pOK!$tB'98!$tY746O!-[Sy!,7j%q!#pYf!$q[-3=!$Ch&j!#pJ%p!#pC5!thE8h!#o1,!#rGfx!t&$qQ8h!$w@h6j!#Pv~!t1'!#Pv9!#icP!+{NC!-Xo0!$T3-!$v-%O!$v2t!#<s2>!#<s+f!,AO219!#st%EQ!%]:%3Q12f4f3O2S=q!sF&5f4!&}--=r!$vn%Qf6f5O2S=sO2Q9C!#Dh+=!/JY%=5!&qZ%!$vXD!#5-7!s+$!$vd8=k!#=a,f^O2S=tQ=if^p!#t@$!#?T+!sC%uO2S=vf2f9!#=}-<!#5~XQ=OeQ6>Q=RQ=YQ10Q=P!$vh:fW!$3m$9fQ!'<a3!sJ+!-Wy%I!#GE%O!$dX71Q4RO!$1s&PQ4RO!$1s+P!$v;|f[!u7%<mQ!$Cl;f5f[O2S=w!$Ci&f[!u:95Q4a!u:+TQ4a!u:-T!$ufm!$'O-!#F%,f_O2S=xO!$dg2f`O2S=y!#F&6!,Q$$!#`K=!sL%bO2S=z!#aqE=zO!#aq8!}d&jO2S={!tp4Q4DO2S=|!#Gu713fc!#Nb-}!u%GQ4lO2S=~!u&G~!u&3!$T\'!#4'/!#=V2S!#bv+!&m>@!#=Q-!+,E$!$-z'3!#=n73Q6X!+,U0O4S>0!$g3fJQ1V!ve$>1!$f$/S>2!#8tY!&ntB>1Q49Q!++Q'!#<,a8k!'r;0>3!#<0v8k!$[K1S>4!#<3y!+-W$!uG-5!$Dn-!+,N%S>6O8S>7!#<<S!'dcK8qQ<XQ6d!#;Z%4f3!#;Z,!#;W'5!,O3'f:Q1wO2f<!#;;]!+,>Gd!$FF-]!$FF$>!%4V,Q1IQ!s6/!#6E6!'qj6!-[u%!#<Q&dO2Q9Ef>fd!sC$f9f=fIfJf`p+01GO=!#<8X!w8$!$yw/f[!$yt/f[O3Q=w!$yq%f\O!$yn1f]O!$yk8Xf_!#9z89Q5uO2S>9!$RM'5u!#9},X!+,2X^O3S>:!$Fq;!,Ri/!#8>,6!/dW$!#8;2t!#Y/9:_!#8%G13fh!#^[,2S>;!#85E>;!#85W93Q3gO!++{9NQ5H!#NsK!#8117g!#810!+>lt!#88&<Q3u!#7#+!#6-v!t1%!$xEd!#9BC<!#9B:>!%B@X!#5vK<gQ<~!%/p$=qO2Q=qQ!#JG$9Q=s!#5h$;!+$1$=!#5hI!#5nX!~\%afh!~\/!}j%!'t>$!%/g0hO2Q9TfBfhp+01Sf9f=fAfMfN!#5>$KO>!#5/c7sQ>:!$y/&5u!$y/05uO3Q>9!$y/&4i!#571;Q4jO!$y/8\Q=!$`6-\!$y/J4DO3S>=!#i65<BO2S>>!$^1,!&:F2<R!#4,2S>?!#40/<S!#f$3>@!#3t5<S!#3t2S>A!$;]&0O2S>!&<$3h!#5l3:a!t]5!-PZ0:!+z|4>D!t]6:c!t]5E!#7Q0;!#6I$F!#7T213fj!#6l-!#7`8`!#7`4S>G!#7c8!$jy->HO2S>!%?33S>J!#7i6!%?63S>K!#H{H!'Mo'VO!#7w,S>L!sP&>L!#7g7!#HCa!#H3%wQ!#Co%!$zY~!t<'!#5t+6!t3Z>2!sa->7!#6W~!#ZB&2!'X7$9?!#Y~+>MQ!+8?/4O2S>NO2Q>N!s[&6f5!#E{1:Q1Qf7f6!zd%Tf<Q20!+8DJ!s+2!#7?S3p+01eQ>HO!$|f-F!#7;$!%1,/lO2S>!#7M/FO2fFflp+01W!#7J%EfQfR!#7]$O!++DD!#7LG=O1fy!$|y1>>Q>?Q>@Q>AQ>BQ>CQ>DQ>EQ>FQ>GQ>JQ!|o'!|i=!+G8'VQ=o!+G_>!,ci5!#Ab4l!#iE3!#S&1o!#Ak:!#S+$P!$Oh|=p!|hc!t3F!,XX'!t3~!#C0e!&kQE49!uC-!#jSf!,gGK!#jS\!$U;->Q!#FDy!#jV$!'Dr+>R!$`g[4;Q6^!sd-!#v}$!s$/!#7^Y!#7L70!+;W$!#6p+!s<$1!#V&09yQ!&{r$9!%Y>$!#jd$!#R/'6!#7Y19Q1Qf8f7!#7Y&;!s6$!$1K-!#5}+8!sw%8!06a$!#7{pf0Q<ZQ>O!#7+&F!#7-6!#U]YO!%3b~!%3bR=Q!$le%PfW!%3_78cO2S>S!$1],!#en+!'|]/000S>T!#Cj/8!#eG3S>U!#CP/!+[H/!sF$V!#G=&3O2S>W!$1],!/gn+!-3i/!tF$X!tF0=u!tF5Y!tF0=v!tF3Z!tF&=eO2S>[!tF,=g!#Fb7!#YN$\!#Fe4!%D'5Q4iO2S>!%D%4>!%D%6>!%D%4>`!$1J9KO2S>a!s0$f`fEfFf\p+01C!$1JN!zZ0!%5h5=TQ=X!+<t2U!%5e$>b!s90!#`&+N!#`&%c!#`&1c!#`&:!sn-fUO!#s#&N!$:Y0!t;/4N!t;-4N!#P',!s[$!#s#M1!%5;3fV!$;w0!v'$ZQ7Q!un&!#Qi+!s6$3Q>b!#R3$V!%4}3fW!%4z>fY!vS%8vQ!+iE2!sJ-fYO2S>d!v2&RfY!v29YQ4X!v2+RQ4X!v2-!s[$!v2O!v#&!t90!#S`,X!%4C$>e!#396}O2S>f!#39,~!#39+!|>4g!|>09J!|35!$:Z09!}q4i!#39&6O2S>!-Yv,=u!}q2=x!}f5k!#3A0y!tN5l!}[6=y!}[5m!tV&>\O2S>n!tV,>^!tV3{!tV5o!tV1!$@p4>p!tV7|!tV5q!#Mo2!#HK18e!$|l+!#tO;9_!%\$k!#pN$!#E<'!#@kB!#q{D!#q5[8NQ!#p`/!%Z}&O!%jGl4<Q>M!#aQ$1Q!$,3%>rO2Q8tf9!x`/!s+8!$j]7!s+$!+@O5b!#6o-[!#6o%s!#6o1s!#6o;!~A'b!~A1!%}&&!#BD%bO2fbp+01Mf9fGfH!$,K$!$zMO!#9W-!vV$!#Q;+e!%7NESfZ!#5F8ZQ2E!uv+SQ2E!#5F,!s[$!#58G!t'0S>t!#8<%0!#;8$!#5\,!wF'77Q!sL+!$>70>fQ>gQ>hQ>iQ>jQ>kQ>lQ>mQ>nQ>oQ>pQ>!-^kC!|V@PQ3uQ!,:v,!$DnC!t~'77O3!yt%!$lt&b!-RP1!x1O!#9E&fofY!uvT=mQ!$B_&MfbfHf^!$B__>dQ=!wf$!%4_S=S!#Fx%NfUfUQ=l!%4Y&=VQ=W!$ly&3Q1E!vP$p!&T`$!&Tj0d!s2+S>u!w8,<!0a#%f0!$ST1V!#dc$!sD$e!#?K12!yi8!$DzX!s%5!#d08!0#['5O1Q!0$s%!0$c$QO4O3S>vQ3YO!+{R-!#u\$^!smEQ!sm$a!sm%w!/~f%[O3!&;o,!tc9>w!tB/!,6h5!sL%v!sy9!#vvI!s+$!/{A$8O2f:!#\2,!&<>,!%~t1!sV%:!sV2:Q3jO!/|g5!sY-9!sY25!$1j6!#]v%:!sZ&7O2O!-6jm3H!zd%xQ!%9rl!#yP&!-7n%>yQ49Q!/{%K!#iJWy!u5$s!#]Fb!,6s9<O6!tND2k!tN-!v_a3tQ!%>G}:1!$K5%<1Q7t!|0%t!$K<h!y\&!%H>&!%?8e!wV9=O6Q!+<[X!,}Z%!s+%x!tv&7tO3Q:1O3!s9&2jQ:4!%?f,:4!%?f6!#^{[!%?p/i304__x!sL$30i314__x8!s4$1i324__x9!s4$2i335__x10!s5$!#8b$!&C;=!s%59Q10f8!%/,$12f:!&P&$!s<$;f7!#_W1=Q1Qf<!0ql$!sK'!sa&!s3$!,`h%!/{G$;Q!/{8%<!$j}+f>Q1If7!0dp'fB!sx$!#`A'9!tb$!sg$!#En-13!#<J$f9Q1If!0jg,O2!/{q$!#;~,If!,^2,S>!,fD%IQ>z!#<,2!#H+A!#H>B!%Bh93!sP$31!s+$2!s+$3!#Hn-!$Mx$=t!#GA$Wp+01IO1!&Ei%!s5&2p+0!&~1$IQ=v!#>x%IO1Q9v!#?E'I!#Zr$XfB!$N5$fcfl!%Cd$AOD!#AZX!wF&!$lR'>uQ!$l:,e!$lb%g01UafUp+01@!#?dUQ1!$e&W!#ma;!'tz/2o!%^1I!|#&TQ1Z!-/b$U!xT4!+?O%!$RU$O2f^fZO3!vwZ!$d^R=<Q==!y@'p!$b]+p!$jaR!tT0!uh%69!&j-'!0os$!$jV'P!'/5$0Q6!%Gx$ZfK!#fd1>SQ>TQ>UQ>VQ>WQ>XQ>YQ>ZQ>[Q>]Q>_Q>`!#xAD!%/p>!-[vE!#pG9a!#8>@5O!&1+:!#</Y!st/!#@Lv!#wy%[!#@Lb6]Q6\!tq-!-Z2&!#r=kTQ4ZQ9WO2Q12f1!+ID$9Q10f2!$]s/!$&m%Q!,;{$O2Q=!,s;$2f5f6O2Q9B!#qME!#q;@>a!#W2-`!#6E$Kf:f`f9!#ie-!#W4Y!$&v&1O1fm!|#X!{|=N!$$p6!$2i+P!#5vZ!#{`D!+A-+6a!#_UE!#zw[kQ!#zJF!%Jk,!#z-+!zgT!z^26C!,1j$>!%&d$oQ>rO2Q9{!s4&6f!z8@!z28!z+$!$N`$Kf:f9!ys,8!ys[!#W:%!/'W&5O6fH!%Yl-!s>$!/QI$!%Y`C!s+$!%YZME!+yi$O2f!+S+%i343AV!sN$34i352Uv!s2$5i362NEpB0136f0O1i371s!tW$137!#Y743!#:J$xO!wm%!%ZN%!+SoB!s+$!+Sh=!sz$nQ6EQ!+SS$uQ1W!$3c1!'mL9!#4l/!'sW,!'rv[8NQ!'rI]6]!&gV1!+l+eTf2Q8JO2Q!,_^$kO2Q1k!{:@!#6@+:sQ<h!'qu'!/-/$!{1HQ!+UC-=O2S>{Q!+U;&>{Q!+U0D>{Q>{!+So%>{!+U0':?O<Q:@Q!+Rw75AQ5CQ5EQ5F!%0}&hO2S>|!#p[+2!&_7+2C!#pS2}!#|k4fFO2S>!$#p4?0!#|j6!$f<3S?1!$?Q8!#8>$=!#A%X!+R>E!#GE;8!#@,F!,S}+!+PbaB!$BQB:FQ1TQ1Uf6O2Q<7Q!+PQT!s+$!$A8,!#>/+pO2Q1QfF!s/%9Q10f7!#QT$:Afpf7fFf8fBfh!#>>/!#7CF!+P~8!'z6::JQ:Kf0f|fD!&[M$!t<-!|TC!#:N$12f>f!+Nr;!{\/>|Q>}Q?0Q?1Q:LQ:Mf0f8fFf7O!&?eR!{Q'GO8!#:#%!%jh%!+K'Gq!sLHr!#8FGs!sL7!+MK/383EM!u9$38i393RZ!#:G$9i3:2RZpB013:f0!/;A@i3;3A1!{=$3;i3<2T!sk%<i3=2B!s2%=Q11Q4cQ17f\O1O2ei3>2TK!t/$>i3?2NB!s2$?i3@2ET!s2$@!+P,C3A2AV!sR$A!sREB3LOW!sS$B!v\Ci3C2HR!sR$C!sRED2Ht!sR$D!sREE2Hv!sR$E!x0H1!x0?!sL+2!sL=i3F8ri_pro!#8t$3Fi3G2KC!s2$Gi3H2K!u^%Hi3I1!w>%Ii3J2O!wb%Jf4f3f!t/%5i3K5ri_oki3L6ri_toti3M5ri_kri3N!s/$ci3O7!t@&!wT/5113K13L13M13N13O!u6-Ii3P1!va%Po").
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
  ltac2:(KReplay.run1z (kr_t_OverlayExcess ()) [] "#&jnp%1p%2p%3p%4p%5p%6p'2p'3g000Ng0000S10Q!s%=g00=gS11g00?8S12g01WJS13f0O1O2i201bpB112!sU%1Q12f;!sB%!s=%g008SS14!sq$1XkS15Q13g004IS16g004gS17O1O2S18f8O3Q!sR$Q15f<Q16Q!sB%f9O3g00>]S19!t4$6g00=BS1:Q1:!sJ%1S1;O1S1<f<O2Q11!se$g00<@S1=Q!sB%>O1S1?O2O2Q!sn'!sc$f<O2S1@!s\&3f=O1!sK%0!sN20O2S1AQ11f0f!sn&!t|'Af1O2Q!uT$f1O2O3pB1000i212Lx!v&$1!sS,@g003lS1Bf?!u[,S1CO2Q1B!sk%Q1CO2f>O2O3!tS'2f=O2g003PS1Df=!sC$!tP&f=g01ZES1EQ13!s\'!s?%Q1EfC!t|$3!uA/=!u{4?!vV%!t`%:!vQ&FO1S1G!t7%1g00;FS1Hf?g01[`S1IQ1BfA!u9,!wr$!ts$1]:S1JfGfCf<g01AQS1KQ10fD!vs-2fDO2Q1DfDf0O2O2i221zpB0122!z;+H=S1Lg00H]S1MO1g00IIS1NQ!s3&aLS1O!sP%IiS1PQ10f2O2S1Qf!sE$jS1RQ10O1O4S1Sg00JGS1T!s8$g00JeS1Ug00KIS1V!s;'L4S1Wg00LSS1XQ1Xg00M3S1Yg00MSS1ZQ!sQ&Q1WQ!sG$Q!sB$N7S1[!sB;[S1\!tt%OFS1]!uT$!tu$^g00OiS1_g00PPS1`!sA$7O2S1aO4g00Q3S1bO7S1cQ!t,9Q!t$$Q1ag00f=S1dQ!sk&=!ym+eO4Q!sk%fO7S1gg00QSS1hQ1XO1Q1gO8g00R5!t+,YO2S1ig00RWS1jf0f2g00SIg00ScS1kg00TCS1lO2S1m!y}$!s9$cf!wB$Q1lO3dg00UO!u^%f1O3S1nO4S1oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y'$6i274__x2!s4$7S1p!#4T&!ye'0!ye%0f!um$q!{H,2!s8%rQ1Df1!y7%sO2!}X%!}R$6!s+$7S1tf0fEfDf6O3i287__arith!t\$8Q15fG!#4C,:O6O4!t1$!|V/Q1EfGfCO2S1u!|D$Q1uQ!|Q'!sO%!sm$B!s>$!|H+2f!~\$DfC!sF&uO2!s$%!t08HfDO2S1v!t0&v!t04H!t0$v!t00!|}'!sF&v!t-'1Q1H!sO$=!s%1!#6\$=!s+-:!s;-!s%/!#7$%wO1S1xO1S1yO1!s$AS1zQ1HfBp,3hexfAfC!t\'B!t\1!tA+!sy0S1{Q1Hp,1MfAO1f@!sa%H!u?4!u0+F!tM3|f@O2Q1k!#:8$^[S1}g00l@S1~!#7$&GO2S20fEO2g01_9S21fE!#7G,BfH!v}0!wH$O2g00B\S22fDO1Q12n010!s#$20000!sI%f0!x@5JfFO2S23!wW%23!x@4K!tI$EfKf!tf$4!tJ3Q1DfG!sO%24!yQ-!sc$L!sc&LfHO2S25!sc0H!sc%H!sO%25!y+/!wl$F!wl&E!uZ'!wl'!wK+EO1fD!wK/|!z+%k!}W$}Q1~Q20fIO2Q21fI!vc0L!tZ0K!t/&22fH!v^@!uM$N!uM&NfJO2!sn0!s6$DfKQ15fOQ1EfO!t%+1K!tc$EfPfLO!#=|'!#=m$!xc&6O2S27!#:&$S28f5fJf<O6!#;x1!t2$1fJ!wq+!t#'QfM!t#&!tt$RQ1Bf0!tm,S29O2fNO!#4x$2f2fKf=O6!sT&QQ1BfK!uC0M!t'/RfN!t'&DfOQ15fS!#<,$!ss+Lf>O6Q1DfN!tK$fL!tk%JQ13fOfI!sp%fP!#69/P!vM%P!sq/Q1pQ1tf0fQfPfBO3!#5\&8fG!#5P:!t1$O2S2:!yX%2:!{,3!xc%!s?$!uW-O!tM%O!sG&2:O!#5S=Q13fPO2S2;!t3&;!t3;;!t30!uZ'!t3';O!#5V/!{P$N!{P&MfOO!{P9MO1!vp'!{P'!y\$!{P1Q!{P%Q!{P0T!t]0SO!{P+P!#30NQ13fRO2S2!#Fg$Q2<!uu:!sQ%SO2S2=!tH3Q1DfS!v#'=O2!sf=TO2S2>!sf0T!sf%T!sf'>!ve4R!ve&Q!u\+!ve3QO1fP!ve1P!ve5U!ve%U!ve0X!t[/S2?fW!vh,T!#3:C!uS0VO!#3<0!s6$DfW!sN'!sK$!t,'!}8'Q13fXO2Q!~v$WfI!~v4W!v+$fW!~v3Q13fYO!~w,!v[$9O2S2@fZ!}w-XfJ!~l%2?!sV%!sf-Z!sf&Df[!sh%f0O2S2A!se-YfK!~^%Z!sH&YO2!#:a$VS2B!vc&^!#4=-CQ1GfUp-!#B,$LQ1MO1Q!#H4%Q!#G|$!sN$DQ!#Gc%Q1U!#Ec8!#GE:Y9S2E!sB7f3O6S2F!#F\BQ1_Q!#G_%?O2S2G!#FR&2HO7S2IQ!#FM'!tP8!t,@g00e7S2J!t8'!t5%!v<,KO3S2L!tP-GO2S2M!tP&!u0A2M!s^-6Q1yO1S2NO2S2O!sf&O7O8Q1iQ1o!#G;$!#G/$!#F~$!#Fv&94__p!#G+$9!wl'9f1!#:P%!v/$PO2S2Q!zG'Bf!zL+O2!u#$!s=$GQ2NO2!#Fx59!|+&<f_O2f_fR!#8<&O5!zF$0!zl'C!ya&a!yo$_!yI:!y?E!wx/!xhE!w3+S2R!vLC!vD02QQ11f1!wy&S!un>`O2f`fS!un+!#W/+!u_$!#4p%3f_O!#3K+f_!y=/TO2S2U!#T_-!#7Y&Bf\!sO/V!wT%2Vf`!#4p$WQ!}M+]!sO/XfafXp-0!w+'!}R6S!}HYQ!}C:4O6!{6B!{n%!#Pa'2YO7!x8,!tQg5O6S2Z!y+Be!y+$!~c'!tQ/!t::Y!swH!}J,S2[O8!z%H!#DT$9i2:4__p!#7+$:!w{19f!x_%9f1!#8^$9f4Q11f2!}r&\O!#<j'Bf!#:/,f!#J'$f3!}m3!#Qm1!{1%!s+$:!{7+b!~R&!zC&2CO2S2]fbf^f1fUO6!~>'i2;3HLx!u-$;Q2W!#:9'faO!#]g%Q2X!tM&12;!tx,a!tx-!u9$1f\!tx&S2^Q2BfcQ1Bfb!{9/_f]fXf0O5!t>'^!t>%fcf]!t=$fcQ2_!t<5!#<H%!sJ$1f]fb!t4%`fTf^f0!#;C%;Q2`!#_K+df^!u7'f^!#_x%!sx&2]!wV$Cfc!sm%afUQ2T!sn/a!sn,eQ2TO2Q2U!sh'g01bTS2b!vB$Q1Gf[!}N5!#\d$!}S,!#:4TQ2K!#5Q/!#9^F!sS+O7!zx;!#4J2!#8i+!#@;$f0!y/%S2cO5!#D@3G!#Ad/!y7$DfaQ20!{>%!vQ%EQ13!z=%G!#d5&g017mS2d!#6P'!y>$!|'%!#d}$c!sr%c!sr$S2e!su2d!su0!#@y%0Q12g01d2Q13O1!#Be+2!tL%Dfb!th7cO2S2f!st-!#B>%2f!t^+Q12!t@%Dfd!si0!#9A$!tT2fbfT!tK/cO2Q!u7,fc!t9/!yL%dfbf^!#MX%!{C,!}h%fb!#IE8fc!wB0!t-$Dfe!{G&!{/$!u_2fO2fd!t{,!ua-!sF%eO!#iY5!um$1fd!tS:e!tS0g!tS%g!tS&e!tS/f2ff!tK1!vN+dfV!#GZ3!xn$1!vK%!tF6d!tF0f!tF%f!tF&d!tF0ffe!tF1g01eOfc!v~%!#ng,e!t5,!tS&!#L5$f!#Ah$O2S2g!sD$HfgQ!#ib$3!tU-1O2!sW&!#L-$Q1Hfh!#Lf%gf!#Yx'!#L]$gO1f3O!#7j4000i2<2FzpB112<i2=1L!s1$=g00D6S2hQ11fe!}^'!t,&dffO2S2i!s5'!t~&!sv%S2j!sP,!vn%Q1!#_N&cfeO2S2kg010aS2l!|P$0<eS2mQ1G!x0'O2S2ng01g0S2o!vL%Q2k!vM%2jQ2nO2p,4HEXFfc!tk%3O3O3!sB$oQ11fg!wi%!tT'efhO2S2p!s5+g!t}/qQ11Q2i!ts,dfgO2S2rQ!tn$Q2mff!sX%!th%sQ!tc,r!tc&qQ2s!tc,d!tO$!tb&sQ!vc$!sU$pO2S2t!#3{%hQ12!tt/ffiO2!s2'!sB$!tr'!u@-!sZ&BQ2p!tm+Q12fh!tn'!tT,e!t0%!tS$tg00fdS2ufjQ20O2g00DQS2vQ1D!s8&!u{$0fj!yL$!s?%k!s?/k!z%,zQ1Hf!xk'h!sY%O!#Si4hO1!vU%!#Si+!}g$!#Si0l!#Si$l!#Si/o!|}0nO!#Sf'kO!#Sf>Dfl!uT&1gKS2w!t:$!t4$mO2S2xg00n`S2y!}='9!#mT$Q1~f!#v[$2zQ2yO3Q1s!w?'q!sI,!#l4$2{!sI$!yS'|Q1s!sI,3f!y8$}!sI-g01gg!t,%f0n20!u1'1!u2$!}6$>1ypB012>i2?1!#A@$?!tq&2|!}D$>!s+$?f0Q20fnf1O3i2@1HpB212@O4!tO&2yQ2xO3Q2d!s4&1k!wy0l!wy&k!v,%~!{5$30!x#4kO1!xC%S31!x&,jO2S3!x,,f0Q21fo!w}0r!w}/S33fqO2S34O2S35!x-%n!x-<!um$0f:g016HS36!}0&l!tz$37!zS&9Q1DQ12Q!s7$!#9c$!{l%37O2S38Q37O3O!#6V&37!|=&!sO$38!{u%!ya$!~8'mfnO2S39O2S3:Q10!#G`0!#Lc8!#s_$!s+5PQ10f3O2S3;f4!#Bb&O4!s2/S3<f2!s\6!vB$=!s\=>O4f!#C]'O4!#N4Cf!#M'Y!#D@E!#x-%yO2S3?!#NF&3@!#Mf:6O6S3AO7S3B!tb~!tb%!#py$wO1O1O2S3C!#F9G3C!#F91S3D!tx[c!u|;7O6S3E!#P7-gO8!s$%!#OJFi2A4__x3!s4$Ai2B4__x4!s4$B!#Of$!#O^6!s%%q!#?K1!z_$Ff5O!#?d25O2S3GQ11f5!#?g&3H!#E,+3O2f8!s[,2!zr%IQ1Df4f5O!#?B7!s++!#P:0A!s+$B!#PF2DfqfrO2Q11fp!tP$fofpQ20fqf4fHf_fcO:!#J<$i2C3z22!s3$Ci2D3H!s3&DO!$-e%fmQ1GO3g01hGflfjQ2~!#5T&!t%$!#5?&Q!#3p$!~_%J!#3j09!#3A+:Q39!#3_-9!#3_/:!#3_'S3K!#3b+nfo!s:%LQ!#3P8!#cWE!{bFa!};+M!yu,cO8S3N!yr$jf0f2Q1mQ1nO4S3O!z%;S3!#qJ$AQ1r!x#/S3Qf0fofaO2S3R!wG%!w@%!w9%f7Q3JQ3KQ!u^$!#_y[!#Y1:FQ2R!|G-2RO8S3SQ1iQ!uA=!{z&!#c1,26O2Q!#_h6S3T!#WZ%!{m&pO2fpf`!#_p&!u`/O1f8Q1Gfj!ug/!udB!wK&!~?<S3UQ3QQ!vw7!t402c!sA02dQ10fn!tK$1Q1HfmQ1IQ29O1S3VO2fk!#kW'\Q1Gf0O6O5O8i2E2E1!si$E!#>Y/k!|'&jflO!#CT8jO1fiO!#CT/i!#CT-2yQ21fn!#>N/q!#>N0WfpO2S3X!#<p$2fmO!#>K:e!#C=%nO2f0!#[r%@i2F4LOWR!uN$Ff!y?$1!#Dq'ufm!tJ0p!tJ1YfoO2S3Z!#F['mQ!s3$11Q3ZfmO!#Ft+nQ3X!s?&Xfn!s0&0Q1BQ!#AD$3!#FA3oO2Q!#@oD!#58$oQ34O2Q!#Er%!sh'!v6$[Q21fp!u;0s!u;,S3\O2S3]fr!uG%^O2S3_Q1lg01ieQ3[Q3^g01A6S3!#\s$kQ3[Q1l!#gp%kQ3^!s4&!#Fz02z!s=&1!#F_%3a!#K;'!#F5$!sO'{!sO$!#Fw%3bQ3a!s@'}!s@-g00o@!#Fn@G1m!x2$Gi2H1n!s1$H!te&3!$Bm$G!s+$H!#Fn$qf4!}C&@!u34!tq&S3c!u<&D!u<'d!u<'D!u<1!u]+e!uE0fQ3d!sI,!#I>$3g!uN01jN!uN?!uI%!uD1f!uD1fq!xL0t!za1hfsO2S3if1O3S3j!uh%O4O3!#IW'1lQ3_!#IW'1l!#IW2o!}|&nfp!z2%S3k!~#4nO1!{V%S3l!~&,mO2S3m!{@%f0Q22fqO!#Hy@S3ng01R3S3o!#=E%g01RSS3p!#<p%!s;$3S3qg01FaS3rQ3qO1O2Q!sH+q!sH&sQ3rQ3s!~/$frQ1?!|<%!sJ$r!sJ&t!#5I%s!vz$DfuQ2AO2i2I2L!#tH$IfI!#5@%Q1Dft!#Qr$!#Jf'sftO2S3uO2S3v!#=}0uO!#Ji1!sK$wQ3u!#>0-u!#>0/w!#>0,x!#>0+tf!sb$yO2S3z!#;S,!#JiA!#IM$f!#Jy63;f4Q3=!#J-0f4!s`24Q1QO4S3{O4!#J;E!#nH?!#Gp$:!$9w,7O1O1S3|O1S3}!#49$~!#HC,FO2S40!#H9'!#G_A!tJ?40Q1dQ3~!srK!#JMb:Q1x!uF$41!#Ay&42!tqB1!#JK243!tvw1^Q1_Q!vu+S44Q3AO7S45!#A?+HO8O8S46!#s/OA!s+$B!#AW0!s%+1f3!$On$Df2f4O!#J@24O2S47Q1!z/$!#J@$48Q19Q3If7O2S49!sB&?O2S4:!#Iz-S4;!#J1L!#;q$xfyO2S4<Q20fvfxfwf;f3fffjO9!#Ab4i2J3G1b!s3$J!uT$Ef0O1Q3rQ3t!#I]'2mfrfsO2S4=O2S4>!~g04=!~g2!sK%?Q4=!~g-4=!~g/4?!~g,4@!~v$!#VA4!~SW3!~L-!s22!se03!~X$O4O4S4A!~XBg01H[S4B!zMVag00cmS4C!{b-6!#|gZZ!#IH0!{$X!#RO:4!#:^$!#Ob%>oS4D!#>G&9f4Q2SO2Q!zIH!#QN/wfxO2S4E!{s/vO2S4Ffufwfvf3fNfefi!zX9K2NE!t}$Kf0O1i2L1si2M1en200112L00021112M1112!#`c$L!#Rc%?!#FY$qfu!#Ev'!s2%11fufqO2S4G!s@+rf!$Mf$fv!#SM&w!{S%H!u<%sfwO2fGQ3vQ3xQ!#:?&!#:BIQ!zh+3>!#9v53;O4S4IO4S4J!#]6}3M!#5^%K!sgC!#7>[44Q3EO7S4L!$'\B!#|,FL!#:k&2YO7O8S4M!#[<L!#7W5B!#[+J1O2S4Nf5O2Q!#Zc-5!#Zc$S4O!sV1Q1Bf!$NP,S4P!#Lg$4Pf5O2S4Q!#Z|c4<!zO$Q1GO2S4Rfvfxf{fwf3fOfffj!#Zx+N4z115!s4$Ni2O4H!s4'OO1!u$$5Q13fxO2Q3h!#Ch'3y!#gG2y!#C3+zQ3y!#CQ-y!#CQ/z!#g<5u!~<%SO2!|2+!s%/!wA1!s%?g00Y]S4TQ1Mg00Z=S4Ug00ZiS4V!sD%\dS4W!s1%:HS4XQ!s%Rg00:gS4YO1O1S4Z!$Uv'4[O1S4\O1S4]O1S4^O1S4_!sA%`O1S4aO1S4bO1S4cO1S4d!xe%eQ!tg$Q!tb$Q4dO2S4f!s4'`O2S4gO3O3g00``S4hO2S4iQ!uU$Q4U!sb1bO2S4jQ!u_']MS4!$WS$0^6!s-&W!z,+l!s\'aO2S4mO3!s6'[O2S4nO3O3Q!t=%o!t='!s/+!tO5!u<+fQ4m!sb-p!sP'!s/>!uE;cO2!s71_O2S4q!s:'k!s+$!u=+^O2O3!sV1]O2S4r!s4'XQ!wz$2S4s!#xw$!ts+t!tO't!ta4!t|>!s\>t!s/XU!vb-!uY2jO3Q!xv%!u%&u!sm=u!tKX!xS5o!#:6&!vL'!s$c!#r,D!#:z%>!#qY%;O2O4f>!#N84!sD$=O2O4O4!#r;+!sd,!s6%!sL$9O2S4vf6!#CW+!s[$!tS8!sW$8O2S4wf>!#D0,!tP35!sQ&>!tP&>!u<83!sL&<!u<1!s:$:O2S4xf7!td1!#=\Cg016jS4y!#<KN!#LcCdg00dTS4z!z'$1Q1eO3S4{!#<4'!#pm8@O6O7!tBX4{Q1_Q1^!t/BAO6!$C-0!#SaVeQ1d!#ku+!#S1e!$OZ%!#R+$>O2S4|!#R:,:!$iQ,4}O1S4~O2S50O3S51!tSK!#B;q!#VzI>O1O2S52!#Rc/!v0G!#xW+!si&3!#TX+54!u',!wnB4CQ!#Uj'!#C4$!vEX!#Df]J!{f&2KO3S55!uyH55!#rn/!xL/!w=F=Q4~!vR%6Q4CQ52!uv+!utq!#YYH!u<[:!u<+7!u<$3!u<z!x2AL!zw$1!zwI!#\A$O!ufR57!#]`/3|O1S58O2S59!sp&S5:!ulF!vrH58!vr%;!$&K/!#aD%5<!#5$f5;Q4C!#5$/3}O2S5=Q4|O3!t0h<!#3U1!#6~c57!w1+>!tia6!#`}05?!suC!#R=^!#;&9B!#<3$!u=_9!}&$!#d|'5@!tsZ!tp:C!$Z}B50Q1_Q5=!|Z6!tNgDO6Q2H!s|-!sN:EO6!$1T&!s$=!#UXRi2P4__x!sF%Pi2Q4__x!sN%Qi2R4__x!sV%Ri2S4__x8!s4$Si2T4__x!#V:$Ti2U5__x1!#t]$Ui2V!s5$!#pQ$Vi2W!s5$!#rA$Wi2X!s5$!$3>$Xi2Y!s5$!$3?$Y!#W9-i2Z4__p!sO%Zi2[4__p!sN%[i2\4__p!u/%\i2]4__p!u/%]!#Sb^!#UF/2mf7f1O2S5A!%9-$!#UC%5AQ12O2!%:M%3dQ1Df8Q1Bf7!$LQ$!#Y,1!$xF$f!$xE0fA!s>%Df:!%'0&4Q10f6f<!$QU2!#YJ2!$wh,S5B!#YJ$5B!tI'!sl$=!$z:$!sf+!%<v$!$5h$!sI&?!sI2!t%$6!t%,!%:l$1f=!$]U%Q11f@f;!$Iu,fBfA!su+C!th$f=!%;Z%!%;e$Q1Df@!%1;$1fC!sT%!v90!sA'!v90Q12fC!$}x&!t'$BQ1BfC!vF$3Q19fP!v_%B!sZ&fR!tk$Q!%?n$fT!#\D=!s+q!#]:<P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!#]v-!s+$Z!s+$[!s+$\!s+$]f!wB$|fx!xh%1<f|!s0&!vs&{!w?%yfz!v_+1Q12O3S5C!s6+2m!#hO$O3!#~z+w!yo/DO!$a_&w!s0+|!s0'Q1Bfx!sT/E!s@$f}!sS&f}Q5DO2fwfy!sW,|!sW/F!sN+!s0$3f|O1f{fxf|f2f4f9fCfHfIfJf3fLfOfZf[fgfkflfnfoOU!#j0,N!#`V$i2^2MA!s2$^i2_2LT!~k$_f0O1Q4Hf0i2`2G!#jQ$`f0O1!$&M,2110!s3&i2a!#6>%aQ4Gf<frfn!#rF+qfrO2S5GO2S5H!#31/5GO!#rF0!sK%IQ5G!#a\,5G!#a\-5I!#rF+5JQ4?Q10Q3UQ3Qf0fsfeO!$>}$8S5K!u`/Q5HQ!sU+1!$:tm3MQ2RO7S5!#hs+5L!#9JBS5M!uk$7Q19Q4NQ2SO2S5N!|1/S5Of0fufM!uG'!uD/f`!$vM$1!$[u&!$X_&o!$3[$O!$[u'oO1!$S|$g01jnfqQ!$Z=$sO2S5PQ1IQ3\O1Q22fsO1foQ4>Q!#v;&Q3P!vs%tff!tR7g01S3fs!sY/!#vnB!#unCQ2H!#>fY3MQ2Z!#?LD!#C3D!#}n,!t9>H!#QD$O!#v,k2P!xy%f4O2Q48Q49!s6$7Q4:!#l_S!#lY,EQ11f!%Br$S5Q!#uy%5!#uy5!xC&O!#9b1!y0&!s=&!}`%!s8$!$4;&6!#X%,5RQ22!yg$O!%/3-!${G%g00;cS5SQ5RQ5P!z`$!s1$!s7$!zT$Q3\!z{%!#ls%!#ut,g00FUS5T!sR+fv!{L%!#3N$RO2S5U!#;L$!sF&w!sF/!t2,fxO!$_u,!s+%!s^&!sl%Vg00G=S5Wg00GYS5X!sa,yO2S5Yf1O3pB!#5M$b2Ha!x>$bQ5VQ5W!sp'!u[%Y!t70!sK$!u7,Q5E!tp$!u,1Q1Bfy!vZ-!u:8Q1Bfz!sK1!uG2!t[%!u2-Q1Bf{!#9@-ZO2S5[!uB,!u<=[O2S5\!u?1!#DR9!$YU=3<f4Q!$XK&!#f61!$5CH!#y_D!}f;@Q!$T_0!sd9!$V&[!#O-<8O6S5]!tI/c!#K:Z!#3B/B012Z!wJ:9Q1A!$2O&3Ff6!#ym'3If9O2Q3I!#ByW!#B=/!$$S$|f}O2Q11f{!$m1%!#3$,{!#3$'!~s%5Z!~s9!}Q0{!#:W%!z5$\!~e%fzf{f|!sy&f7fSfjfnO;!#4h$i2c8__sat11!$Jx$ci2d!s8'7!s8$di2e!s8'!#5@$ei2f!s8'!#5X$f!#5X-!s+$@g01lK!#:{6!w<9!#q`2!#s`$\O2S5^!s:'s!s='YO2S5_O!#qk'5`!sf&5`!#pi-!#o}8!#oS+!s6%Q!$?4-!|l$!$'|F!#mArQ!#m<+aO3S5!#jx'3AO!#l|X5a!#l|03E!#ldd!#e4'!#^l%b!#ce/!t&C!#@%^!~c1!#@%Z!#4-S9O6S5c!#Yr[!vlA!%?0$<O2S5dQ1_Q5b!vg'!t\::O6S5e!t\/!y-Wd!w{1!#Bh-!#6XkB012[!s+$\!~T?!#XD1!%G#$5fO!$BO-5!$xN$!#VC%3aQ2\!#7@%9!#BJ2f7O2S5gQ11f7!$Bs&5h!#U4+7O2!%mi$!s7%<!sV%i!#YY&5i!s`&?O!$f@@!#8E[!s+$!#S\%!#SV$z!$:v$4EQ5QQ!#S-,4SO3fufwfzfvf2f4!#EI&fmO@!#7a$!#6q-O2faO9!#L>&{Q1HfqQ5!%NR&fo!#E['O2g01mkfr!#L^'qft!$|X'qfs!$g4%q!#F7$tO1ftfs!#Dv-!#P8'ufg!#Mo7;f1f0f<!$<H1!x_$!$aP=S!%D8FQ3Tf0Q4Ffv!%-N$!tJ43O?i2g2X!tf%gi2h2X!$`q$hi2i3L1v!s3$ii2j4L11!t1%j!$\j+qO2S5jQ21fqQ3iO2S5k!$_\0k3TOU!t[$k!$_[&34fo!$]\'3^Q!$|A43c!$|8%1!%i$%5l!#G]'!%iX%5!%kC%Q3e!$|A-5nQ5l!s@'g!$|80oM!$YxC>!s+$!#T_&5n!z7$!$|-%Q!$YL+!t/&2yQ3^!${y4!$Y,$!$Xn$!$Xd&!vP,r!v>$2!$XsFQ1K!t5'nQ2uft!vV%vQ1D!s2&11foftO2S5!s@,ufp!s@%p!$Cr&qfvO2S5p!#Az$vfqO2fE!#SK?!#H#A>f2!$,j,!#H+44IO4O4S5q!$CQd!$xG~!%I@'!#9mA!%GF$M!#mnK!$D',!%Gp$O!$C:z47f5O2S5r!#8/$Q11f!%jZ&S5sQ!$C/$4QQ11f5!%Gn8!#7:O!#U5$5Qfvfwfufz!$L$':!#3a,!$oU'Q11Q15fx!$Jn$5fxQ5!%jD$!$Ja3!uV7!s%4!#Fo2!$<+'r!s/'nQ!#Fb$!#Fd'!$8a&!s//!$8X/!%&uI6O2S5uf:!{[-:!{[2:Q4vO4!s?8!sp/7O2!#Gd0!$7g4!s^3!$7&'4x!t/1Q!s1+4wf5!$6~Q!#A%A1!#{tP!s=9!#b~,!sH;!$0dI3?Q4C!$+E,!$0dE5:!#GbZ!%,d;<!#{jF!#~KD!#}vD!#z7P=O6!$Xb0!wU\!#IdS>!v0H!#~G+!sm:?!#{y8!#61WP!s+$Q!s+$!$x<$S!s+$!#m}$U!#6U/B!#HI,!#47L11Q1B!$cr$f4O2Q5N!#GF$f;f6O2Q1Df6f:O!#wg+8f3!#xx21f9!$dP58!#ws&Df8f!%r>$f;!#I'%fAQ11f6!#v~&!#Hs-<!&$l&!t<$;Q1Bf<!tO$3fG!#HbO!#8`N!#v6F!#I@5!#I:$vf{O2Q4<Q4FQ4R!#t#+!&'8,S5vO!#t|&!s0%f|!s/+Q5vO2fwfx!sa&!#b9$w!sB&ZO2fzfvf8fBf3fOfYfZf[fffjfkOH!#:G4i2l2MB!s2$l!xz$!#t9$5pf!#DB$!#t3=!s[$aQ5of<!#t&+p!#G;$xO2S5y!#t&0xO!#t&1!sK$zQ5x!#t&-x!#t&/!$V`+S5{Q5I!s;$MQ5Of0fsfc!#Jp/!%'f/Q15fvfpO2S5|!s5$!t+$3Wfs!yy%s!%{5/3`!sD$Y!#=C$DfrQ5|O2Q3o!#Du%!$w?+fuO3S5}Q3rQ5}O!$w90fvO3S5~!sB$~O!#Id$3ft!$w8-fwO3S6!%T;%fx!|_&2@fvO2i2m2L!t`%m!#>dM!#>X1!#^>+!#^;$ZO2Q!#^;,!#>@+!#><>!#<d%6!$v=$!#Fm7!s+-5u!$NU-!s23!sI$3;f6!#>C%5!$N'$!#=:a41Q4CQ5!$:0h1Q1_!srj!%sR'5=O3!#H51!#9uW!#I@E!#@8+!#^5~!#btD!uc/!#^Dz!uh%!$:E'Q!#]v0!#?7f;!$;pH!%nA7!v@@a!v@0S61!#>0s!#=pU4!}I$f!$4}%6!%n6%Q1Bf!$ih$!#7@%5g!#^}59O2S62Q11f9!$5036O2S63!#^}&6!$9N&f@!sU&!&Lr%1f8f9!#^{Q!#=3N!#<s:Q1<!$3G$1fzQ13f{O1!#=&%Rfvfwfzf{fxQ5wf3f6f8!$k-$fmfnOB!#9g4fsf0O6i2n2E!#7d$n!$|,&60O1!#:,+yQ3\O!&+1%f0fv!#9t&fWQ3]fD!$sbQ!#V]D!$zLXQ4C!zc,!$zGD61!sHC!#WjD!#Hi,!$rB&!{s%!%E<A!#V0O!{O$0f1O3Q!$zv'5lQ19Q3Gf6O2Q5s!zh$3!{O5Q1Bf!&A,,S64!|3%64f6!#fyG!#VYG!z:$wfxf{fv!z5$!$r;$;!z/5O1O!uw%K!#B{'!${Q9fSO4!#Du%pO2fBQ5yQ!#A~&!yzh!xmr!{0;!$yFC3MQ61!$2A0!ySn5mQ5rQ2g!#\A&!%1>$!%T$ju!%#b&tQ1GO2ftfufxfsf3fLfcfg!#\M8O6!#GK&fqfpO3g01omfpfn!$9N'q!#kb%oO1f<fqfn!$<@/!$<[%!#4q&a!%=y%r!uh$1!#m$$3VO2fo!#4U%mf`fq!%L;%5i2o3E1!#HK$oi2p3L2!#jI$pQ1}Q5jQ2yO2g021MQ5jO1O6Q5k!#j6-q3UN!#QI$q!#J~/1!#J~&!v`%212ai2r3HI!#R&$r!sSEs3HN!#l1$si2t3LIP!s3$ti2u2HM!s2$ui2v3HR!&V6$vi2w3LE!uA%w!s+%i2x4LE!$|%%x!s+/i2y4GE2'!s4$yi2z3G!sa&z!s+$l!s+$^i2{2SV!s2${i2|3M!sr&|!s+$Ji2}3G1a!s3$}i2~3L1!%Q9$~!u\$!%6B$}!#ku$!ud-121!#ks,@!s+$~!sL?!w2$303G2bpB2130i313G2!tG$31i323L2!tG$3!xQ$3!t#$31!tGG32!tGE33RRY!sS$3i343H!#LJ$34i353HWi!s3$5i363E!s@&6i373E!%E&$37i382R!xf$38i393GV!s?%9i3:3GEQ!s3$:i3;2Ht!s2$;i3<2Hv!s2$<i3=3G2!sX%=i3>3G!$TW$3>i3?2B!t?%?i3@2B!s>%!vn%<i3A1c!s7$Ai3B2!tu&!#3#$!%MQ$Ii3C1r!s=$C!s7$Hi3D3tau!s9$Di3E1!tR%Ei3F2a!t8%Fo").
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
