(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

From Stdlib Require Import ZArith.
From Stdlib Require Import List.
From Stdlib Require Import Bool.
From Stdlib Require Import Lia.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import RefDeflSafeZ.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayIface.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff1.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff2.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff3.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayHuff4.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayTF.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayTrees.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayBlock.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only.Z Require Import OverlayDamage.
From OSSVerify.Proofs.zlib.example_large_fuzzer.lib.ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_OverlayExcess () := KReplay.lz_vm "##\9C99OSSVerify6Proofs4zlibDexample_large_fuzzer3libNubsan_agrees_alloc_forced_only1Z<OverlayIface4histI47Corelib7Numbers7BinNums1Z00C56Stdlib6ZArith6BinInt1Z2leK!s`?1C:!u2s=!u2&Excess5TreeX3c1h!u8,4Init5Logic2eq00!v^u!tR12Gs!u{@2!sD=8positive03!u683and00!sfG1!sKG2!x7<3add!xT>t!vb~!vb$3lev!tk=mul!{k~face3fib!uZ~!uZ$9lev_rangeC!xZ78eq_ind_rK!sD19Datatypes4list01I4!vF&9micromega:ZM!s1';!v[%!u6$00I!srA0K!sr56VarMap1t03!sD@2!sD@!tt7!sD,!tF75Tauto8GFormula08!sh6=Ring!ua+7!sQ'0C!su;5eKind!u|=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op2!x38!sp22K!v>A!t8J5!sm<6option02!wn<8B!up&!sH6!{C-CZ!sT$Checker_soundK!#8G:1!xe=bool!#6V-!sF81!tZA=!tZ0C!{U<4findC!t9<andb!#5P<le!sC?t!#4b~!#:z$sz!t1~!t1$7Gs_mono!|OF!{2F3!t}~!t}+step!t6~!t6$6lev_eq!#8y76!#8y$!tQ~!tQ$5Gs_16!#CI~!#CI,HR1!ub85proj1!#>Z=ax!sC=sub!s{=!#AD<;lt_ge_cases!#E-8or00!wa<sym!#3aA!tI=6leb_gt!sF<8max_spec!z>~!z>%ar_low!#4g;?andb_true_intro!#7,73and01!ucAle!sF>tb_l!v'=6eq_dec!wi26Specif7sum!#86$!wo83not!#3yE7!#;BH1!y=85False!#9_>lis!#B$8!#CX:2!t^D5Psatz06!sOK!#><<3nat!sEC1!u2N1!taK4!#86=3Pol!#L\>1Z!#8u7!xF36!#9AD4!#6^~cess5ar_X2!t4~!t4$8sz_facts!#5}<pow!sC<>pow_pos_nonneg!{N84True!#U}=:pow!sf&!ud~!ud&lack54!#UL~!t7$:ar_touched!#4n@ge!uj~!uj%ar_plain!#E['4Bool!s'$<andb_false_r".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

Lemma zsum_point : forall (x v : Z) lo n, lo <= x < lo + Z.of_nat n -> zsum (fun b => if b =? x then v else 0) lo n = v.
Proof.
  intros x v lo n Hx. rewrite (zsum_single (fun b => if b =? x then v else 0) lo n x); [rewrite Z.eqb_refl; reflexivity | exact Hx |].
  intros i Hi Ni. replace (i =? x) with false by (symmetry; apply Z.eqb_neq; exact Ni). reflexivity.
Qed.

Lemma zsum_point_out : forall (x v : Z) lo n, ~ (lo <= x < lo + Z.of_nat n) -> zsum (fun b => if b =? x then v else 0) lo n = 0.
Proof. intros x v lo n Hx. apply zsum_0. intros i Hi. replace (i =? x) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity. Qed.

(* [comment removed for export] *)
Definition sz (l : Z) : Z := 2 ^ (15 - l) - 1.

Lemma pow15_pos : forall l, l <= 15 -> 1 <= 2 ^ (15 - l).
Proof. intros. pose proof (Z.pow_pos_nonneg 2 (15 - l) ltac:(lia) ltac:(lia)). lia. Qed.

Lemma sz_facts : forall l, 1 <= l <= 14 -> 1 <= sz l /\ sz l = 2 * sz (l + 1) + 1 /\ 2 ^ (15 - l) = 2 * 2 ^ (15 - (l + 1)).
Proof.
  intros l Hl. unfold sz. replace (15 - l) with (Z.succ (15 - (l + 1))) by lia. rewrite Z.pow_succ_r by lia.
  pose proof (pow15_pos (l + 1) ltac:(lia)). lia.
Qed.

(* [comment removed for export] *)
Lemma find_spec : forall fuel (a : hist) bits u,
  u <= bits -> bits - u < Z.of_nat fuel -> a u <> 0 -> (forall l, u < l <= bits -> a l = 0) ->
  rep_find fuel a bits = u.
Proof.
  induction fuel as [|fuel IH]; intros a bits u Hu Hf Au Z0; [lia|]. cbn [rep_find].
  destruct (Z.eqb_spec (a bits) 0) as [E|NE].
  - assert (u <> bits) by (intros ->; exact (Au E)). apply IH; [lia|lia|exact Au|intros; apply Z0; lia].
  - destruct (Z.eq_dec u bits) as [->|N]; [reflexivity|]. exfalso. apply NE. apply Z0. lia.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Definition rnext (a : hist) : hist := rstep a (rep_find (Z.to_nat 15) a (15 - 1)).

(* [comment removed for export] *)
Lemma rinv_step : forall t a, RINV t a -> t < K -> RINV (t + 1) (rnext a).
Proof.
  intros t a [OK T KR KC (v & tau & Hv & Ht & HR & LOW & AV & ET & NB)] TK. unfold rnext. change (15 - 1) with 14.
  assert (B0 : forall b, 0 <= a b) by (intros b; apply (proj1 (OK b))).
  assert (T0 : 0 <= t).
  { pose proof (Rm_nonneg a v B0 ltac:(lia)). pose proof (Tc_nonneg v ltac:(lia)). pose proof (pow15_pos v ltac:(lia)). unfold sz in *. nia. }
  assert (A15 : 1 <= a 15) by lia.
  destruct (Z.lt_ge_cases 0 (Rm a v)) as [RP|RZ].
  - (* [comment removed for export] *)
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
  - (* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
Lemma Gs_cnt : forall (L : list Z) (v : Z -> Z) Lv, (forall i, In i L -> 1 <= v i <= 15) -> 1 <= Lv <= 16 ->
  Gs (fun b => cnt (fun i => v i =? b) L) Lv = cnt (fun i => Lv <=? v i) L.
Proof.
  intros L v Lv Hv HL. unfold Gs, cnt. rewrite <- lsum_zsum_swap. apply lsum_ext. intros i Hi. pose proof (Hv i Hi).
  destruct (Z.leb_spec Lv (v i)).
  - rewrite (zsum_single (fun b => zind (v i =? b)) Lv (Z.to_nat (16 - Lv)) (v i)); [rewrite Z.eqb_refl; reflexivity | lia |].
    intros b Hb Nb. replace (v i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
  - cbn [zind]. apply zsum_0. intros b Hb. replace (v i =? b) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Lemma cnt_eq_one : forall (L : list Z) i, NoDup L -> In i L -> cnt (fun k => k =? i) L = 1.
Proof.
  intros L i ND Hi. unfold cnt. induction L as [|x L IH]; [destruct Hi|]. inversion ND; subst. cbn [lsum].
  destruct Hi as [->|Hi].
  - rewrite Z.eqb_refl. cbn [zind]. enough (lsum (fun k => zind (k =? i)) L = 0) by lia.
    etransitivity; [apply lsum_ext | apply lsum_zero]. intros k Hk. replace (k =? i) with false by (symmetry; apply Z.eqb_neq; intros ->; tauto). reflexivity.
  - replace (x =? i) with false by (symmetry; apply Z.eqb_neq; intros ->; tauto). cbn [zind]. rewrite IH by assumption. reflexivity.
Qed.

(* [comment removed for export] *)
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
(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)

(* [comment removed for export] *)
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
  (* [comment removed for export] *)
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

(* [comment removed for export] *)
Definition hlam (b : Z) : Z := cnt (fun j => lam j =? b) L.

Lemma lev_hlam : (forall i, In i L -> 1 <= lam i <= 15) -> forall i, In i L -> lev hlam (rank i) = lam i.
Proof.
  intros Hl i Hi. pose proof (Hl i Hi) as Ri.
  assert (B : forall b, 0 <= hlam b) by (intros; unfold hlam; apply cnt_nonneg).
  apply (lev_eq hlam (rank i) (lam i) B Ri). unfold hlam. rewrite !Gs_cnt by (try exact Hl; lia). split.
  - (* [comment removed for export] *)
    unfold rank. apply cnt_mono. intros j Hj X. apply Z.leb_le in X.
    destruct (Z.eq_dec j i) as [->|N]; [lia|].
    destruct (before_total j i N) as [Bf|Bf]; [exact Bf|]. exfalso. pose proof (before_lam i j Hj Hi Bf). lia.
  - (* [comment removed for export] *)
    unfold rank. rewrite (cnt_at (fun j => lam i <=? lam j) L i ND Hi). rewrite Z.leb_refl. cbn [zind].
    pose proof (cnt_mono (fun j => before j i) (fun k => (lam i <=? lam k) && negb (k =? i)) L) as M.
    specialize (M ltac:(intros k Hk X; apply Bool.andb_true_iff; split; [apply Z.leb_le; exact (before_lam k i Hi Hk X)|];
                      destruct (Z.eqb_spec k i) as [->|Nk]; [rewrite before_irrefl in X; discriminate|reflexivity])). lia.
Qed.

(* [comment removed for export] *)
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
  (* [comment removed for export] *)
  assert (GB' : cnt (fun j => before j i) L < cnt (fun j => lv <=? kap j) L) by (unfold rank in GB; subst hk; rewrite Gs_cnt in GB by (try exact Hk; lia); exact GB).
  destruct (cnt_pigeon (fun j => lv <=? kap j) (fun j => before j i) L GB') as (j & Hj & Kj & Bj).
  apply Z.leb_le in Kj.
  assert (Wij : w i <= w j).
  { destruct (Z.eq_dec j i) as [->|N]; [lia|]. destruct (before_total j i N) as [Bf|Bf]; [congruence|]. exact (before_w i j Bf). }
  pose proof (FIB j Hj). pose proof (fib_mono (lv + 1) (kap j + 1) ltac:(lia)). pose proof (fib_nonneg (lv + 1)). pose proof (Hw i Hi). nia.
Qed.
End Ranks.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

(* [comment removed for export] *)
Definition hexL (c L : Z) : Z := if (257 <=? c) && (c <=? 285) then Z.max 0 (L + xl_of_lcode c - 9) else 0.
Definition hexD (d L : Z) : Z := if (0 <=? d) && (d <=? 29) then Z.max 0 (L + xd_of_dcode d - 15) else 0.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma slack540 : forall L, 7 <= L <= 14 -> 540 * (15 - L) <= fib (L + 1) * sz L.
Proof.
  intros L HL. unfold sz.
  pose proof (forallb_seq (fun L => 540 * (15 - L) <=? fib (L + 1) * (2 ^ (15 - L) - 1)) 7 8 ltac:(vm_compute; reflexivity) L ltac:(lia)) as X.
  apply Z.leb_le in X. exact X.
Qed.

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
(* [comment removed for export] *)
(* [comment removed for export] *)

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

(* [comment removed for export] *)
Lemma HR1 : forall Wc c L Fz, 0 <= Wc -> 1 <= L <= 15 -> Wc * fib (L + 1) <= Fz -> 1000 * (Wc * hex c L) <= M c * Fz.
Proof. intros Wc c L Fz W0 HL WF. apply (ar_HR1 Wc (M c) (hex c L) (fib (L + 1)) Fz W0 (M0 c) (HEXR c L HL) WF). Qed.

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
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

(* [comment removed for export] *)
Lemma per_leaf : forall (a2 : hist) (v tau n : Z) (r L1 L2 Wi c Fz : Z),
  (forall b, 0 <= c1h b) -> (forall b, 0 <= a2 b) ->
  Gs c1h 1 = n -> Gs a2 1 = n -> 7 <= v <= 14 -> 1 <= tau <= c1h v ->
  (forall Lx, 1 <= Lx <= v -> Gs a2 Lx = Gs c1h Lx) -> Gs a2 (v + 1) = Gs c1h (v + 1) + tau ->
  0 <= r < n -> L1 = lev c1h r -> L2 = lev a2 r -> 1 <= Wi -> 1 <= L2 <= 15 ->
  Wi * fib (L1 + 1) <= Fz ->
  540000 * (Wi * hex c L2)
    <= 540 * (M c * Fz) + 1000 * Fz * (if (Gs c1h 15 <=? r) && (r <? Gs c1h (v + 1) + tau) then sz L1 else 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_OverlayExcess ()) [] "#&jnp%1p%2p%3p%4p%5p%6p'2p'3g0000g001TS10Q!s%=g0022S11g002NS12g002lS13f0O1O2i201bpB112!sU%1Q12f;!sB%!s=%g004VS14!sq%50S15Q13g006SS16g0071S17O1O2S18f8O3Q!sR$Q15f<Q16Q!sB%f9O3g007VS19!t4$6g0081S1:Q1:!sJ%1S1;O1S1<f<O2Q11!se$g008VS1=Q!sB%>O1S1?O2O2Q!sn'!sc$f<O2S1@!s\&3f=O1!sK%0!sN20O2S1AQ11f0f!sn&!t|'Af1O2Q!uT$f1O2O3pB1000i212Lx!v&$1!sS,@g009;S1Bf?!u[,S1CO2Q1B!sk%Q1CO2f>O2O3!tS'2f=O2g009XS1Df=!sC$!tP&f=g00:4S1EQ13!s\'!s?%Q1EfC!t|$3!uA/=!u{4?!vV%!t`%:!vQ&FO1S1G!t7%1g00;XS1Hf?g00<5S1IQ1BfA!u9,!wr$!ts%=XS1JfGfCf<g00?BS1KQ10fD!vs-2fDO2Q1DfDf0O2O2i221zpB0122!z;+?`S1Lg00@@S1MO1g00@lS1NQ!s3&ALS1O!sP%AjS1PQ10f2O2S1Qf1g00BHS1RQ10O1O4S1Sg00BfS1T!s8$g00CDS1Ug00ChS1V!s;'DSS1Wg00E2S1XQ1Xg00ERS1Yg00F2S1ZQ!sQ&Q1WQ!sG$Q!sB%VS1[!sB:G:S1\!tt%GeS1]!uT$!tu$^g00HHS1_g00HoS1`!sA$7O2S1aO4g00IRS1bO7S1cQ!t,9Q!t$$Q1ag00J2S1dQ!sk&=!ym+eO4Q!sk%fO7S1gg00JYS1hQ1XO1Q1gO8g00K;!t+,YO2S1ig00K]S1jf0f2g00LOg00LiS1kg00MIS1lO2S1m!y}$!s9$if!wB$Q1lO3dg00NU!u^%f1O3S1nO4S1oi234__ffpB2123i248__varmap!s8$4i255__wit!s5$5i264__x1!y'$6i274__x2!s4$7S1p!#4T&!ye'0!ye%0f!um$q!{H,2!s8%rQ1Df1!y7%sO2!}X%!}R$6!s+$7S1tf0fEfDf6O3i287__arith!t\$8Q15fG!#4C,:O6O4!t1$!|V/Q1EfGfCO2S1u!|D$Q1uQ!|Q'!sO%!sm$B!s>$!|H+2f!~\$DfC!sF&uO2!s$%!t08HfDO2S1v!t0&v!t04H!t0$v!t00!|}'!sF&v!t-'1Q1H!sO$=!s%1!#6\$=!s+-:!s;-!s%/!#7$%wO1S1xO1S1yO1!s$AS1zQ1HfBp,3hexfAfC!t\'B!t\1!tA+!sy0S1{Q1Hp,1MfAO1f@!sa%H!u?4!u0+F!tM3|f@O2Q1k!}N%O4S1}g00ORS1~!#7$&GO2S20fEO2g00OoS21fE!#7G,BfH!v}0!wH$!sR$PLS22fDO1Q12n010!s#$20000!sI%f0!x@5JfFO2S23!wW%23!x@4K!tI$EfKf!tf$4!tJ3Q1DfG!sO%24!yQ-!sc$L!sc&LfHO2S25!sc0H!sc%H!sO%25!y+/!wl$F!wl&E!uZ'!wl'!wK+EO1fD!wK/|!z+%k!}W$}Q1~Q20fIO2Q21fI!vc0L!tZ0K!t/&22fH!v^@!uM$N!uM&NfJO2!sn0!s6$DfKQ15fOQ1EfO!t%+1K!tc$EfPfLO!#=|'!#=m$!xc&6O2S27!#:&$S28f5fJf<O6!#;x1!t2$1fJ!wq+!t#'QfM!t#&!tt$RQ1Bf0!tm,S29O2fNO!#4x$2f2fKf=O6!sT&QQ1BfK!uC0M!t'/RfN!t'&DfOQ15fS!#<,$!ss+Lf>O6Q1DfN!tK$fL!tk%JQ13fOfI!sp%fP!#69/P!vM%P!sq/Q1pQ1tf0fQfPfBO3!#5\&8fG!#5P:!t1$O2S2:!yX%2:!{,3!xc%!s?$!uW-O!tM%O!sG&2:O!#5S=Q13fPO2S2;!t3&;!t3;;!t30!uZ'!t3';O!#5V/!{P$N!{P&MfOO!{P9MO1!vp'!{P'!y\$!{P1Q!{P%Q!{P0T!t]0SO!{P+P!#30NQ13fRO2S2!#Fg$Q2<!uu:!sQ%SO2S2=!tH3Q1DfS!v#'=O2!sf=TO2S2>!sf0T!sf%T!sf'>!ve4R!ve&Q!u\+!ve3QO1fP!ve1P!ve5U!ve%U!ve0X!t[/S2?fW!vh,T!#3:C!uS0VO!#3<0!s6$DfW!sN'!sK$!t,'!}8'Q13fXO2Q!~v$WfI!~v4W!v+$fW!~v3Q13fYO!~w,!v[$9O2S2@fZ!}w-XfJ!~l%2?!sV%!sf-Z!sf&Df[!sh%f0O2S2A!se-YfK!~^%Z!sH&YO!#:5$QoS2B!vc&^!#4=-CQ1GfUp-!#B,$LQ1MO1Q!#H4%Q!#G|$!sN$DQ!#Gc%Q1U!#Ec8!#GE:SWS2E!sB7f3O6S2F!#F\BQ1_Q!#G_%?O2S2G!#FR&2HO7S2IQ!#FM'!tP8!t,@g00T;S2J!t8'!t5%!v<,KO3S2L!tP-GO2S2M!tP&!u0A2M!s^-6Q1yO1S2NO2S2O!sf&O7O8Q1iQ1o!#G;$!#G/$!#F~$!#Fv&94__p!#G+$9!wl'9f1!#:P%!v/$PO2S2Q!zG'Bf!zL+O2!u#$!s=$GQ2NO2!#Fx59!|+&<f_O2f_fR!#8<&O5!zF$0!zl'C!ya&T^Q13f_!yI:!y?E!wx/!xhE!w3+S2R!vLC!vD02QQ11f1!wy&S!un>`O2f`fS!un+!#W/+!u_$!#4p%3f_O!#3K+f_!y=/TO2S2U!#T_-!#7Y&Bf\!sO/V!wT%2Vf`!#4p$WQ!}M+]!sO/XfafXp-0!w+'!}R6S!}HYQ!}C:4O6!{6B!{n%!#Pa'2YO7!x8,!tQg5O6S2Z!y+Be!y+$!~c'!tQ/!t::Y!swH!}J,S2[O8!z%H!#DT$9i2:4__p!#7+$:!w{19f!x_%9f1!#8^$9f4Q11f2!}r&\O!#<j'Bf!#:/,f!#J'$f3!}m3!#Qm1!{1%!s+$:!{7+b!~R&!zC&2CO2S2]fbf^f1fUO6!~>'i2;3HLx!u-$;Q2W!#:9'faO!#]g%Q2X!tM&12;!tx,a!tx-!u9$1f\!tx&S2^Q2BfcQ1Bfb!{9/_f]fXf0O5!t>'^!t>%fcf]!t=$fcQ2_!t<5!#<H%!sJ$1f]fb!t4%`fTf^f0!#;C%;Q2`!#_K+df^!u7'f^!#_x%!sx&2]!wV$Cfc!sm%afUQ2T!sn/a!sn,eQ2TO2Q2U!sh'g00VFS2b!vB$Q1Gf[!}N5!#\d$!}S,!#:4TQ2K!#5Q/!#9^F!sS+O7!zx;!#4J2!#8i+!#@;$f0!y/%S2cO5!#D@3G!#Ad/!y7$DfaQ20!{>%!vQ%EQ13!z=%G!#d5&g00WmS2d!#6P'!y>$!|'%!#d}$c!sr%c!sr$S2e!su2d!su0!#@y%0Q12g00XIQ13O1!#Be+2!tL%Dfb!th7cO2S2f!st-!#B>%2f!t^+Q12!t@%Dfd!si0!#9A$!tT2fbfT!tK/cO2Q!u7,fc!t9/!yL%dfbf^!#MX%!{C,!}h%fb!#IE8fc!wB0!t-$Dfe!{G&!{/$!u_2fO2fd!t{,!ua-!sF%eO!#iY5!um$1fd!tS:e!tS0g!tS%g!tS&e!tS/f2ff!tK1!vN+dfV!#GZ3!xn$1!vK%!tF6d!tF0f!tF%f!tF&d!tF0ffe!tF1g00Yofc!v~%!#ng,e!t5,!tS&!#L5$f!#Ah$O2S2g!sD$HfgQ!#ib$3!tU-1O2!sW&!#L-$Q1Hfh!#Lf%gf!#Yx'!#L]$gO1f3O!#7j4000i2<2FzpB112<i2=1L!s1$=g00[YS2hQ11fe!}^'!t,&dffO2S2i!s5'!t~&!sv%S2j!sP,!vn%Q1!#_N&cfeO2S2kg00\4S2l!|P%\QS2mQ1G!x0'O2S2ng00\nS2o!vL%Q2k!vM%2jQ2nO2p,4HEXFfc!tk%3O3O3!sB$oQ11fg!wi%!tT'efhO2S2p!s5+g!t}/qQ11Q2i!ts,dfgO2S2rQ!tn$Q2mff!sX%!th%sQ!tc,r!tc&qQ2s!tc,d!tO$!tb&sQ!vc$!sU$pO2S2t!#3{%hQ12!tt/ffiO2!s2'!sB$!tr'!u@-!sZ&BQ2p!tm+Q12fh!tn'!tT,e!t0%!tS$tg00]IS2ufjQ20O2g00]nS2vQ1D!s8&!u{$0fj!yL$!s?%k!s?/k!z%,zQ1Hf!xk'h!sY%O!#Si4hO1!vU%!#Si+!}g$!#Si0l!#Si$l!#Si/o!|}0nO!#Sf'kO!#Sf>Dfl!uT'^HS2w!t:$!t4$mO2S2xg00^dS2y!}='9!#mT$Q1~f!#v[$2zQ2yO3Q1s!w?'q!sI,!#l4$2{!sI$!yS'|Q1s!sI,3f!y8$}!sI-g00_D!t,%f0n20!u1'1!u2$!}6$>1ypB012>i2?1!#A@$?!tq&2|!}D$>!s+$?f0Q20fnf1O3i2@1HpB212@O4!tO&2yQ2xO3Q2d!s4&1k!wy0l!wy&k!v,%~!{5$30!x#4kO1!xC%S31!x&,jO2S3!x,,f0Q21fo!w}0r!w}/S33fqO2S34O2S35!x-%n!x-<!um$0f:g00_dS36!}0&l!tz$37!zS&9Q1DQ12Q!s7$!#9c$!{l%37O2S38Q37O3O!#6V&37!|=&!sO$38!{u%!ya$!~8'mfnO2S39O2S3:Q10!#G`0!#Lc8O!s<$!s+5PQ10f3O2S3;f4!#Bb&O4!s2/S3<f2!s\6!vB$=!s\=>O4f!#C]'O4!#N4Cf!#M'Y!#D@E!#x-%yO2S3?!#NF&3@!#Mf:6O6S3AO7S3B!tb~!tb%!#py$wO1O1O2S3C!#F9G3C!#F91S3D!tx[c!u|;7O6S3E!#P7-gO8!s$%!#OJFi2A4__x3!s4$Ai2B4__x4!s4$B!#Of$!#O^6!s%%q!#?K1!z_$Ff5O!#?d25O2S3GQ11f5!#?g&3H!#E,+3O2f8!s[,2!zr%IQ1Df4f5O!#?B7!s++!#P:0A!s+$B!#PF2DfqfrO2Q11fp!tP$fofpQ20fqf4fHf_fcO:!#J<$i2C3z22!s3$Ci2D3H!s3&DO!$-e%fmQ1GO3g00`FflfjQ2~!#5T&!t%$!#5?&Q!#3p$!~_%J!#3j09!#3A+:Q39!#3_-9!#3_/:!#3_'S3K!#3b+nfo!s:%LQ!#3P8!#cWE!{bFa!};+M!yu,cO8S3N!yr$jf0f2Q1mQ1nO4S3O!z%;S3!#qJ$AQ1r!x#/S3Qf0fofaO2S3R!wG%!w@%!w9%f7Q3JQ3KQ!u^$!#_y[!#Y1:FQ2R!|G-2RO8S3SQ1iQ!uA=!{z&!#c1,26O2Q!#_h6S3T!#WZ%!{m&pO2fpf`!#_p&!u`/O1f8Q1Gfj!ug/!udB!wK&!~?<S3UQ3QQ!vw7!t402c!sA02dQ10fn!tK$1Q1HfmQ1IQ29O1S3VO2fk!#kW'\Q1Gf0O6O5O8i2E2E1!si$E!#>Y/k!|'&jflO!#CT8jO1fiO!#CT/i!#CT-2yQ21fn!#>N/q!#>N0WfpO2S3X!#<p$2fmO!#>K:e!#C=%nO2f0!#[r%@i2F4LOWR!uN$Ff!y?$1!#Dq'ufm!tJ0p!tJ1YfoO2S3Z!#F['mQ!s3$11Q3ZfmO!#Ft+nQ3X!s?&Xfn!s0&0Q1BQ!#AD$3!#FA3oO2Q!#@oD!#58$oQ34O2Q!#Er%!sh'!v6$[Q21fp!u;0s!u;,S3\O2S3]fr!uG%^O2S3_Q1lg00amQ3[Q3^g00bVS3!#\s$kQ3[Q1l!#gp%kQ3^!s4&!#Fz02z!s=&1!#F_%3a!#K;'!#F5$!sO'{!sO$!#Fw%3bQ3a!s@'}!s@-g00c1!#Fn@G1m!x2$Gi2H1n!s1$H!te&3!$Bm$G!s+$H!#Fn$qf4!}C&@!u34!t8&S3c!u<&D!u<'d!u<'D!u<1!u]+e!uE0fQ3d!sI,!#I>$3g!uN2Q!uN?!uI%!uD1f!uD1fq!xL0t!za1hfsO2S3if1O3S3j!uh%O4O3!#IW'1lQ3_!#IW'1l!#IW2o!}|&nfp!z2%S3k!~#4nO1!{V%S3l!~&,mO2S3m!{@%f0Q22fqO!#Hy@S3ng00d1S3o!#=E%g00dQS3p!#<p%!s;$3S3qg00e1S3rQ3qO1O2Q!sH+q!sH&sQ3rQ3s!~/$frQ1?!|<%!sJ$r!sJ&t!#5I%s!vz$DfuQ2AO2i2I2L!#tH$IfI!#5@%Q1Dft!#Qr$!#Jf'sftO2S3uO2S3v!#=}0uO!#Ji1!sK$wQ3u!#>0-u!#>0/w!#>0,x!#>0+tf!sb$yO2S3z!#;S,!#JiA!#IM$f!#Jy63;f4Q3=!#J-0f4!s`24Q1QO4S3{O4!#J;E!#nH?!#Gp$:!$9w,7O1O1S3|O1S3}!#49$~!#HC,FO2S40!#H9'!#G_A!tJ?40Q1dQ3~!srK!#JMb:Q1x!uF$41!#Ay&42!tqB1!#JK243!tvw1^Q1_Q!vu+S44Q3AO7S45!#A?+HO8O8S46!#s/OA!s+$B!#AW0!s%+1f3!$On$Df2f4O!#J@24O2S47Q1!z/$!#J@$48Q19Q3If7O2S49!sB&?O2S4:!#Iz-S4;!#J1L!#;q$xfyO2S4<Q20fvfxfwf;f3fffjO9!#Ab4i2J3G1b!s3$J!uT$Ef0O1Q3rQ3t!#I]'2mfrfsO2S4=O2S4>!~g04=!~g2!sK%?Q4=!~g-4=!~g/4?!~g,4@!~v$!#VA4!~SW3!~L-!s22!se03!~X$O4O4S4A!~XBg00eJS4B!zMVag00enS4C!{b-6!#|gZZ!#IH0!{$X!#RO:4!#:^$!#Ob%fUS4D!#>G&9f4Q2SO2Q!zIH!#QN/wfxO2S4E!{s/vO2S4Ffufwfvf3fNfefi!zX9K2NE!t}$Kf0O1i2L1si2M1en200112L00021112M1112!#`c$L!#Rc%?!#FY$qfu!#Ev'!s2%11fufqO2S4G!s@+rf!$Mf$fv!#SM&w!{S%H!u<%sfwO2fGQ3vQ3xQ!#:?&!#:BIQ!zh+3>!#9v53;O4S4IO4S4J!#]6}3M!#5^%K!sgC!#7>[44Q3EO7S4L!$'\B!#|,FL!#:k&2YO7O8S4M!#[<L!#7W5B!#[+J1O2S4Nf5O2Q!#Zc-5!#Zc$S4O!sV1Q1Bf!$NP,S4P!#Lg$4Pf5O2S4Q!#Z|c4<!zO$Q1GO2S4Rfvfxf{fwf3fOfffj!#Zx+N4z115!s4$Ni2O4H!s4'OO1!u$$5Q13fxO2Q3h!#Ch'3y!#gG2y!#C3+zQ3y!#CQ-y!#CQ/z!#g<5u!~<%SO2!|2+!s%/!wA1!s%?g00g2S4TQ1Mg00gRS4Ug00h>S4V!sD%hgS4W!s1%iPS4XQ!s%Rg00ioS4YO1O1S4Z!$Uv'4[O1S4\O1S4]O1S4^O1S4_!sA%`O1S4aO1S4bO1S4cO1S4d!xe%eQ!tg$Q!tb$Q4dO2S4f!s4'`O2S4gO3O3g00jNS4hO2S4iQ!uU$Q4U!sb1bO2S4jQ!u_'k:S4!$WS%kc!s-%lD!z,+l!s\'aO2S4mO3!s6'[O2S4nO3O3Q!t=%o!t='!s/+!tO5!u<+fQ4m!sb-p!sP'!s/>!uE;cO2!s71_O2S4q!s:'k!s+$!u=+^O2O3!sV1]O2S4r!s4'XQ!wz$2S4s!#xw$!ts+t!tO't!ta4!t|>!s\>t!s/XU!vb-!uY2jO3Q!xv%!u%&u!sm=u!tKX!xS5o!#:6&!vL'!s$c!#r,D!#:z%>!#qY%;O2O4f>!#N84!sD$=O2O4O4!#r;+!sd,!s6%!sL$9O2S4vf6!#CW+!s[$!tS8!sW$8O2S4wf>!#D0,!tP35!sQ&>!tP&>!u<83!sL&<!u<1!s:$:O2S4xf7!td1!#=\Cg00lbS4y!#<KN!#LcCdg00mFS4z!z'$1Q1eO3S4{!#<4'!#pm8@O6O7!tBX4{Q1_Q1^!t/BAO6!$C-0!#SaVeQ1d!#ku+!#S1e!$OZ%!#R+$>O2S4|!#R:,:!$iQ,4}O1S4~O2S50O3S51!tSK!#B;q!#VzI>O1O2S52!#Rc/!v0G!#xW+!si&3!#TX+54!u',!wnB4CQ!#Uj'!#C4$!vEX!#Df]J!{f&2KO3S55!uyH55!#rn/!xL/!w=F=Q4~!vR%6Q4CQ52!uv+!utq!#YYH!u<[:!u<+7!u<$3!u<z!x2AL!zw$1!zwI!#\A$O!ufR57!#]`/3|O1S58O2S59!sp&S5:!ulF!vrH58!vr%;!$&K/!#aD%5<!#5$f5;Q4C!#5$/3}O2S5=Q4|O3!t0h<!#3U1!#6~c57!w1+>!tia6!#`}05?!suC!#R=^!#;&9B!#<3$!u=_9!}&$!#d|'5@!tsZ!tp:C!$Z}B50Q1_Q5=!|Z6!tNgDO6Q2H!s|-!sN:EO6!$1T&!s$=!#UXRi2P4__x!sF%Pi2Q4__x!sN%Qi2R4__x!sV%Ri2S4__x8!s4$Si2T4__x!#V:$Ti2U5__x1!#t]$Ui2V!s5$!#pQ$Vi2W!s5$!#rA$Wi2X!s5$!$3>$Xi2Y!s5$!$3?$Y!#W9-i2Z4__p!sO%Zi2[4__p!sN%[i2\4__p!u/%\i2]4__p!u/%]!#Sb^!#UF/2mf7f1O2S5A!%9-$!#UC%5AQ12O2!%:M%3dQ1Df8Q1Bf7!$LQ$!#Y,1!$xF$f!$xE0fA!s>%Df:!%'0&4Q10f6f<!$QU2!#YJ2!$wh,S5B!#YJ$5B!tI'!sl$=!$z:$!sf+!%<v$!$5h$!sI&?!sI2!t%$6!t%,!%:l$1f=!$]U%Q11f@f;!$Iu,fBfA!su+C!th$f=!%;Z%!%;e$Q1Df@!%1;$1fC!sT%!v90!sA'!v90Q12fC!$}x&!t'$BQ1BfC!vF$3Q19fP!v_%B!sZ&fR!tk$Q!%?n$fT!#\D=!s+q!#]:<P!s+$Q!s+$R!s+$S!s+$T!s+$U!s+$V!s+$W!s+$X!s+$Y!#]v-!s+$Z!s+$[!s+$\!s+$]f!wB$|fx!xh%1<f|!s0&!vs&{!w?%yfz!v_+1Q12O3S5C!s6+2m!#hO$O3!#~z+w!yo/DO!$a_&w!s0+|!s0'Q1Bfx!sT/E!s@$f}!sS&f}Q5DO2fwfy!sW,|!sW/F!sN+!s0$3f|O1f{fxf|f2f4f9fCfHfIfJf3fLfOfZf[fgfkflfnfoOU!#j0,N!#`V$i2^2MA!s2$^i2_2LT!~k$_f0O1Q4Hf0i2`2G!#jQ$`f0O1!$&M,2110!s3&i2a!#6>%aQ4Gf<frfn!#rF+qfrO2S5GO2S5H!#31/5GO!#rF0!sK%IQ5G!#a\,5G!#a\-5I!#rF+5JQ4?Q10Q3UQ3Qf0fsfeO!$>}$8S5K!u`/Q5HQ!sU+1!$:tm3MQ2RO7S5!#hs+5L!#9JBS5M!uk$7Q19Q4NQ2SO2S5N!|1/S5Of0fufM!uG'!uD/f`!$vM$1!$[u&!$X_&o!$3[$O!$[u'oO1!$S|$g00mifqQ!$Z=$sO2S5PQ1IQ3\O1Q22fsO1foQ4>Q!#v;&Q3P!vs%tff!tR7g00oOfs!sY/!#vnB!#unCQ2H!#>fY3MQ2Z!#?LD!#C3D!#}n,!t9>H!#QD$O!#v,k2P!xy%f4O2Q48Q49!s6$7Q4:!#l_S!#lY,EQ11f!%Br$S5Q!#uy%5!#uy5!xC&O!#9b1!y0&!s=&!}`%!s8$!$4;&6!#X%,5RQ22!yg$O!%/3-!${G%g0118S5SQ5RQ5P!z`$!s1$!s7$!zT$Q3\!z{%!#ls%!#ut,g011US5T!sR+fv!{L%!#3N$RO2S5U!#;L$!sF&w!sF/!t2,fxO!$_u,!s+%!s^&!sl%Vg012=S5Wg012YS5X!sa,yO2S5Yf1O3pB!#5M$b2Ha!x>$bQ5VQ5W!sp'!u[%Y!t70!sK$!u7,Q5E!tp$!u,1Q1Bfy!vZ-!u:8Q1Bfz!sK1!uG2!t[%!u2-Q1Bf{!#9@-ZO2S5[!uB,!u<=[O2S5\!u?1!#DR9!$YU=3<f4Q!$XK&!#f61!$5CH!#y_D!}f;@Q!$T_0!sd9!$V&[!#O-<8O6S5]!tI/c!#K:Z!#3B/B012Z!wJ:9Q1A!$2O&3Ff6!#ym'3If9O2Q3I!#ByW!#B=/!$$S$|f}O2Q11f{!$m1%!#3$,{!#3$'!~s%5Z!~s9!}Q0{!#:W%!z5$\!~e%fzf{f|!sy&f7fSfjfnO;!#4h$i2c8__sat11!$Jx$ci2d!s8'7!s8$di2e!s8'!#5@$ei2f!s8'!#5X$f!#5X-!s+$@g013=!#:{6!w<9!#q`2!#s`$\O2S5^!s:'s!s='YO2S5_O!#qk'5`!sf&5`!#pi-!#o}8!#oS+!s6%Q!$?4-!|l$!$'|F!#mArQ!#m<+aO3S5!#jx'3AO!#l|X5a!#l|03E!#ldd!#e4'!#^l%b!#ce/!t&C!#@%^!~c1!#@%Z!#4-S9O6S5c!#Yr[!vlA!%?0$<O2S5dQ1_Q5b!vg'!t\::O6S5e!t\/!y-Wd!w{1!#Bh-!#6XkB012[!s+$\!~T?!#XD1!%G#$5fO!$BO-5!$xN$!#VC%3aQ2\!#7@%9!#BJ2f7O2S5gQ11f7!$Bs&5h!#U4+7O2!%mi$!s7%<!sV%i!#YY&5i!s`&?O!$f@@!#8E[!s+$!#S\%!#SV$z!$:v$4EQ5QQ!#S-,4SO3fufwfzfvf2f4!#EI&fmO@!#7a$!#6q-O2faO9!#L>&{Q1HfqQ5!%NR&fo!#E['O2g014ffr!#L^'qft!$|X'qfs!$g4%q!#F7$tO1ftfs!#Dv-!#P8'ufg!#Mo7;f1f0f<!$<H1!x_$!$aP=S!%D8FQ3Tf0Q4Ffv!%-N$!tJ43O?i2g2X!tf%gi2h2X!$`q$hi2i3L1v!s3$ii2j4L11!t1%j!$\j+qO2S5jQ21fqQ3iO2S5k!$_\0k3TOU!t[$k!$_[&34fo!$]\'3^Q!$|A43c!$|8%1!%i$%5l!#G]'!%iX%5!%kC%Q3e!$|A-5nQ5l!s@'g!$|8/16!$YxD>!s+$!#T_&5n!z7$!$|-%Q!$YL+!t/&2yQ3^!${y4!$Y,$!$Xn$!$Xd&!vP,r!v>$2!$XsFQ1K!t5'nQ2uft!vV%vQ1D!s2&11foftO2S5!s@,ufp!s@%p!$Cr&qfvO2S5p!#Az$vfqO2fE!#SK?!#H#A>f2!$,j,!#H+44IO4O4S5q!$CQd!$xG~!%I@'!#9mA!%GF$M!#mnK!$D',!%Gp$O!$C:z47f5O2S5r!#8/$Q11f!%jZ&S5sQ!$C/$4QQ11f5!%Gn8!#7:O!#U5$5Qfvfwfufz!$L$':!#3a,!$oU'Q11Q15fx!$Jn$5fxQ5!%jD$!$Ja3!uV7!s%4!#Fo2!$<+'r!s/'nQ!#Fb$!#Fd'!$8a&!s//!$8X/!%&uI6O2S5uf:!{[-:!{[2:Q4vO4!s?8!sp/7O2!#Gd0!$7g4!s^3!$7&'4x!t/1Q!s1+4wf5!$6~Q!#A%A1!#{tP!s=9!#b~,!sH;!$0dI3?Q4C!$+E,!$0dE5:!#GbZ!%,d;<!#{jF!#~KD!#}vD!#z7P=O6!$Xb0!wU\!#IdS>!v0H!#~G+!sm:?!#{y8!#61WP!s+$Q!s+$!$x<$S!s+$!#m}$U!#6U/B!#HI,!#47L11Q1B!$cr$f4O2Q5N!#GF$f;f6O2Q1Df6f:O!#wg+8f3!#xx21f9!$dP58!#ws&Df8f!%r>$f;!#I'%fAQ11f6!#v~&!#Hs-<!&$l&!t<$;Q1Bf<!tO$3fG!#HbO!#8`N!#v6F!#I@5!#I:$vf{O2Q4<Q4FQ4R!#t#+!&'8,S5vO!#t|&!s0%f|!s/+Q5vO2fwfx!sa&!#b9$w!sB&ZO2fzfvf8fBf3fOfYfZf[fffjfkOH!#:G4i2l2MB!s2$l!xz$!#t9$5pf!#DB$!#t3=!s[$aQ5of<!#t&+p!#G;$xO2S5y!#t&0xO!#t&1!sK$zQ5x!#t&-x!#t&/!$V`+S5{Q5I!s;$MQ5Of0fsfc!#Jp/!%'f/Q15fvfpO2S5|!s5$!t+$3Wfs!yy%s!%{5/3`!sD$Y!#=C$DfrQ5|O2Q3o!#Du%!$w?+fuO3S5}Q3rQ5}O!$w90fvO3S5~!sB$~O!#Id$3ft!$w8-fwO3S6!%T;%fx!|_&2@fvO2i2m2L!t`%m!#>dM!#>X1!#^>+!#^;$ZO2Q!#^;,!#>@+!#><>!#<d%6!$v=$!#Fm7!s+-5u!$NU-!s23!sI$3;f6!#>C%5!$N'$!#=:a41Q4CQ5!$:0h1Q1_!srj!%sR'5=O3!#H51!#9uW!#I@E!#@8+!#^5~!#btD!uc/!#^Dz!uh%!$:E'Q!#]v0!#?7f;!$;pH!%nA7!v@@a!v@0S61!#>0s!#=pU4!}I$f!$4}%6!%n6%Q1Bf!$ih$!#7@%5g!#^}59O2S62Q11f9!$5036O2S63!#^}&6!$9N&f@!sU&!&Lr%1f8f9!#^{Q!#=3N!#<s:Q1<!$3G$1fzQ13f{O1!#=&%Rfvfwfzf{fxQ5wf3f6f8!$k-$fmfnOB!#9g4fsf0O6i2n2E!#7d$n!$|,&60O1!#:,+yQ3\O!&+1%f0fv!#9t&fWQ3]fD!$sbQ!#V]D!$zLXQ4C!zc,!$zGD61!sHC!#WjD!#Hi,!$rB&!{s%!%E<A!#V0O!{O$0f1O3Q!$zv'5lQ19Q3Gf6O2Q5s!zh$3!{O5Q1Bf!&A,,S64!|3%64f6!#fyG!#VYG!z:$wfxf{fv!z5$!$r;$;!z/5O1O!uw%K!#B{'!${Q9fSO4!#Du%pO2fBQ5yQ!#A~&!yzh!xmr!{0;!$yFC3MQ61!$2A0!ySn5mQ5rQ2g!#\A&!%1>$!%T$ju!%#b&tQ1GO2ftfufxfsf3fLfcfg!#\M8O6!#GK&fqfpO3g0171fpfn!$9N'q!#kb%oO1f<fqfn!$<@/!$<[%!#4q&a!%=y%r!uh$1!#m$$3VO2fo!#4U%mf`fq!%L;%5i2o3E1!#HK$oi2p3L2!#jI$pQ1}Q5jQ2yO2g018ZQ5jO1O6Q5k!#j6-q3UN!#QI$q!#J~/1!#J~&!v`%212ai2r3HI!#R&$r!sSEs3HN!#l1$si2t3LIP!s3$ti2u2HM!s2$ui2v3HR!&V6$vi2w3LE!uA%w!s+%i2x4LE!$|%%x!s+/i2y4GE2'!s4$yi2z3G!sa&z!s+$l!s+$^i2{2SV!s2${i2|3M!sr&|!s+$Ji2}3G1a!s3$}i2~3L1!%Q9$~!u\$!%6B$}!#ku$!ud-121!#ks,@!s+$~!sL?!w2$303G2bpB2130i313G2!tG$31i323L2!tG$3!xQ$3!t#$31!tGG32!tGE33RRY!sS$3i343H!#LJ$34i353HWi!s3$5i363E!s@&6i373E!%E&$37i382R!xf$38i393GV!s?%9i3:3GEQ!s3$:i3;2Ht!s2$;i3<2Hv!s2$<i3=3G2!sX%=i3>3G!$TW$3>i3?2B!t?%?i3@2B!s>%!vn%<i3A1c!s7$Ai3B2!tu&!#3#$!%MQ$Ii3C1r!s=$C!s7$Hi3D3tau!s9$Di3E1!tR%Ei3F2a!t8%Fo").
Qed.

(* [comment removed for export] *)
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
  (* [comment removed for export] *)
  assert (HL : forall b, 1 <= b <= 15 -> cnt (fun j => lnz j =? b) Lv = a2 b).
  { intros b Hb. rewrite Ea2. unfold lnz. rewrite <- (g_hist_cnt z (fun i => zt_len z (g_code g i)) b). rewrite (zo_len_hist z ZOK b) by (rewrite ML15; exact Hb).
    rewrite ML15. apply d_repair_ext. intros x. rewrite (g_hist_cnt z). reflexivity. }
  (* [comment removed for export] *)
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
  - (* [comment removed for export] *)
    intros i Hi. pose proof (leaf_facts i Hi) as (Wi & Di & Li & Ci & Wc).
    pose proof (rank_range Lv wt lnz ND i Hi) as RR. rewrite NR in RR.
    pose proof (rank_rarity Lv wt lnz ND kap (g_W g) kap_range W0
                  ltac:(intros j Hj; pose proof (FIBd j Hj); pose proof (Z.mul_le_mono_nonneg_l (fib (kap j + 1)) (fib (dp j + 1)) (wt j) (W0 j Hj) (fib_mono (kap j + 1) (dp j + 1) ltac:(pose proof (kap_range j Hj); unfold kap in *; lia))); lia) i Hi) as RRY.
    pose proof (lev_hlam Lv wt lnz ND LR ltac:(intros j Hj; pose proof (leaf_facts j Hj); lia) i Hi) as EL2. unfold hlam in EL2.
    rewrite (lev_ext (fun b => cnt (fun j => lnz j =? b) Lv) a2) in EL2 by exact HL.
    apply (per_leaf a2 v tau (Z.of_nat (length Lv)) (rank Lv wt lnz i) (lev c1h (rank Lv wt lnz i)) (lnz i) (wt i) (cd i) (g_W g) B1 B2 G11 G21 ltac:(lia) Ht GEQ GV1 ltac:(lia) eq_refl (eq_sym EL2) Wi Li RRY).
  - (* [comment removed for export] *)
    intros i Hi. destruct (_ && _); [|lia]. pose proof (rank_range Lv wt lnz ND i Hi) as RR. rewrite NR in RR.
    pose proof (lev_range c1h (rank Lv wt lnz i) B1 ltac:(rewrite G11; lia)) as [LR1 _].
    destruct (Z.eq_dec (lev c1h (rank Lv wt lnz i)) 15) as [E15|N15]; [rewrite E15; unfold sz; cbn; lia|].
    pose proof (sz_facts (lev c1h (rank Lv wt lnz i)) ltac:(lia)). lia.
  - (* [comment removed for export] *)
    rewrite (sum_by_rank Lv wt lnz ND (fun r => if (Gs c1h 15 <=? r) && (r <? Gs c1h (v + 1) + tau) then sz (lev c1h r) else 0)).
    rewrite NR, <- G11. rewrite (block_sum c1h (Gs c1h 1) v tau B1 eq_refl ltac:(lia) ltac:(lia)). unfold Tc. lia.
  - (* [comment removed for export] *)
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
  - (* [comment removed for export] *)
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

(* [comment removed for export] *)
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
