(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The block run of EngineF.v is YK09.v's block run ([run_block_gcF_eq]), point by point.

   WHY: a load is looked up in an index of the block's stores instead of by a walk over the
   stores.  The index is a second description of the store log; [LXOK] says that the two agree,
   each step keeps it, and under it each look-up gives YK0d.v's answer. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
From OSSVerify.Common.Reusable Require Import NatKey ApartTab ApartSel StoreTab EngineG LogIdx EngineF VarEq KnowEq
CarryEq.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
Section P.
Variable bc : bctx.
Variable d : dctx.
Hypothesis Hd : DOK (bc_fk bc) d.
Variable wrs : wrix.
Hypothesis Hwrs : wrs = mk_wrix (bc_fk bc).
Lemma fs_of_ok : forall b, FSOK bc (cls bc b (base_rangeB bc b)) (fs_of bc d b (dkey b) (base_rangeB bc b)).
Proof. intros b. unfold fs_of. apply mk_fsides_ok. exact Hd. Qed.
(* ---- the walk over the log ---- *)
Definition CCOK (rb : expr) (cc : lkcache) : Prop :=
match lk_fs cc with Some fs => FSOK bc (cls bc rb (base_rangeB bc rb)) fs | None => True end
/\ forall kb p, In (kb, p) (lk_pd cc) -> PDOK bc rb kb p.
Lemma lk_get_ok : forall rb kb cc, CCOK rb cc -> PDOK bc rb kb (fst (lk_get bc d rb kb cc)) /\ CCOK rb
(snd (lk_get bc d rb kb cc)).
Proof.
intros rb kb cc [H1 H2]. unfold lk_get. destruct (pd_find (lk_pd cc) kb) as [p|] eqn:E.
- split; [exact (H2 _ _ (pd_find_in _ _ _ E))|split; assumption].
- cbv zeta. cbn [fst snd].
assert (F : FSOK bc (cls bc rb (base_rangeB bc rb)) (match lk_fs cc with Some f => f | None => fs_of bc d rb (dkey rb)
(base_rangeB bc rb) end)).
{ destruct (lk_fs cc); [exact H1|apply fs_of_ok]. }
pose proof (mk_pdesc_ok bc _ rb (dkey rb) kb (dkey kb) F) as HP. split; [exact HP|].
split; cbn [lk_fs lk_pd]; [exact F|].
intros kb' p' [H|H]; [injection H as <- <-; exact HP|exact (H2 _ _ H)].
Qed.
Lemma log_lookupF_eq : forall log rb rk n sx cc hints acc, CCOK rb cc ->
log_lookupF bc d cc log rb rk n sx hints acc = log_lookupB bc log rb rk n sx hints acc.
Proof.
intros log rb rk n sx. induction log as [|[[kb kk] w v] rest IH]; intros cc hints acc HC; [reflexivity|].
cbn [log_lookupF log_lookupB].
destruct (rel_lit rb rk (Z.of_nat n) kb kk (Z.of_nat w)); try reflexivity; [apply IH; exact HC|].
destruct (lk_get_ok rb kb cc HC) as [HP HC']. destruct (lk_get bc d rb kb cc) as [pd cc']. cbn [fst snd] in *.
assert (E : (if fast pd rk (Z.of_nat n) kk (Z.of_nat w) then true else ranges_apartB bc rb rk (Z.of_nat n) kb kk
(Z.of_nat w)) = ranges_apartB bc rb rk (Z.of_nat n) kb kk (Z.of_nat w)).
{ destruct (fast pd rk (Z.of_nat n) kk (Z.of_nat w)) eqn:F; [|reflexivity]. symmetry. apply APART3_ranges. apply HP;
[lia|lia|exact F]. }
rewrite E. destruct (ranges_apartB bc rb rk (Z.of_nat n) kb kk (Z.of_nat w)); [apply IH; exact HC'|].
destruct hints as [|[|] hs]; try reflexivity; apply IH; exact HC'.
Qed.
(* ---- the index of the log ---- *)
Definition hitc (b : expr) (c : positive) (s : sentry) : bool :=
match s with SE a w _ => if expr_eqb b (a_base a) then (Pos.eqb c (ckey (a_off a)) || Pos.eqb c
(ckey (a_off a + Z.of_nat w - 1)))%bool else false end.
Definition GOK (log : list sentry) (g : lgrp) : Prop :=
(forall c, bkt (lg_t g) c = List.filter (hitc (lg_b g) c) log)
/\ (forall a w v, In (SE a w v) log -> a_base a = lg_b g -> lg_lo g <= a_off a /\ a_off a + Z.of_nat w <= lg_hi g)
/\ (forall b p, In (b, p) (lg_pd g) -> PDOK bc (lg_b g) b p)
/\ (forall lo hi, In (lo, hi) (lg_wr g) -> exists a len, In (KWr a len) (bc_fk bc) /\ cls bc (lg_b g)
(base_rangeB bc (lg_b g)) a len = Some (lo, hi)).
Definition LXOK (log : list sentry) (lx : lidx) : Prop :=
match lx with
| None => True
| Some gs => (forall a w v, In (SE a w v) log -> wok (Z.of_nat w) = true /\ exists g, In g gs /\ lg_b g = a_base a)
/\ forall g, In g gs -> GOK log g
end.
Lemma eqb_refl_e : forall e, expr_eqb e e = true. Proof. exact kx_expr_eqb_refl. Qed.
Lemma eqb_false : forall a b, expr_eqb a b = false -> a <> b.
Proof. intros a b H ->. rewrite eqb_refl_e in H. discriminate. Qed.
Lemma eqb_dec : forall a b, expr_eqb a b = true /\ a = b \/ expr_eqb a b = false /\ a <> b.
Proof. intros a b. destruct (expr_eqb a b) eqn:E; [left; split; [reflexivity|apply p_expr_eqb_eq; exact E]|right; split;
[reflexivity|exact (eqb_false _ _ E)]]. Qed.
Lemma lg_find_in : forall gs b g, lg_find gs b = Some g -> In g gs /\ lg_b g = b.
Proof.
intros gs b g. induction gs as [|x r IH]; [discriminate|]. cbn [lg_find].
destruct (eqb_dec b (lg_b x)) as [[E1 E2]|[E1 E2]]; rewrite E1.
- intros H. injection H as <-. split; [left; reflexivity|symmetry; exact E2].
- intros H. destruct (IH H) as [A B]. split; [right; exact A|exact B].
Qed.
Lemma lg_find_none : forall gs b, lg_find gs b = None -> forall g, In g gs -> lg_b g <> b.
Proof.
intros gs b. induction gs as [|x r IH]; [intros _ g []|]. cbn [lg_find].
destruct (eqb_dec b (lg_b x)) as [[E1 E2]|[E1 E2]]; rewrite E1; [discriminate|].
intros H g [<-|Hg]; [intros E; apply E2; symmetry; exact E|exact (IH H g Hg)].
Qed.
Lemma wok_bounds : forall n, wok n = true -> 0 < n /\ n <= 8.
Proof. intros n H. unfold wok in H. destruct (Z.ltb_spec 0 n); [|discriminate]. apply Z.leb_le in H. lia. Qed.
Lemma cell_off : forall k m a n, wok n = true -> incell k m = true -> ckey k <> ckey a -> ckey k <> ckey (a + n - 1) ->
a + n <= k \/ k + m <= a.
Proof.
intros k m a n HW HC H1 H2. apply wok_bounds in HW. unfold incell in HC. destruct (Z.ltb_spec 0 m); [|discriminate].
apply Pos.eqb_eq in HC. apply ckey_inj in HC. destruct (Z.le_gt_cases (a + n) k) as [|G1]; [left; assumption|]. right.
destruct (Z.le_gt_cases (k + m) a) as [|G2]; [assumption|exfalso].
assert (D : k / 8 = a / 8 \/ k / 8 = (a + n - 1) / 8) by (Z.to_euclidean_division_equations; lia).
destruct D as [D|D]; [apply H1|apply H2]; apply ckey_eq; exact D.
Qed.
Lemma lg_apart_ok : forall log gs g rk n a w v, LXOK log (Some gs) -> In g gs -> lg_apart g gs rk n = true -> 0 <= n ->
In (SE a w v) log -> a_base a <> lg_b g -> ranges_apartB bc (lg_b g) rk n (a_base a) (a_off a) (Z.of_nat w) = true.
Proof.
intros log gs g rk n a w v [HA HG] Hg HP Hn HI NE. destruct (HA _ _ _ HI) as [HW (g' & Hg' & EB)].
apply wok_bounds in HW.
unfold lg_apart in HP. rewrite forallb_forall in HP. specialize (HP g' Hg').
destruct (HG g' Hg') as (_ & HH & _). destruct (HH _ _ _ HI (eq_sym EB)) as [H1 H2].
unfold lg_none in HP. destruct (Z.leb_spec (lg_hi g') (lg_lo g')); [exfalso; lia|].
destruct (eqb_dec (lg_b g) (lg_b g')) as [[_ E2]|[E1 _]]; [exfalso; apply NE; congruence|]. rewrite E1 in HP.
destruct (pd_find (lg_pd g) (lg_b g')) as [pd|] eqn:E; [|discriminate]. apply pd_find_in in E.
destruct (HG g Hg) as (_ & _ & HD & _). specialize (HD _ _ E). rewrite EB in HD. apply APART3_ranges.
apply HD; [exact Hn|lia|].
exact (fast_part pd rk n (lg_lo g') (lg_hi g') _ _ H1 H2 HP).
Qed.
Lemma cell_lookup_ok : forall rb rk nn sx hints acc log,
incell rk (Z.of_nat nn) = true ->
(forall a w v, In (SE a w v) log -> wok (Z.of_nat w) = true) ->
(forall a w v, In (SE a w v) log -> a_base a <> rb -> ranges_apartB bc rb rk (Z.of_nat nn) (a_base a) (a_off a)
(Z.of_nat w) = true) ->
forall r, cell_lookup (List.filter (hitc rb (ckey rk)) log) rk (Z.of_nat nn) nn sx hints acc = Some r ->
log_lookupB bc log rb rk nn sx hints acc = r.
Proof.
intros rb rk nn sx hints acc log HC. induction log as [|[[kb kk] w v] rest IH]; intros HW HA r H.
{ cbn in H. injection H as <-. reflexivity. }
assert (IH' : forall r, cell_lookup (List.filter (hitc rb (ckey rk)) rest) rk (Z.of_nat nn) nn sx hints acc = Some r ->
log_lookupB bc rest rb rk nn sx hints acc = r).
{ apply IH; [intros a w0 v0 HI; exact (HW _ _ _ (or_intror HI))|intros a w0 v0 HI; exact (HA _ _ _ (or_intror HI))]. }
specialize (HW _ _ _ (or_introl eq_refl)). specialize (HA _ _ _ (or_introl eq_refl)). cbn [a_base a_off] in HA.
clear IH.
cbn [log_lookupB]. cbn [List.filter] in H. unfold hitc at 1 in H. cbn [a_base a_off] in H.
destruct (eqb_dec rb kb) as [[E1 E2]|[E1 E2]]; rewrite E1 in H.
- subst kb. rewrite rel_lit_same.
destruct (Pos.eqb (ckey rk) (ckey kk) || Pos.eqb (ckey rk) (ckey (kk + Z.of_nat w - 1)))%bool eqn:HT.
+ cbn [cell_lookup] in H. cbn [a_off] in H. cbv zeta in H.
destruct (Z.leb kk rk); cbn [andb].
* destruct (Z.leb (rk + Z.of_nat nn) (kk + Z.of_nat w)); [injection H as <-; reflexivity|].
destruct (Z.leb (rk + Z.of_nat nn) kk); cbn [orb]; [exact (IH' _ H)|].
destruct (Z.leb (kk + Z.of_nat w) rk); [exact (IH' _ H)|discriminate].
* destruct (Z.leb (rk + Z.of_nat nn) kk); cbn [orb]; [exact (IH' _ H)|].
destruct (Z.leb (kk + Z.of_nat w) rk); [exact (IH' _ H)|discriminate].
+ apply orb_false_iff in HT as [T1 T2]. apply Pos.eqb_neq in T1. apply Pos.eqb_neq in T2.
pose proof (cell_off rk (Z.of_nat nn) kk (Z.of_nat w) HW HC T1 T2) as D. apply wok_bounds in HW.
unfold incell in HC. destruct (Z.ltb_spec 0 (Z.of_nat nn)); [|discriminate].
replace (Z.leb kk rk && Z.leb (rk + Z.of_nat nn) (kk + Z.of_nat w))%bool with false.
2:{ symmetry. apply andb_false_iff. destruct D; [right|left]; apply Z.leb_gt; lia. }
replace (Z.leb (rk + Z.of_nat nn) kk || Z.leb (kk + Z.of_nat w) rk)%bool with true.
2:{ symmetry. apply orb_true_iff. destruct D; [right|left]; apply Z.leb_le; lia. }
exact (IH' _ H).
- rewrite rel_lit_other by exact E1. rewrite (HA (fun e => E2 (eq_sym e))). exact (IH' _ H).
Qed.
Lemma lookF_eq : forall log lx rb rk nn sx hints acc, LXOK log lx ->
lookF bc d lx log rb rk nn sx hints acc = log_lookupB bc log rb rk nn sx hints acc.
Proof.
intros log lx rb rk nn sx hints acc HL. unfold lookF, lookG.
assert (E0 : log_lookupF bc d (LkC None []) log rb rk nn sx hints acc = log_lookupB bc log rb rk nn sx hints acc).
{ apply log_lookupF_eq. split; [exact I|intros kb p []]. }
destruct lx as [gs|]; [|exact E0]. cbv zeta. destruct (lg_find gs rb) as [g|] eqn:F; [|exact E0].
destruct (incell rk (Z.of_nat nn)) eqn:C; [|exact E0]. destruct (lg_apart g gs rk (Z.of_nat nn)) eqn:P; [|exact E0].
destruct (cell_lookup (bkt (lg_t g) (ckey rk)) rk (Z.of_nat nn) nn sx hints acc) as [r|] eqn:R; [|exact E0]. symmetry.
destruct (lg_find_in _ _ _ F) as [Hg EB]. pose proof HL as [HA HG]. destruct (HG g Hg) as (HT & _). rewrite HT, EB in R.
apply cell_lookup_ok; [exact C| | |exact R].
- intros a w v HI. exact (proj1 (HA _ _ _ HI)).
- intros a w v HI NE. rewrite <- EB. apply (lg_apart_ok log gs g rk (Z.of_nat nn) a w v HL Hg P); [lia|exact HI|].
rewrite EB. exact NE.
Qed.
(* ---- the index of a longer log ---- *)
Lemma wr_ivs_ok : forall b lo hi, In (lo, hi) (wr_ivs bc wrs b (dkey b) (base_rangeB bc b)) ->
exists a len, In (KWr a len) (bc_fk bc) /\ cls bc b (base_rangeB bc b) a len = Some (lo, hi).
Proof.
intros b lo hi H. unfold wr_ivs in H. apply in_flat_map in H as ([q K] & HI & H). cbn [fst snd] in H.
match type of H with In _ (if ?x then _ else _) => destruct x; [|destruct H] end.
destruct K as [? ? ?|? ?|? ? ?|? ?|? ?|? ? ?|a len|? ? ? ?|? ? ?|? ?]; try solve [destruct H].
destruct (cls bc b (base_rangeB bc b) a len) as [iv|] eqn:E; [|destruct H].
destruct H as [H|[]]. subst iv. exists a, len. split; [|exact E]. rewrite Hwrs in HI. unfold mk_wrix in HI.
apply in_flat_map in HI as (K & HK & HI). destruct K; try solve [destruct HI]; destruct HI as [HI|[]].
injection HI as _ <- <-. exact HK.
Qed.
Lemma lx0_ok : LXOK [] (lx0 bc wrs).
Proof.
unfold lx0, LXOK. split; [intros a w v []|]. intros g [<-|[]]. repeat split; cbn [lg_b lg_t lg_lo lg_hi lg_pd lg_wr].
- intros c. cbn [List.filter]. unfold bkt. rewrite pt_get_leaf. reflexivity.
- destruct H.
- destruct H.
- intros b p [].
- intros lo hi H. exact (wr_ivs_ok (ELit 0) lo hi H).
Qed.
Lemma filter_none : forall (T : Type) (f : T -> bool) l, (forall x, In x l -> f x = false) -> List.filter f l = [].
Proof. intros T f l H. induction l as [|x r IH]; [reflexivity|]. cbn [List.filter]. rewrite (H x (or_introl eq_refl)).
apply IH. intros y Hy. apply H. right. exact Hy. Qed.
Lemma lg_new_ok : forall log b gs, LXOK log (Some gs) -> lg_find gs b = None -> LXOK log (Some (lg_new bc d wrs b gs)).
Proof.
intros log b gs [HA HG] HN. unfold lg_new. cbv zeta. split.
- intros a w v HI. destruct (HA _ _ _ HI) as [HW (g & Hg & EB)]. split; [exact HW|].
eexists. split; [right; apply in_map; exact Hg|]. cbn [lg_b]. exact EB.
- intros g [<-|Hg].
+ repeat split; cbn [lg_b lg_t lg_lo lg_hi lg_pd lg_wr].
* intros c. unfold bkt. rewrite pt_get_leaf. symmetry. apply filter_none. intros [a w v] HI. unfold hitc.
destruct (HA _ _ _ HI) as [_ (g & Hg & EB)]. destruct (eqb_dec b (a_base a)) as [[_ E]|[E _]];
[|rewrite E; reflexivity].
exfalso. apply (lg_find_none _ _ HN g Hg). congruence.
* exfalso. destruct (HA _ _ _ H) as [_ (g & Hg & EB)]. apply (lg_find_none _ _ HN g Hg). cbn [lg_b] in H0. congruence.
* exfalso. destruct (HA _ _ _ H) as [_ (g & Hg & EB)]. apply (lg_find_none _ _ HN g Hg). cbn [lg_b] in H0. congruence.
* intros b' p H. apply in_map_iff in H as (g & H & _). injection H as <- <-. apply mk_pdesc_ok. apply fs_of_ok.
* exact (wr_ivs_ok b).
+ apply in_map_iff in Hg as (g0 & <- & Hg0). destruct (HG g0 Hg0) as (H1 & H2 & H3 & H4).
repeat split; cbn [lg_b lg_t lg_lo lg_hi lg_pd lg_wr].
* exact H1.
* exact (proj1 (H2 _ _ _ H H0)).
* exact (proj2 (H2 _ _ _ H H0)).
* intros b' p [H|H]; [injection H as <- <-; apply mk_pdesc_ok; apply fs_of_ok|exact (H3 _ _ H)].
* exact H4.
Qed.
Lemma lg_add_ok : forall log gs a w v, LXOK log (Some gs) -> wok (Z.of_nat w) = true ->
(exists g, In g gs /\ lg_b g = a_base a) ->
LXOK (SE a w v :: log) (Some (map (fun g => if expr_eqb (a_base a) (lg_b g) then lg_add (a_off a) (Z.of_nat w)
(SE a w v) g else g) gs)).
Proof.
intros log gs a w v [HA HG] HW (g0 & Hg0 & EB0).
assert (HB : forall g, lg_b (if expr_eqb (a_base a) (lg_b g) then lg_add (a_off a) (Z.of_nat w) (SE a w v) g else g) =
lg_b g) by (intros g; destruct (expr_eqb (a_base a) (lg_b g)); reflexivity).
split.
- intros a' w' v' [H|H].
+ injection H as -> -> ->. split; [exact HW|]. eexists. split; [apply in_map; exact Hg0|]. rewrite HB. exact EB0.
+ destruct (HA _ _ _ H) as [HW' (g & Hg & EB)]. split; [exact HW'|]. eexists. split; [apply in_map; exact Hg|].
rewrite HB. exact EB.
- intros g Hg. apply in_map_iff in Hg as (g1 & <- & Hg1). destruct (HG g1 Hg1) as (H1 & H2 & H3 & H4).
destruct (eqb_dec (a_base a) (lg_b g1)) as [[E1 E2]|[E1 E2]]; rewrite E1.
+ unfold lg_add. cbv zeta. repeat split; cbn [lg_b lg_t lg_lo lg_hi lg_pd lg_wr].
* intros c. rewrite bkt_add, H1, <- E2. cbn [List.filter hitc]. rewrite eqb_refl_e. reflexivity.
* destruct H as [H|H].
-- injection H as -> -> ->. destruct (lg_none g1); [lia|]. destruct (Z.leb_spec (lg_lo g1) (a_off a0)); lia.
-- destruct (H2 _ _ _ H H0) as [A B]. destruct (HA _ _ _ H) as [W _]. apply wok_bounds in W. unfold lg_none.
destruct (Z.leb_spec (lg_hi g1) (lg_lo g1)); [exfalso; lia|]. destruct (Z.leb_spec (lg_lo g1) (a_off a)); lia.
* destruct H as [H|H].
-- injection H as -> -> ->. destruct (lg_none g1); [lia|]. destruct (Z.leb_spec (a_off a0 + Z.of_nat w0) (lg_hi g1));
lia.
-- destruct (H2 _ _ _ H H0) as [A B]. destruct (HA _ _ _ H) as [W _]. apply wok_bounds in W. unfold lg_none.
destruct (Z.leb_spec (lg_hi g1) (lg_lo g1)); [exfalso; lia|].
destruct (Z.leb_spec (a_off a + Z.of_nat w) (lg_hi g1)); lia.
* exact H3.
* exact H4.
+ repeat split.
* intros c. rewrite H1. cbn [List.filter hitc]. destruct (eqb_dec (lg_b g1) (a_base a)) as [[_ E]|[E _]];
[exfalso; apply E2; congruence|]. rewrite E. reflexivity.
* destruct H as [H|H]; [injection H as -> -> ->; exfalso; apply E2; exact H0|exact (proj1 (H2 _ _ _ H H0))].
* destruct H as [H|H]; [injection H as -> -> ->; exfalso; apply E2; exact H0|exact (proj2 (H2 _ _ _ H H0))].
* exact H3.
* exact H4.
Qed.
Lemma lx_add_ok : forall log s lx, LXOK log lx -> LXOK (s :: log) (lx_add bc d wrs s lx).
Proof.
intros log [a w v] [gs|] HL; [|exact I]. unfold lx_add. cbv zeta. destruct (wok (Z.of_nat w)) eqn:HW; [|exact I].
destruct (lg_find gs (a_base a)) as [g|] eqn:F.
- apply lg_add_ok; [exact HL|exact HW|]. exists g. exact (lg_find_in _ _ _ F).
- apply lg_add_ok; [apply lg_new_ok; assumption|exact HW|]. eexists. split; [left; reflexivity|reflexivity].
Qed.
(* ---- the store check ---- *)
Lemma sub_itv_covered : forall a n K b len, K = KWr b len -> sub_itvB bc (a_base a) (a_off a) (Z.of_nat n) b len = true
-> wr_coveredB bc [K] a n = true.
Proof.
intros a n K [kb kk] len -> H. cbn [wr_coveredB]. unfold sub_itvB in H. cbn [a_base a_off] in H.
match type of H with (if ?x then _ else _) = _ => match goal with |- (if ?y then _ else _) = _ => change y with x;
destruct x; [reflexivity|] end end.
match goal with |- (if ?y then _ else _) = _ => destruct y eqn:E; [reflexivity|] end.
match type of H with (if ?x then _ else _) = _ => destruct x; discriminate H end.
Qed.
Lemma storeokX_eq : forall log lx a n, LXOK log lx -> storeokX bc wrs lx a n = storeok_scB bc a n.
Proof.
intros log lx a n HL. unfold storeokX. rewrite Hwrs. rewrite storeokF_eq.
match goal with |- (if ?x then _ else _) = _ => destruct x eqn:E; [|reflexivity] end.
destruct lx as [gs|]; [|discriminate]. destruct (lg_find gs (a_base a)) as [g|] eqn:F; [|discriminate]. cbv zeta in E.
destruct (wok (Z.of_nat n)) eqn:HW; [|discriminate]. apply wok_bounds in HW.
apply existsb_exists in E as ([lo hi] & HI & HT). cbn [fst snd] in HT.
destruct (lg_find_in _ _ _ F) as [Hg EB]. destruct HL as [_ HG]. destruct (HG g Hg) as (_ & _ & _ & H4).
destruct (H4 _ _ HI) as (b & len & HK & HC). rewrite EB in HC.
destruct (Z.leb_spec lo (a_off a)); [|discriminate]. apply Z.leb_le in HT.
unfold storeok_scB. rewrite wr_covered_any.
replace (existsb (fun p => wr_coveredB bc [snd p] a n) (mk_wrix (bc_fk bc))) with true; [reflexivity|]. symmetry.
apply existsb_exists.
exists (dkey (a_base b), KWr b len). split.
- unfold mk_wrix. apply in_flat_map. exists (KWr b len). split; [exact HK|left; reflexivity].
- cbn [snd]. apply (sub_itv_covered a n _ b len eq_refl). eapply cls_ok;
[exact HC|reflexivity|unfold two63z; lia|lia|lia].
Qed.
(* ---- one step ---- *)
Variable segs : list Segment.
Lemma cap_rd_log : forall K i ss, s_log (cap_rd K i ss) = s_log ss.
Proof. intros K i ss. unfold cap_rd. repeat match goal with |- context [match ?x with _ => _ end] => destruct x end;
reflexivity. Qed.
Definition is_wr (i : instr) : bool := match i with Store _ _ _ _ | Sc _ _ _ _ _ _ | Amo _ _ _ _ _ _ _ => true | _ =>
false end.
Lemma stepBI_log : forall kx i ss scr ss' scs scr', sym_stepBI bc kx segs i ss scr = SOk ss' scs scr' ->
if is_wr i then exists s, s_log ss' = s :: s_log ss else s_log ss' = s_log ss.
Proof.
intros kx i ss scr ss' scs scr' H. unfold sym_stepBI in H. cbv zeta in H.
destruct i; cbn [is_wr];
repeat match type of H with
| SStop = _ => discriminate H
| SOk _ _ _ = _ => injection H as <- <- <-
| match ?x with _ => _ end = _ => destruct x
end; cbn [s_log sset sjump]; try reflexivity; try (eexists; reflexivity).
Qed.
Lemma lx_step_ok : forall kx K i ss lx ss' scs scr', LXOK (s_log ss) lx -> sym_stepXBI segs bc kx K i ss scr_nil = SOk
ss' scs scr' ->
LXOK (s_log ss') (lx_step bc d wrs i ss' lx).
Proof.
intros kx K i ss lx ss' scs scr' HL H. unfold sym_stepXBI in H.
destruct (sym_stepBI bc kx segs i ss scr_nil) as [s1 sc1 sr1|] eqn:E; [|discriminate].
destruct (Nat.leb (s_next ss) (s_next s1)); [|discriminate]. injection H as <- _ _. apply stepBI_log in E.
unfold lx_step. rewrite cap_rd_log.
destruct i; cbn [is_wr] in E; try (rewrite E; exact HL); destruct E as [s E]; rewrite E; apply lx_add_ok; exact HL.
Qed.
Lemma stepXG_eq : forall kx kf K i ss lx, LXOK (s_log ss) lx -> kf = mk_kxf kx -> kx = mk_kix (s_know ss) ->
stepXG (lookF bc d lx) (know_lookupF bc kf) (storeokX bc wrs lx) segs bc (kf_kx kf) K i ss = sym_stepXBI segs bc kx K i
ss scr_nil.
Proof.
intros kx kf K i ss lx HL -> ->. change (kf_kx (mk_kxf (mk_kix (s_know ss)))) with (mk_kix (s_know ss)).
change (sym_stepXBI segs bc (mk_kix (s_know ss)) K i ss scr_nil) with
(stepXG (log_lookupB bc) (know_lookupABI bc (mk_kix (s_know ss))) (storeok_scB bc) segs bc (mk_kix (s_know ss)) K i ss).
assert (H1 : forall rb rk nn sx hints acc, lookF bc d lx (s_log ss) rb rk nn sx hints acc = log_lookupB bc (s_log ss) rb
rk nn sx hints acc) by (intros; apply lookF_eq; exact HL).
assert (H2 : forall rb rk n sx hints acc, know_lookupF bc (mk_kxf (mk_kix (s_know ss))) segs (s_know ss) rb rk n sx
hints acc = know_lookupABI bc (mk_kix (s_know ss)) segs (s_know ss) rb rk n sx hints acc) by (intros; apply
know_lookupF_eq).
assert (H3 : forall a n, storeokX bc wrs lx a n = storeok_scB bc a n) by
(intros; exact (storeokX_eq (s_log ss) lx a n HL)).
unfold stepXG. destruct i; try reflexivity; rewrite ?H1, ?H3; try reflexivity;
match goal with |- context [log_lookupB bc (s_log ss) ?a ?b ?c ?e ?f ?g] => destruct
(log_lookupB bc (s_log ss) a b c e f g) end; rewrite ?H2; reflexivity.
Qed.
Lemma execF_eq : forall kn0 t K fuel first stops lx ss ck, bc = mkbc (facts_of kn0) -> s_know ss = kn0 -> LXOK
(s_log ss) lx ->
execF d wrs segs bc (mk_kxf (mk_kix kn0)) t K fuel first stops lx ss ck = sym_execTXBI_go segs bc (mk_kix kn0) t K fuel
first stops ss ck.
Proof.
intros kn0 t K fuel. induction fuel as [|f IH]; intros first stops lx ss ck HB HK HL; [reflexivity|].
cbn [execF sym_execTXBI_go].
do 2 (match goal with |- match ?x with _ => _ end = _ => destruct x as [i|]; try reflexivity end).
rewrite (stepXG_eq (mk_kix kn0) _ K i ss lx HL eq_refl) by (rewrite HK; reflexivity).
pose proof (stepXBI_know segs bc (mk_kix kn0) K i ss scr_nil) as KN.
pose proof (lx_step_ok (mk_kix kn0) K i ss lx) as LX.
destruct (sym_stepXBI segs bc (mk_kix kn0) K i ss scr_nil) as [ss' [|sc scs] scr'|]; try reflexivity.
apply IH; [exact HB|rewrite <- HK; exact (KN _ _ _ eq_refl)|exact (LX _ _ _ HL eq_refl)].
Qed.
End P.
(* ---- the block ---- *)
Lemma run_block_gcF_eq : forall segs IT nx0 K fuel stops cs, run_block_gcF segs IT nx0 K fuel stops cs = run_block_gc
segs IT nx0 K fuel stops cs.
Proof.
intros. unfold run_block_gcF, run_block_gc, run_blockF, run_block. rewrite fresh_okF_eq.
destruct (fresh_ok nx0 cs); [|reflexivity]. cbv zeta.
set (kn0 := s_know (a_ss cs)). set (bc := mkbc (facts_of kn0)). set (s1 := clr _).
unfold sym_execTXBI. change (clr _) with s1.
rewrite (execF_eq bc (mk_dctx (facts_of kn0)) (mk_dctx_ok (facts_of kn0)) (mk_wrix (facts_of kn0)) eq_refl segs kn0 IT K
fuel true stops _ s1 s1 eq_refl eq_refl);
[|exact (lx0_ok bc (mk_wrix (facts_of kn0)) eq_refl)].
set (s2 := sym_execTXBI_go segs bc (mk_kix kn0) IT K fuel true stops s1 s1).
pose proof (carryKF_eq (facts_of kn0) (s_log s2) (s_know s2)) as HC. fold bc in HC. rewrite <- HC. cbv beta iota.
rewrite cs_gcF_eq. reflexivity.
Qed.
