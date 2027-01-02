(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* The variable tests of EngineF.v are YK09.v's: all variables below a bound ([fresh_okF_eq]),
   the entries whose variables are live ([cs_gcF_eq]), the end of a call ([after_callF_eq]).

   WHY: every node of the plan checker makes these tests on the whole state. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
From OSSVerify.Common.Reusable Require Import NatKey EngineF.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
Lemma vltF_eq : forall b e, vltF b e = expr_vars_lt b e.
Proof.
intros b e. induction e as [z1|v|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|sx lo n e1 IH1|sx k
i n]; cbn [vltF expr_vars_lt];
rewrite ?IH1, ?IH2; try reflexivity. apply ltb16_eq.
Qed.
Lemma kvltF_eq : forall b K, kvltF b K = kentry_vars_lt b K.
Proof.
intros b K. destruct K; cbn [kvltF kentry_vars_lt]; unfold saddr_vars_lt; rewrite ?vltF_eq; try reflexivity.
repeat match goal with |- context [expr_vars_lt ?b ?e] => destruct (expr_vars_lt b e) end; reflexivity.
Qed.
Lemma knltF_eq : forall b k, knltF b k = kn_vars_lt b k.
Proof. intros b k. induction k as [|K r IH]; [reflexivity|]. cbn [knltF kn_vars_lt]. rewrite kvltF_eq, IH. reflexivity.
Qed.
Lemma evF_eq : forall e acc, evF e acc = expr_vars_t e acc.
Proof.
intros e. induction e as [z1|v|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|sx lo n e1 IH1|sx k i
n]; intros acc; cbn [evF expr_vars_t];
rewrite ?IH1, ?IH2; try reflexivity; try (rewrite IH2, IH1; reflexivity). rewrite vkeyF_eq. reflexivity.
Qed.
Lemma fold_right_pt : forall (X Y : Type) (f g : X -> Y -> Y) l a b, (forall x y, f x y = g x y) -> a = b -> fold_right
f a l = fold_right g b l.
Proof. intros X Y f g l a b H E. subst b. induction l as [|x r IH]; [reflexivity|]. cbn [fold_right]. rewrite IH, H.
reflexivity. Qed.
Lemma live_varsF_eq : forall cs, live_varsF cs = live_vars_t cs.
Proof.
intros cs. unfold live_varsF, live_vars_t. cbv zeta. rewrite evF_eq. f_equal.
assert (E : forall a b : ptree unit, a = b -> match a_fd cs with FdFile _ l o => evF l (evF o a) | _ => a end = match
a_fd cs with FdFile _ l o => expr_vars_t l (expr_vars_t o b) | _ => b end).
{ intros a b ->. destruct (a_fd cs); rewrite ?evF_eq; reflexivity. }
apply E. clear E.
repeat (apply fold_right_pt; [intros x y; try destruct x; rewrite ?evF_eq; reflexivity|]). reflexivity.
Qed.
Section V.
Variable nx0 : nat.
Lemma fresh_okF_eq : forall cs, fresh_okF nx0 cs = fresh_ok nx0 cs.
Proof.
intros cs. unfold fresh_okF, fresh_ok. cbv zeta. rewrite knltF_eq. destruct (kn_vars_lt (nxt cs) (kn cs)).
- rewrite andb_true_r. reflexivity.
- rewrite andb_false_r. reflexivity.
Qed.
Lemma ealF_eq : forall t e, ealF nx0 t e = expr_all_live_t nx0 t e.
Proof.
intros t e. induction e as [z1|v|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|op e1 IH1 e2 IH2|sx lo n e1 IH1|sx k
i n]; cbn [ealF expr_all_live_t];
rewrite ?IH1, ?IH2; try reflexivity. rewrite vkeyF_eq. reflexivity.
Qed.
Lemma gc_entryF_eq : forall spb spk t K, gc_entryF nx0 spb spk t K = kn_gc_entry_t nx0 spb spk t K.
Proof.
intros spb spk t K. destruct K as [[b o] w v|[b o] l|[b o] l bk|lo hi|e m|e lo hi|[b o] n|a1 n1 a2 n2|[b o] l c|[b o]
l]; cbn [gc_entryF kn_gc_entry_t]; rewrite ?ealF_eq;
try reflexivity; try (destruct l; try reflexivity); try (destruct (expr_eqb b spb); reflexivity).
repeat match goal with |- context [expr_all_live_t nx0 ?b ?e] => destruct (expr_all_live_t nx0 b e) end; reflexivity.
Qed.
Lemma cs_gcF_eq : forall cs, cs_gcF nx0 cs = cs_gc nx0 cs.
Proof.
intros cs. unfold cs_gcF, cs_gc. destruct (split_lit (reg cs 2)) as [spb spk]. cbv zeta. rewrite live_varsF_eq.
f_equal. apply filter_ext. intros K. apply gc_entryF_eq.
Qed.
Lemma after_callF_eq : forall cs ret rv k', after_callF nx0 cs ret rv k' = after_call nx0 cs ret rv k'.
Proof.
intros cs ret rv k'. unfold after_callF, after_call. cbv zeta. rewrite fresh_okF_eq, knltF_eq.
replace (match rv with Some e => vltF (s_next (a_ss cs)) e | None => true end) with
(match rv with Some e => expr_vars_lt (s_next (a_ss cs)) e | None => true end)
by (destruct rv; rewrite ?vltF_eq; reflexivity).
destruct (fresh_ok nx0 cs); [|reflexivity]. destruct (kn_vars_lt (s_next (a_ss cs)) k'); reflexivity.
Qed.
End V.
