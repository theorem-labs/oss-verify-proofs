(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* A plan that the checker accepts at one memory limit is accepted at every higher limit, with
   the same shape, so one run at the lowest limit a library needs stands for the runs at all.

   WHY: the limit enters the checker only in tests [used + new <= LIMIT] that make a node refuse;
   no state holds it.  [checkL] is the fast checker with one test more: at a brk call that it
   passes as refused, the request must fit the limit too.  The checker for the lower limit
   (YA0c_w.v) asks that, YA0c.v's does not, so an answer of [checkL] serves both. *)
From OSSVerify.Common.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Common.Reusable Require Import YK11 YK0c YK0d YK09 YA01 YA0c.
From OSSVerify.Common.BudgetWit.AW Require YA0c_w.
From OSSVerify.Common.Reusable Require Import EngineG EngineF StepEq NodeEq PlanEq.
Import ListNotations.
Import AX2. Import AX2B. Import APG.
Open Scope Z_scope.
(* ---- the lower limit's brk test (YA0c_w.v's) ---- *)
Definition node_sysL (L : Z) (A : atable) (nx0 : nat) (y : snode) (cs : acs) : option acs :=
match y with YBrk => YA0c_w.APG.node_brk1b A L cs | _ => node_sys A nx0 y cs end.
Definition checkL (segs : list Segment) (IT : itab) (A : atable) (nx0 : nat) (L : Z) :=
checkG run_block_gcF node_mmap2gF node_xF (node_sysL L) segs IT A nx0 L.
(* ---- the nodes ---- *)
Definition Up {T : Type} (o2 o1 : option T) : Prop := forall r, o2 = Some r -> o1 = Some r.
Lemma Up_refl : forall T (o : option T), Up o o. Proof. intros T o r H; exact H. Qed.
Lemma Up_none : forall T (o : option T), Up None o. Proof. intros T o r H; discriminate H. Qed.
Lemma Up_if : forall T (b2 b1 : bool) (x2 x1 : option T), (b2 = true -> b1 = true) -> Up x2 x1 -> Up
(if b2 then x2 else None) (if b1 then x1 else None).
Proof. intros T b2 b1 x2 x1 Hb Hx. destruct b2; [rewrite (Hb eq_refl); exact Hx|apply Up_none]. Qed.
Lemma Up_match : forall T U (o2 o1 : option T) (f : T -> option U), Up o2 o1 -> Up
(match o2 with Some x => f x | None => None end) (match o1 with Some x => f x | None => None end).
Proof. intros T U o2 o1 f H. destruct o2 as [x|]; [rewrite (H x eq_refl); apply Up_refl|apply Up_none]. Qed.
Section L.
Variables L1 L2 : Z.
Hypothesis HL : L2 <= L1.
Lemma budget_up : forall cs x, budget_ok L2 cs x = true -> budget_ok L1 cs x = true.
Proof. intros cs x H. unfold budget_ok in H |- *. apply Z.leb_le in H. apply Z.leb_le. lia. Qed.
Ltac bup := let H := fresh in intro H; repeat rewrite andb_true_iff in H |- *; repeat rewrite orb_true_iff in H |- *;
repeat match goal with H : _ /\ _ |- _ => destruct H | H : _ \/ _ |- _ => destruct H end; repeat split; try assumption;
first [assumption | left; assumption | right; apply budget_up; assumption | apply budget_up; assumption
| match goal with H : (_ <=? L2) = true |- _ => apply Z.leb_le in H; apply Z.leb_le; lia end].
Lemma vis_add_up : forall A cs b n k, Up (vis_add A L2 cs b n k) (vis_add A L1 cs b n k).
Proof.
intros. unfold vis_add. cbv zeta. repeat match goal with |- Up (let '(_, _) := ?x in _) _ => destruct x end.
match goal with |- Up (match ?x with _ => _ end) _ => destruct x; [|apply Up_none] end.
apply Up_if; [bup|apply Up_refl].
Qed.
Lemma vis_add_g_up : forall A cs b n k, Up (vis_add_g A L2 cs b n k) (vis_add_g A L1 cs b n k).
Proof.
intros. unfold vis_add_g. cbv zeta. repeat match goal with |- Up (let '(_, _) := ?x in _) _ => destruct x end.
match goal with |- Up (match ?x with _ => _ end) _ => destruct x; [|apply Up_none] end.
apply Up_if; [bup|apply Up_refl].
Qed.
Lemma mmap_null_up : forall A nx0 cs kd e v, Up (mmap_null_g A nx0 L2 cs kd e v) (mmap_null_g A nx0 L1 cs kd e v).
Proof.
intros. unfold mmap_null_g. destruct (mmap_len cs) as [[[ne nlo] nhi]|]; [|apply Up_none]. cbv zeta.
apply Up_if; [bup|].
destruct v; [apply vis_add_g_up|apply Up_refl].
Qed.
Lemma mmap_grant_up : forall A cs ms b off ne nhi kd e v, Up (mmap_fixed_grant_g A L2 cs ms b off ne nhi kd e v)
(mmap_fixed_grant_g A L1 cs ms b off ne nhi kd e v).
Proof. intros. unfold mmap_fixed_grant_g. cbv zeta. destruct v; [apply vis_add_up|apply Up_refl]. Qed.
Lemma mmap_free_up : forall A cs kd e v, Up (mmap_fixed_free_g A L2 cs kd e v) (mmap_fixed_free_g A L1 cs kd e v).
Proof.
intros. unfold mmap_fixed_free_g. cbv zeta. destruct (fixed_args A cs KHI) as [[[[[b off] ne] nlo] nhi]|];
[apply Up_if; [bup|apply mmap_grant_up]|].
destruct (fixed_args A cs CEIL) as [[[[[b off] ne] nlo] nhi]|]; [|apply Up_none].
destruct (find_hole _ _ _ _); [|apply Up_none].
apply Up_if; [bup|apply mmap_grant_up].
Qed.
(* The dispatch on the call's two literals, with the two arms' functions as parameters. *)
Lemma mmap2_up : forall A nx0 cs, Up (node_mmap2g A nx0 L2 cs) (node_mmap2g A nx0 L1 cs).
Proof.
intros. unfold node_mmap2g. destruct (mmap_gate cs) as [[[prot flags] isnull]|]; [|apply Up_none]. cbv zeta.
apply Up_match with (f := fun csG => Some (refuse cs, csG)).
generalize (mmap_null_up A nx0 cs) (mmap_free_up A cs). generalize (mmap_null_g A nx0 L2 cs) (mmap_null_g A nx0 L1 cs)
(mmap_fixed_free_g A L2 cs) (mmap_fixed_free_g A L1 cs).
intros n2 n1 f2 f1 Hn Hf.
destruct isnull; (destruct prot as [|p|p]; [| |apply Up_none]);
repeat match goal with
| |- Up (match ?x with _ => _ end) _ => destruct x
end; first [apply Up_none | apply Hn | apply Hf].
Qed.
Lemma brk2_up : forall A cs, Up (node_brk2g A L2 cs) (node_brk2g A L1 cs).
Proof.
intros. unfold node_brk2g.
repeat match goal with |- Up (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x; try apply Up_none end.
apply Up_if; [unfold brk_grow_possible_g; bup|]. cbv zeta. destruct (split_lit (a_brk cs)) as [bb bk].
apply Up_match with (f := fun csB => Some (_, csB)). apply vis_add_g_up.
Qed.
Lemma mmap_in_up : forall A cs arm, Up (mmap_fixed_in_g A L2 cs arm) (mmap_fixed_in_g A L1 cs arm).
Proof.
intros. unfold mmap_fixed_in_g. destruct (fixed_in_args_g cs arm) as [[[[[[b off] ne] nlo] nhi] m]|]; [|apply Up_none].
cbv zeta.
apply Up_if; [destruct arm; auto using budget_up|]. destruct arm; first [apply vis_add_g_up|apply Up_refl].
Qed.
Lemma mmapin_up : forall A hole cs, Up (node_mmapin_g A L2 hole cs) (node_mmapin_g A L1 hole cs).
Proof.
intros. unfold node_mmapin_g. destruct (mmap_gate cs) as [[[prot flags] []]|]; try apply Up_none. cbv zeta.
match goal with |- Up (match ?x with _ => _ end) _ => destruct x as [arm|]; [|apply Up_none] end.
destruct (fixed_in_args_g cs arm) as [[[[[[b off] ne] nlo] nhi] m]|]; [|apply Up_none].
apply Up_match with (f := fun csO => Some (_, csO, _)). apply mmap_in_up.
Qed.
Lemma mprotect2_up : forall A cs, Up (node_mprotect2g A L2 cs) (node_mprotect2g A L1 cs).
Proof.
intros. unfold node_mprotect2g. apply Up_match with (f := fun csG => Some (refuse cs, csG)). unfold node_mprotect_g.
repeat match goal with |- Up (match ?x with _ => _ end) (match ?x with _ => _ end) => destruct x; try apply Up_none end.
cbv zeta. apply Up_if; [bup|apply vis_add_g_up].
Qed.
Lemma ghost_up : forall cs b n, Up (node_ghost L2 cs b n) (node_ghost L1 cs b n).
Proof. intros. unfold node_ghost. destruct (xhi (kn cs) n); [|apply Up_none]. apply Up_if; [bup|apply Up_refl]. Qed.
Lemma splitvis_up : forall args cs, Up (xn_splitvis L2 args cs) (xn_splitvis L1 args cs).
Proof.
intros. unfold xn_splitvis. destruct args as [|a [|]]; try apply Up_none. unfold node_splitvis_g. cbv zeta.
match goal with |- Up (match ?x with _ => _ end) _ => destruct x as [|p [|]]; try apply Up_none end.
destruct (split_lit (fst p)). apply Up_if; [bup|apply Up_refl].
Qed.
Lemma sysL_up : forall A nx0 y cs, Up (node_sysL L2 A nx0 y cs) (node_sys A nx0 y cs).
Proof. intros. destruct y; try apply Up_refl. cbn [node_sysL node_sys]. unfold YA0c_w.APG.node_brk1b.
destruct (YA0c_w.APG.brk1_budget L2 cs); [apply Up_refl|apply Up_none]. Qed.
(* ---- the checker ---- *)
Variables XN2 XN1 : nat -> list expr -> acs -> option acs.
Hypothesis HXN : forall id args cs, Up (XN2 id args cs) (XN1 id args cs).
Variables HS2 HS1 : nat -> option acs.
Hypothesis HHS : forall h, HS2 h = HS1 h.
Theorem check_up : forall segs IT A nx0 rz XE XB hl KC bf fuel lc cs p s,
checkL segs IT A nx0 L2 rz XN2 XE XB HS2 hl KC bf fuel lc cs p = COk s ->
check segs IT A nx0 L1 rz XN1 XE XB HS1 hl KC bf fuel lc cs p = COk s.
Proof.
intros segs IT A nx0 rz XE XB hl KC bf fuel lc cs p s H. rewrite check_G. unfold checkL in H.
rewrite (checkG_ext _ run_block_gc _ node_mmap2g _ node_x (node_sysL L2) run_block_gcF_eq node_mmap2gF_eq node_xF_eq) in
H.
revert lc cs p s H. unfold checkG. induction fuel as [|f IH]; intros lc cs p s H; [discriminate H|].
cbn fix beta iota in H |- *. cbv zeta in H |- *.
destruct p;
repeat match type of H with
| CErr _ _ _ = COk _ => discriminate H
| match ?x with _ => _ end = COk _ =>
  let T := type of x in
  lazymatch T with
  | cres => let E := fresh "E" in destruct x eqn:E; [|discriminate H]; try (apply IH in E; rewrite E)
  | _ =>
    lazymatch x with
    | node_mmap2g A nx0 L2 cs => let E := fresh "E" in destruct x as [[? ?]|] eqn:E;
[apply (mmap2_up A nx0 cs) in E; rewrite E|discriminate H]
    | node_brk2g A L2 cs => let E := fresh "E" in destruct x as [[? ?]|] eqn:E;
[apply (brk2_up A cs) in E; rewrite E|discriminate H]
    | node_mmapin_g A L2 ?h cs => let E := fresh "E" in destruct x as [[[? ?] ?]|] eqn:E;
[apply (mmapin_up A h cs) in E; rewrite E|discriminate H]
    | node_mmapin2_g A L2 cs => discriminate H (* this node always refuses *)
    | node_mprotect2g A L2 cs => let E := fresh "E" in destruct x as [[? ?]|] eqn:E;
[apply (mprotect2_up A cs) in E; rewrite E|discriminate H]
    | node_ghost L2 cs ?b ?n => let E := fresh "E" in destruct x eqn:E;
[apply (ghost_up cs b n) in E; rewrite E|discriminate H]
    | node_sysL L2 A nx0 ?y cs => let E := fresh "E" in destruct x eqn:E;
[apply (sysL_up A nx0 y cs) in E; rewrite E|discriminate H]
    | XN2 ?i ?a cs => let E := fresh "E" in destruct x eqn:E; [apply (HXN i a cs) in E; rewrite E|discriminate H]
    | HS2 ?h => rewrite <- (HHS h); destruct x
    | _ => destruct x
    end
  end
end; try exact H; try (apply IH; exact H).
Qed.
Lemma XNGL_up : forall segs XN id args cs, Up (XNGL L2 segs XN id args cs) (XNGL L1 segs XN id args cs).
Proof. intros. unfold XNGL. destruct (Nat.eqb id XNGL_SPLITVIS); [apply splitvis_up|apply Up_refl]. Qed.
End L.
(* The form that a target's certificate uses: the node tables are [XNGL] at the two limits. *)
Theorem cert_up : forall L1 L2, L2 <= L1 -> forall segs IT A nx0 rz XN XE XB HS hl KC bf fuel lc cs p s,
checkL segs IT A nx0 L2 rz (XNGL L2 segs XN) XE XB HS hl KC bf fuel lc cs p = COk s ->
check segs IT A nx0 L1 rz (XNGL L1 segs XN) XE XB HS hl KC bf fuel lc cs p = COk s.
Proof.
intros L1 L2 HL segs IT A nx0 rz XN XE XB HS hl KC bf fuel lc cs p s.
exact (check_up L1 L2 HL _ _ (XNGL_up L1 L2 HL segs XN) _ _ (fun h => eq_refl) segs IT A nx0 rz XE XB hl KC bf fuel lc
cs p s).
Qed.
