(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import List ZArith Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.AS Require Import AxSymExec3.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.St Require Import AsanPlanCore AsanPlan AsanNodesWJoin.
Import AP AX2 ListNotations.
Local Open Scope Z_scope.

Definition op_le {T} (l h : option T) := forall v, l = Some v -> h = Some v.
Definition ck_le (l h : cres) := forall sh, l = COk sh -> h = COk sh.
Definition bool_le (a b : bool) := a = true -> b = true.

Lemma mono_and a b x y : bool_le a b -> bool_le x y -> bool_le (a && x) (b && y).
Proof. unfold bool_le. intros A X H. apply andb_true_iff in H as [Ha Hx]. now rewrite (A Ha), (X Hx). Qed.
Lemma mono_or a b x y : bool_le a b -> bool_le x y -> bool_le (a || x) (b || y).
Proof.
  unfold bool_le. intros A X H. apply orb_true_iff in H as [H|H];
    [now rewrite (A H)|rewrite (X H); apply orb_true_r].
Qed.

Section Budget.
Variables low high : Z.
Hypothesis LE : low <= high.
Local Lemma above n : bool_le (n <=? low) (n <=? high).
Proof. intros H. apply Z.leb_le in H. apply Z.leb_le. exact (Z.le_trans _ _ _ H LE). Qed.

Local Ltac mono_guard :=
  lazymatch goal with
  | |- bool_le ?a ?a => exact (fun H => H)
  | |- bool_le (_ && _) (_ && _) => apply mono_and; mono_guard
  | |- bool_le (_ || _) (_ || _) => apply mono_or; mono_guard
  | |- bool_le (budget_ok _ _ _) (budget_ok _ _ _) => apply above
  | |- bool_le (_ <=? _) (_ <=? _) => apply above
  | |- bool_le (brk_grow_possible _ _ _ _) (brk_grow_possible _ _ _ _) => unfold brk_grow_possible; mono_guard
  end.

Local Ltac mono H lift :=
  cbv beta iota zeta in H |- *;
  first [discriminate H |
    lazymatch goal with
    | H : ?x = ?v |- ?y = ?v =>
      first [constr_eq x y; exact H |
        lazymatch x with
        | match ?d with _ => _ end =>
          lazymatch y with
          | match ?e with _ => _ end =>
            first [constr_eq d e; destruct d; mono H lift |
              lazymatch type of d with
              | bool =>
                let B := fresh in assert (B : bool_le d e) by mono_guard;
                let E := fresh in destruct d eqn:E; [rewrite (B eq_refl); mono H lift|discriminate H]
              | option _ =>
                let B := fresh in assert (B : op_le d e) by (first [lift | let H1 := fresh in let v := fresh in intros v H1; mono H1 lift]);
                let E := fresh in destruct d eqn:E; [rewrite (B _ eq_refl); mono H lift|discriminate H]
              | cres =>
                let B := fresh in assert (B : ck_le d e) by lift;
                let E := fresh in destruct d eqn:E; [rewrite (B _ eq_refl); mono H lift|discriminate H]
              end]
          end
        | _ => lazymatch type of x with
          | option _ => let G := fresh in assert (G : op_le x y) by lift; exact (G _ H)
          | cres => let G := fresh in assert (G : ck_le x y) by lift; exact (G _ H)
          end
        end]
    end].

Local Lemma vis A cs b n k : op_le (vis_add A low cs b n k) (vis_add A high cs b n k).
Proof. intros v H. unfold vis_add in H |- *. mono H ltac:(fail). Qed.

Local Opaque vis_add.
Local Lemma ghost cs b n : op_le (node_ghost low cs b n) (node_ghost high cs b n).
Proof. intros v H. unfold node_ghost in H |- *. mono H ltac:(fail). Qed.

Local Lemma null A nx cs k e v : op_le (mmap_null A nx low cs k e v) (mmap_null A nx high cs k e v).
Proof. intros out H. unfold mmap_null in H |- *. mono H ltac:(first [apply vis]). Qed.

Local Lemma fixed_grant A cs ms b off ne nhi k e v : op_le (mmap_fixed_grant A low cs ms b off ne nhi k e v) (mmap_fixed_grant A high cs ms b off ne nhi k e v).
Proof. intros out H. unfold mmap_fixed_grant in H |- *. mono H ltac:(first [apply vis]). Qed.

Local Lemma fixed_free A cs k e v : op_le (mmap_fixed_free A low cs k e v) (mmap_fixed_free A high cs k e v).
Proof. intros out H. unfold mmap_fixed_free in H |- *. mono H ltac:(first [apply fixed_grant]). Qed.

Local Opaque mmap_null mmap_fixed_grant mmap_fixed_free.
Local Lemma fixed_in A cs arm : op_le (mmap_fixed_in A low cs arm) (mmap_fixed_in A high cs arm).
Proof. intros out H. unfold mmap_fixed_in in H |- *. destruct arm; mono H ltac:(first [apply vis]). Qed.

Local Lemma prot1 A cs : op_le (node_mprotect A low cs) (node_mprotect A high cs).
Proof. intros out H. unfold node_mprotect in H |- *. mono H ltac:(first [apply vis]). Qed.

Local Lemma prot2 A cs : op_le (node_mprotect2 A low cs) (node_mprotect2 A high cs).
Proof. intros out H. unfold node_mprotect2 in H |- *. mono H ltac:(first [apply prot1]). Qed.

Local Lemma brk2 A cs : op_le (node_brk2 A low cs) (node_brk2 A high cs).
Proof. intros out H. unfold node_brk2 in H |- *. mono H ltac:(first [apply vis]). Qed.

Local Opaque node_ghost node_brk2 node_mprotect2 mmap_fixed_in.
Local Lemma map2 A nx cs : op_le (node_mmap2 A nx low cs) (node_mmap2 A nx high cs).
Proof. intros out H. unfold node_mmap2 in H |- *. mono H ltac:(first [apply null | apply fixed_free]). Qed.

Local Lemma mapin A hole cs : op_le (node_mmapin A low hole cs) (node_mmapin A high hole cs).
Proof. intros out H. unfold node_mmapin in H |- *. mono H ltac:(first [apply fixed_in]). Qed.

Local Lemma external segs A nx id args cs : op_le (XNS segs A nx low id args cs) (XNS segs A nx high id args cs).
Proof. intros out H. unfold XNS, node_vis in H |- *. mono H ltac:(first [apply vis]). Qed.

Local Opaque node_mmap2 node_mmapin XNS.
Theorem checked_at_larger_budget segs IT A nx XE XB HS KC BF fuel lc cs p :
  ck_le (check segs IT A nx low (XNS segs A nx low) XE XB HS KC BF fuel lc cs p)
        (check segs IT A nx high (XNS segs A nx high) XE XB HS KC BF fuel lc cs p).
Proof.
  revert lc cs p. induction fuel as [|f IH]; intros lc cs p sh H; [discriminate H|].
  destruct p; cbn [check] in H |- *;
    mono H ltac:(first [apply IH | apply brk2 | apply map2 | apply mapin | apply prot2 | apply ghost | apply external]).
Qed.
End Budget.
