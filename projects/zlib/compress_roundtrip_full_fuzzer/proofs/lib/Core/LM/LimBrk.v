(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimBrk — LimMono (      ,           ): the brk arm (214) across setlim.  NEW.
    brk reads the budget in one place, brk_budget_ok (the grow's byte delta against vm_limit).  So:
    - [brk_limFm]: an outcome at m is, setlim'd, an outcome at setlim L m for every L >= m's limit (the gate only gets
      easier);
    - [brk_limB]: an outcome at setlim L m is a setlim'd outcome at m when brk is NOT budget-refused at m
      (brk_budget_refused_b m req = false: LimMono's premise at that configuration);
    - [brk_limP]: brk keeps vm_limit (forget_vm_ranges is a Fixpoint: one induction). *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch Syscall Mm.Mmap.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimTac.
Import ListNotations.
Open Scope Z_scope.

(** forward transport at a LARGER limit *)
Definition LimFm {A} (S : Sys A) : Prop :=
  forall L i m o, vm_limit (m_vmmaps m) <= L -> S i m o -> S i (setlim L m) (setlim_o L o).

Lemma forget_vm_ranges_setlim : forall rs L m, forget_vm_ranges rs (setlim L m) = setlim L (forget_vm_ranges rs m).
Proof.
  induction rs as [|[a n] rs IH]; intros L m; [reflexivity|]. cbn [forget_vm_ranges].
  change (vm_forget_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n) (setlim L m))
    with (setlim L (vm_forget_range (bv_unsigned a) (bv_unsigned a + bv_unsigned n) m)).
  apply IH.
Qed.

Lemma forget_vm_ranges_limit : forall rs m, vm_limit (m_vmmaps (forget_vm_ranges rs m)) = vm_limit (m_vmmaps m).
Proof. induction rs as [|[a n] rs IH]; intros m; [reflexivity|]. cbn [forget_vm_ranges]. rewrite IH. reflexivity. Qed.

Lemma with_brk_next_setlim : forall L m req r, with_brk_next (setlim L m) req r = setlim L (with_brk_next m req r).
Proof.
  intros L m req r. unfold with_brk_next.
  change (vm_brk (m_vmmaps (setlim L m))) with (vm_brk (m_vmmaps m)).
  change (with_vmmaps (brk_model_next (m_vmmaps (setlim L m)) req r) (setlim L m))
    with (setlim L (with_vmmaps (brk_model_next (m_vmmaps m) req r) m)).
  apply forget_vm_ranges_setlim.
Qed.

Lemma with_brk_next_limit : forall m req r, vm_limit (m_vmmaps (with_brk_next m req r)) = vm_limit (m_vmmaps m).
Proof. intros m req r. unfold with_brk_next. rewrite forget_vm_ranges_limit. reflexivity. Qed.

(** the gates *)
Lemma brk_budget_ok_setlim : forall L m r,
  brk_budget_ok (setlim L m) r = Z.leb (vm_backing_used m + brk_grow_bytes (m_vmmaps m) r) L.
Proof. reflexivity. Qed.

Lemma brk_budget_ok_mono : forall L m r, vm_limit (m_vmmaps m) <= L -> brk_budget_ok m r = true ->
  brk_budget_ok (setlim L m) r = true.
Proof.
  intros L m r HL H. rewrite brk_budget_ok_setlim. unfold brk_budget_ok in H. cbv zeta in H.
  apply Z.leb_le in H. apply Z.leb_le. lia.
Qed.

(** brk_grow_ok at setlim L m is brk_grow_ok at m with the budget conjunct read at L *)
Lemma brk_grow_ok_setlim : forall L m req r,
  brk_grow_ok (setlim L m) req r =
  (let h := m_vmmaps m in
   if Z.ltb 0 (bv_unsigned (vm_brk h)) && Z.ltb (bv_unsigned (vm_brk h)) (bv_unsigned r)
   then let lo := page_round_up_Z (bv_unsigned (vm_brk h)) in
        let hi := page_round_up_Z (bv_unsigned r) in
        (if Z.ltb lo hi
         then Z.leb hi (alloc_top h) && region_free (vm_reserved h ++ vm_maps h) (Z_to_bv 64 lo) (Z_to_bv 64 (hi + page_size - lo))
         else true)
        && brk_budget_ok (setlim L m) r
   else true).
Proof. reflexivity. Qed.

Lemma brk_grow_ok_mono : forall L m req r, vm_limit (m_vmmaps m) <= L -> brk_grow_ok m req r = true ->
  brk_grow_ok (setlim L m) req r = true.
Proof.
  intros L m req r HL H. rewrite brk_grow_ok_setlim. unfold brk_grow_ok in H. cbv zeta in H |- *.
  revert H. match goal with |- context [if ?c then _ else _] => destruct c end; [|auto].
  rewrite !andb_true_iff. intros (H1 & H2). split; [exact H1| exact (brk_budget_ok_mono L m r HL H2)].
Qed.

Lemma brk_r_ok_mono : forall L m req r, vm_limit (m_vmmaps m) <= L -> brk_r_ok m req r = true ->
  brk_r_ok (setlim L m) req r = true.
Proof.
  intros L m req r HL H. unfold brk_r_ok in *. cbv zeta in H |- *.
  change (vm_brk (m_vmmaps (setlim L m))) with (vm_brk (m_vmmaps m)).
  change (min_brk (m_vmmaps (setlim L m))) with (min_brk (m_vmmaps m)).
  revert H. match goal with |- context [if ?c then _ else _] => destruct c end; [auto|].
  match goal with |- context [if ?c then _ else _] => destruct c end; [auto|].
  rewrite !andb_true_iff. intros (H1 & H2). split; [exact H1| exact (brk_grow_ok_mono L m req r HL H2)].
Qed.

(** the reverse gate: not budget-refused at m, so a resolution allowed at setlim L m is allowed at m *)
Lemma brk_r_ok_rev : forall L m req r, brk_budget_refused_b m req = false -> brk_r_ok (setlim L m) req r = true ->
  brk_r_ok m req r = true.
Proof.
  intros L m req r HR H. unfold brk_r_ok in *. cbv zeta in H |- *.
  change (vm_brk (m_vmmaps (setlim L m))) with (vm_brk (m_vmmaps m)) in H.
  change (min_brk (m_vmmaps (setlim L m))) with (min_brk (m_vmmaps m)) in H.
  unfold brk_budget_refused_b in HR. cbv zeta in HR.
  revert H. match goal with |- context [if ?c then _ else _] => destruct c eqn:EQ end; [auto|].
  match goal with |- context [if ?c then _ else _] => destruct c eqn:LT end; [auto|].
  rewrite !andb_true_iff. intros (H1 & H2). split; [exact H1|].
  rewrite brk_grow_ok_setlim in H2. unfold brk_grow_ok. cbv zeta in H2 |- *.
  revert H2. match goal with |- context [if ?c then _ else _] => destruct c eqn:G end; [|auto].
  rewrite !andb_true_iff. intros (H3 & H4). split; [exact H3|].
  (* the grow: r is req (r = old brk would not be above it); the mark is false, so the budget holds at m *)
  apply orb_true_iff in H1. destruct H1 as [E|E]; unfold bv_eqb in E; apply Z.eqb_eq in E.
  - assert (Er : r = req) by (apply bv_eq; exact E). subst r.
    (* destruct c eqn:EQ may already have replaced c in HR *)
    try rewrite EQ in HR. cbn [negb andb] in HR.
    apply andb_true_iff in G. destruct G as (G1 & G2). try rewrite G1 in HR. try rewrite G2 in HR. cbn [andb] in HR.
    destruct (brk_budget_ok m req) eqn:B; [reflexivity|]. try rewrite B in HR. cbn in HR. discriminate HR.
  - apply andb_true_iff in G. destruct G as (_ & G2). apply Z.ltb_lt in G2. lia.
Qed.

(** brk at a larger limit, forward *)
Lemma brk_limFm : forall req, LimFm (brk_spec req).
Proof.
  intros req L i m o HL H. unfold brk_spec in *. apply bind_get_model in H. apply bind_get_model.
  cbv zeta beta in *. unfold choose, modify, pure, bind in *.
  destruct o as [y m2 evs|]; cbn [setlim_o].
  - cbv beta iota in H. lim_dest2.
    match goal with Hr : brk_r_ok m req ?r = true |- _ =>
      do 4 eexists; split; [eexists; split; [exact (brk_r_ok_mono L m req r HL Hr)| reflexivity]|] end.
    split; [| reflexivity]. do 4 eexists. split; [reflexivity|]. split; [| reflexivity].
    rewrite with_brk_next_setlim. reflexivity.
  - cbv beta iota in H. lim_dest2.
Qed.

(** brk keeps the limit *)
Lemma brk_limP : forall req, LimP (brk_spec req).
Proof.
  intros req i m x m' evs H. unfold brk_spec in H. apply bind_get_model in H. cbv zeta beta in H.
  unfold choose, modify, pure, bind in H. cbv beta iota in H. lim_dest2. apply with_brk_next_limit.
Qed.

(** brk at a larger limit, reverse, where brk is not budget-refused at m *)
Lemma brk_limB : forall req L i m o2, brk_budget_refused_b m req = false -> brk_spec req i (setlim L m) o2 ->
  exists o1, brk_spec req i m o1 /\ o2 = setlim_o L o1.
Proof.
  intros req L i m o2 HR H. unfold brk_spec in H. apply bind_get_model in H. cbv zeta beta in H.
  unfold choose, modify, pure, bind in H.
  destruct o2 as [y m2 evs|]; cbv beta iota in H; lim_dest2.
  match goal with Hr : brk_r_ok (setlim L m) req ?r = true |- _ =>
    exists (Ok (mkEffectU r [] (brk_zeros req r (vm_brk (m_vmmaps m))) (brk_unmaps r (vm_brk (m_vmmaps m))) [] [])
               (with_brk_next m req r) []);
    split;
    [ unfold brk_spec; apply bind_get_model; cbv zeta beta; unfold choose, modify, pure, bind; cbv beta iota;
      do 4 eexists; split; [eexists; split; [exact (brk_r_ok_rev L m req r HR Hr) | reflexivity]|];
      split; [|reflexivity]; do 4 eexists; split; [reflexivity|]; split; reflexivity
    | cbn [setlim_o]; rewrite with_brk_next_setlim; reflexivity ] end.
Qed.
