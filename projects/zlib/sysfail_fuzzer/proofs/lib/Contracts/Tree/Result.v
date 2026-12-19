(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Share the tree interfaces from TrInit6p, TrApi6u and TreesApiF6a. *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import
  MemRel DSLayout FillWinMem BitsLib SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState TreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
Local Open Scope Z_scope.

Section Layout.
Variable segs : list Segment.
Variables AL AD AB : Z.

(* Before _tr_init the six tree descriptor words may be uninitialised. *)
Definition initial_values (ds : deflate_state) (p : ds_ptrs) (S : Z) (d : Z * Z * Z * Z * Z * Z) : list Z :=
  let '(d1, d2, d3, d4, d5, d6) := d in
  list_upd (list_upd (list_upd (list_upd (list_upd (list_upd (dsl_vals AL AD AB ds p S)
    37 d1) 39 d2) 40 d3) 42 d4) 43 d5) 45 d6.

Variables (F : franges) (mem0 : heap) (S : Z) (p : ds_ptrs) (PBL : Z).
Definition initial (m : heap) (s : deflate_state) :=
  (exists d, fields segs m S dsl_layout (initial_values s p S d))
  /\ dsl_arrays segs m S s
  /\ tree_lens s
  /\ cells segs m (p_pending_buf p) 1 1 PBL (arr_get (ds_pending_buf s))
  /\ arr_len (ds_pending_buf s) = PBL
  /\ agree_out F mem0 m
  /\ mapped m S dsl_SIZE /\ mapped m (p_pending_buf p) PBL
  /\ Footprint.grows mem0 m.

Local Lemma update_same : forall {A} (l : list A) k d, list_upd l k (nth k l d) = l.
Proof.
  intros A l. induction l as [|x l IH]; intros k d; [destruct k; reflexivity|].
  destruct k as [|k]; cbn [list_upd nth]; [reflexivity|]. rewrite IH. reflexivity.
Qed.

Lemma forget_scalars m s :
  dsl_scalars segs AL AD AB m S p s ->
  exists d, fields segs m S dsl_layout (initial_values s p S d).
Proof.
  intro H. set (v := dsl_vals AL AD AB s p S).
  exists (nth 37 v 0, nth 39 v 0, nth 40 v 0, nth 42 v 0, nth 43 v 0, nth 45 v 0).
  unfold initial_values. cbv beta iota zeta. unfold v. rewrite !update_same. exact H.
Qed.

Lemma forget {m s} : BR segs AL AD AB F mem0 S p PBL m s -> initial m s.
Proof.
  intros [Scalars Rest]. split; [apply forget_scalars |]; assumption.
Qed.

Definition preserved := Footprint.preserves (fun x => in_franges F (bv_unsigned x)) mem0.

Lemma frame_of {m ds} : BR segs AL AD AB F mem0 S p PBL m ds -> preserved m.
Proof. intros (_ & _ & _ & _ & _ & Same & _). exact (Footprint.lift _ _ _ Same). Qed.
End Layout.
Arguments frame_of {_ _ _ _ _ _ _ _ _ _ _} _.

Lemma read {F m n} : preserved F m n -> agree_out F m n.
Proof. apply Footprint.outside. Qed.

Definition post {A : Type} (steps : bvmap 5 word -> heap -> Prop)
    (rep : heap -> A -> Prop) (result : A)
    (exit : bvmap 5 word -> heap -> Prop) :=
  exists R m', steps R m' /\ rep m' result /\ exit R m'.

Abbreviation saved regs clob R :=
  (forall r : reg, reg_in r clob = false -> getr R r = getr regs r).

Definition stack (shadow : option (heap -> Prop)) (regs : bvmap 5 word) (clob : list reg)
    (R : bvmap 5 word) (m : heap) :=
  match shadow with
  | None => saved regs clob R
  | Some zero => zero m /\ saved regs clob R
  end.

Section Calls.
Variable segs : list Segment.
Variables AL AD AB : Z.
Local Abbreviation rep := (BR segs AL AD AB).

Lemma focus : forall F Fc mem0 S p PBL m s,
  rep F mem0 S p PBL m s -> rep Fc m S p PBL m s.
Proof.
  intros F Fc mem0 S p PBL m s (A & B & C & D & E & _ & H & I & _).
  unfold BR. repeat (split; [assumption|]). split; [apply agree_out_refl|].
  split; [exact H|]. split; [exact I|]. intros x Hx. exact Hx.
Qed.

Lemma restore : forall F Fc mem0 S p PBL m m' before after,
  rep F mem0 S p PBL m before -> rep Fc m S p PBL m' after ->
  (forall x, in_franges Fc x -> in_franges F x) ->
  rep F mem0 S p PBL m' after /\ agree_out Fc m m'.
Proof.
  intros F Fc mem0 S p PBL m m' before after Original Returned Sub.
  split; [| exact (read (frame_of Returned))].
  eapply BR_rebase; [exact Original|]. eapply BR_weaken; [exact Returned | exact Sub].
Qed.
End Calls.
