(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * LM.LimTac — LimMono (      ,           ): the generic tactics that transport a syscall arm across [setlim].  NEW.
    Measured on lps's whole spec_table (scratch asnx/lms1,            19:xxZ): [lim_auto2] closes LimF for 79 of the
    86 non-allocation arms and [limp_auto] closes LimP for 82 of the 90 arms, with no arm-specific line.
    The method, for LimF (S at m implies S at setlim L m, the outcome so changed):
    - [lim_head] rewrites the leading readers (bind_input_iff, lps's bind_get_model);
    - [lim_unf_all] (LM/LimUnf, generated) unfolds every Sys-typed definition of lps;
    - [lim_proj] / [lim_scrut] turn a projection or scrutinee of [setlim L m] that does not read the limit into its
      [m] form, by a conversion check (so a term that DOES read the limit is never touched);
    - [lim_case] cases on the scrutinees (hypothesis and goal together), [lim_dest2] / [lim_hcase] destructure the
      hypothesis to a fixed point;
    - [lim_fin2] flattens the goal, solves the outcome equations first, then chooses disjuncts recursively. *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase Fs State Monad Specs.
From LinuxProcessSemantics.LinuxProcessSem.Sys Require Import SyscallTable Dispatch.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimDefs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.LM.LimUnf.
Import ListNotations.

Lemma bind_input_iff {A} (k : SyscallInput -> Sys A) : forall i m o, bind input k i m o <-> k i i m o.
Proof.
  intros i m o. unfold bind, input. destruct o as [y m2 evs|]; split.
  - intros (x & m1 & evs1 & evs2 & E & K & ->). injection E as -> -> ->. exact K.
  - intros K. exists i, m, [], evs. split; [reflexivity|]. split; [exact K| reflexivity].
  - intros [E | (x & m1 & evs1 & E & K)]; [discriminate E|]. injection E as -> -> ->. exact K.
  - intros K. right. exists i, m, []. split; [reflexivity| exact K].
Qed.

(** the leading readers: the chain at the model (and input) it starts in *)
Ltac lim_head :=
  repeat (first [rewrite bind_input_iff in * | rewrite bind_get_model in *]; cbv beta in * ).

(** a projection of [setlim L m] that does not read the limit IS that projection of [m], by conversion *)
Ltac lim_proj :=
  repeat match goal with
  | |- context [?f (setlim ?L ?m)] =>
      lazymatch type of (f (setlim L m)) with
      | Model => fail
      | outcome _ -> Prop => fail
      | _ => progress change (f (setlim L m)) with (f m)
      end
  end.

(** a match scrutinee that mentions [setlim L m] anywhere: every [setlim L m] in it becomes [m] when that is a
    conversion *)
Ltac lim_scrut :=
  repeat match goal with
  | |- context [match ?x with _ => _ end] =>
      lazymatch x with
      | context [setlim ?L ?m] =>
          let F := eval pattern (setlim L m) in x in
          lazymatch F with
          | ?G _ => let x' := eval cbv beta in (G m) in progress change x with x'
          end
      end
  end.

(** case on every scrutinee of the goal (the hypothesis is reverted into it, so it is cased with it) *)
Ltac lim_case :=
  repeat match goal with
  | |- context [match ?x with _ => _ end] => let E := fresh "E" in destruct x eqn:E; cbv beta iota
  end.

Ltac lim_dest2 :=
  repeat match goal with
  | H : exists _, _ |- _ => destruct H
  | H : _ /\ _ |- _ => destruct H
  | H : _ \/ _ |- _ => destruct H
  | H : None = Some _ |- _ => discriminate H
  | H : Some _ = None |- _ => discriminate H
  | H : true = false |- _ => discriminate H
  | H : false = true |- _ => discriminate H
  | H : Some _ = Some _ |- _ => injection H; clear H; intros; subst
  | H : Ok _ _ _ = Ok _ _ _ |- _ => injection H; clear H; intros; subst
  | H : Ok _ _ _ = Unmodeled |- _ => discriminate H
  | H : Unmodeled = Ok _ _ _ |- _ => discriminate H
  end.

(** inner readers: a hypothesis's match is cased; the goal's same match follows it once its witness is fixed *)
Ltac lim_hcase :=
  repeat match goal with
  | H : context [match ?x with _ => _ end] |- _ =>
      let E := fresh "E" in destruct x eqn:E; cbv beta iota in *
  end.

Ltac lim_follow :=
  cbv beta iota; try lim_proj; try lim_scrut;
  repeat match goal with
  | E : ?x = _ |- context [match ?x with _ => _ end] => rewrite E; cbv beta iota
  end.

(** the first finishing pass: witnesses in order, a nested disjunction tried left then right *)
Ltac lim_fin :=
  repeat (first
    [ match goal with
      | |- exists _, _ => eexists
      | |- _ /\ _ => split
      | |- Ok _ _ _ = Ok _ _ _ => reflexivity
      | |- @Unmodeled _ = @Unmodeled _ => reflexivity
      end; lim_follow
    | progress lim_follow
    | match goal with |- _ \/ _ => first [left; solve [lim_fin] | right; solve [lim_fin]] end ]);
  first [reflexivity | eassumption].

(** the second finishing pass: flatten, solve every outcome equation first (the last conjunct often fixes a bind's
    value), only then choose disjuncts, recursively; a goal stuck on a match recurses only after progress *)
Ltac lim_flat := repeat match goal with |- exists _, _ => eexists | |- _ /\ _ => split end.
Ltac lim_okeq := match goal with
  | |- Ok _ _ _ = Ok _ _ _ => reflexivity
  | |- @Unmodeled _ = @Unmodeled _ => reflexivity
  end.
Ltac lim_fin2 :=
  lim_flat; try lim_okeq; lim_follow;
  first
    [ lim_okeq | reflexivity | eassumption
    | match goal with
      | |- _ \/ _ => first [left; solve [lim_fin2] | right; solve [lim_fin2]]
      | |- exists _, _ => solve [lim_fin2]
      | |- _ /\ _ => solve [lim_fin2]
      | |- context [match _ with _ => _ end] => progress lim_follow; solve [lim_fin2]
      end ].

(** LimF of one arm *)
Ltac lim_auto2 :=
  intros ? ? ? o H; cbn [sa_spec] in *; lim_unf_all; lim_head;
  cbv beta iota zeta delta [bind get_model input] in *;
  destruct o; cbn [setlim_o]; revert H; lim_proj; try lim_scrut; lim_case; intro H;
  repeat progress (lim_dest2; lim_hcase);
  try solve [lim_fin2 | lim_fin | left; lim_fin | right; lim_fin].

(** LimP of one arm *)
Ltac limp_auto :=
  intros ? ? ? ? ? H; cbn [sa_spec] in *; lim_unf_all; lim_head;
  cbv beta iota zeta delta [bind get_model input] in *;
  repeat progress (lim_dest2; lim_hcase);
  try solve [reflexivity | cbn; reflexivity].
