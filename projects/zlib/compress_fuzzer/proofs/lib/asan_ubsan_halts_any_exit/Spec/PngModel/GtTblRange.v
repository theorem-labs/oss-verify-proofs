(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_ubsan_halts_any_exit.Spec.PngModel Require Import
  Base Inftrees.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* ######################################################################### *)
(* 1.  The predicate, in expansion-1's shape                                  *)
(* ######################################################################### *)

Definition TblRangeE (e : Code) : Prop :=
  0 <= c_op e < 256 /\ 0 <= c_bits e < 256 /\ 0 <= c_val e < 65536.

Definition TblRangeT (t : ztbl) : Prop := forall i, TblRangeE (t i).

(* ######################################################################### *)
(* 2.  THE CHEAP HALF — free at every write, unconditionally                   *)
(* ######################################################################### *)

(** No hypotheses on [op], [bits] or [val]: negative, huge, anything.  The
    truncations in the constructor are the whole proof. *)
Theorem mkCodeT_in_range : forall op bits val, TblRangeE (mkCodeT op bits val).
Proof.
  intros op bits val. unfold TblRangeE, mkCodeT, u8, u16. cbn [c_op c_bits c_val].
  repeat split; apply Z.mod_pos_bound; lia.
Qed.

(** And it is not vacuous on the arguments the model actually passes — pinned at a
    negative and at an over-range value, since those are the two cases a reader
    would doubt. *)
Example mkCodeT_in_range_at_awkward_arguments :
  (c_op (mkCodeT (-1) 0 0), c_val (mkCodeT 0 0 70000), c_bits (mkCodeT 999 999 999))
  = (255, 4464, 231).
Proof. vm_compute. reflexivity. Qed.

(** Preservation under the table setter is immediate, which is why the residue is
    about the WRITE SITES rather than about the setter. *)
Lemma tblrange_tset : forall t i e,
  TblRangeT t -> TblRangeE e -> TblRangeT (tset t i e).
Proof.
  intros t i e Ht He j. unfold tset. destruct (Z.eqb j i); [exact He|apply Ht].
Qed.

Corollary tblrange_tset_mkCodeT : forall t i op bits val,
  TblRangeT t -> TblRangeT (tset t i (mkCodeT op bits val)).
Proof.
  intros. apply tblrange_tset; [assumption|apply mkCodeT_in_range].
Qed.

(** THE INITIAL TABLE the [makefixed] and [state_fresh] call sites pass, so the
    eventual theorem's hypothesis is dischargeable rather than a shape nobody can
    supply.  [tnone] is [fun _ => mkCode 0 0 0] ([Base.tnone]) — note [mkCode],
    the raw constructor, not [mkCodeT], so this does NOT follow from
    [mkCodeT_in_range] and needs its own two lines. *)
Lemma tblrange_tnone : TblRangeT tnone.
Proof.
  intros i. unfold TblRangeT, TblRangeE, tnone. cbn [c_op c_bits c_val].
  repeat split; lia.
Qed.

(* ######################################################################### *)
(* 3.  THE RESIDUE, named and stated — NOT proved here                        *)
(* ######################################################################### *)

(** The one disjunction that retires the family.  A [Definition] of a Prop, never
    an unproved theorem, so nothing here can be mistaken for proved. *)
Definition TblProvenance : Prop :=
  forall ty lens codes root0 t0 out i,
    it_model ty lens codes root0 t0 = Some out ->
    o_tbl out i = t0 i \/ exists op bits val, o_tbl out i = mkCodeT op bits val.

Theorem provenance_gives_range :
  TblProvenance ->
  forall ty lens codes root0 t0 out,
    TblRangeT t0 ->
    it_model ty lens codes root0 t0 = Some out ->
    TblRangeT (o_tbl out).
Proof.
  intros Hprov ty lens codes root0 t0 out Ht0 Hmodel i.
  destruct (Hprov ty lens codes root0 t0 out i Hmodel) as [Heq | [op [bits [val Heq]]]].
  - rewrite Heq. apply Ht0.
  - rewrite Heq. apply mkCodeT_in_range.
Qed.

(** At the real call site, with the initial-table hypothesis discharged — the form
    a consumer wants, so nobody has to notice that [tnone] satisfies it. *)
Corollary provenance_gives_range_at_tnone :
  TblProvenance ->
  forall ty lens codes root0 out,
    it_model ty lens codes root0 tnone = Some out ->
    TblRangeT (o_tbl out).
Proof.
  intros Hprov ty lens codes root0 out Hmodel.
  apply (provenance_gives_range Hprov ty lens codes root0 tnone out
           tblrange_tnone Hmodel).
Qed.


Print Assumptions mkCodeT_in_range.
Print Assumptions mkCodeT_in_range_at_awkward_arguments.
Print Assumptions tblrange_tset.
Print Assumptions tblrange_tset_mkCodeT.
Print Assumptions tblrange_tnone.
Print Assumptions provenance_gives_range.
Print Assumptions provenance_gives_range_at_tnone.
