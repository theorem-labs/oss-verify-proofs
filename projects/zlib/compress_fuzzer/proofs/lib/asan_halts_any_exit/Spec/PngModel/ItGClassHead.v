(* SPDX-License-Identifier: MIT *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec.PngModel Require Import
  Base Bits Huff.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.
Local Open Scope Z_scope.

(* zr_ptr_children, as B3B5Stmts.v uses it. *)
Definition zr_ptr_children (T : ztbl) (root : Z) (lens : list nat)
           (ent : nat -> Code) (i op val : Z) : Prop :=
  forall j, 0 <= j < 2 ^ op ->
    exists sym cw, code_for lens 15%nat sym = Some cw
      /\ root < Z.of_nat (length cw) <= root + op
      /\ T (val + j) = ent sym
      /\ c_bits (ent sym) = Z.of_nat (length cw) - root
      /\ firstn (length cw)
           (write_bits (Z.to_nat root) i ++ write_bits (Z.to_nat op) j)
         = cw.

(** THE HEAD.  Every root cell of a PreGo build's output table is a
    fill-written leaf, a fill-written sub-table pointer, or the single
    max==1 fix-up marker at cell 1. *)
Definition zr_fill_class (T : ztbl) (root : Z) (lens : list nat)
           (ent : nat -> Code) : Prop :=
  forall i, 0 <= i < 2 ^ root ->
    (exists sym cw, code_for lens 15%nat sym = Some cw
       /\ Z.of_nat (length cw) <= root
       /\ T i = ent sym
       /\ c_bits (ent sym) = Z.of_nat (length cw)
       /\ firstn (length cw) (write_bits (Z.to_nat root) i) = cw)
    \/ (c_bits (T i) = root
        /\ 1 <= c_op (T i) <= 15 - root
        /\ 2 ^ root <= c_val (T i)
        /\ zr_ptr_children T root lens ent i (c_op (T i)) (c_val (T i)))
    \/ (T i = mkCodeT 64 1 0 /\ root = 1 /\ i = 1).

