(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import InflateTabCopy.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Resource.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Fixed Require Import Spec.
Local Open Scope Z_scope.

(* The direct trace covers the enclosing TYPE arm. On the two checked
   images the callee has its own step proof and saves the return address. *)
Inductive path :=
  | arm (last mode : Z)
  | callee (segs : list Segment) (sp : Z) (ra : word) (shadow : Z -> Z).

Record layout := bind { state : Z; lenfix : Z; distfix : Z; route : path }.
Definition side L := match route L with arm _ _ => state L + 8 | callee _ sp _ _ => sp - 8 end.

Definition store m a w z := wbytes m (zw a) (Z_to_le_bytes w z).
Definition write L t m :=
  let p := state L in
  let addr := cpa (lenfix L) (distfix L) p in
  match route L with
  | arm last mode =>
      let m := store m (p + 12) 4 last in
      let m := store m (p + 120) 8 (addr (lengths t)) in
      let m := store m (p + 128) 8 (addr (distances t)) in
      let m := store m (p + 136) 8 (distance_bits t * 2 ^ 32 + length_bits t) in
      store m (p + 8) 4 mode
  | callee _ sp ra _ =>
      let m := store m (sp - 8) 8 (bv_unsigned ra) in
      let m := store m (p + 120) 8 (addr (lengths t)) in
      let m := store m (p + 136) 4 (length_bits t) in
      let m := store m (p + 128) 8 (addr (distances t)) in
      store m (p + 140) 4 (distance_bits t)
  end.

Definition mapped (lo hi : Z) : assertion.
Proof.
  refine {| support := fun x => lo <= bv_unsigned x < hi;
            holds := fun m => forall x, lo <= bv_unsigned x < hi -> m x <> None |}.
  intros m n E W x X. rewrite (E x X). exact (W x X).
Defined.

Definition clean (segs : list Segment) (a : Z) : assertion.
Proof.
  refine {| support := fun x => x = zw a;
            holds := fun m => cell segs m a 1 0 |}.
  intros m n E C. unfold cell in *. cbn [rdn] in *. now rewrite (E _ eq_refl).
Defined.
Definition watch L :=
  match route L with
  | arm _ _ => emp
  | callee segs _ _ shadow =>
      let byte_at := fun off => clean segs (shadow (state L + off)) in
      Resource.both (byte_at 120) (Resource.both (byte_at 128) (byte_at 136))
  end.

Definition payload L :=
  star (mapped (state L + 120) (state L + 144)) (mapped (side L) (side L + 8)).
Definition supply L := Resource.Build_resource (payload L) (watch L).
Definition fits L :=
  0 <= state L /\ state L + 144 <= 2 ^ 64 /\ 0 <= side L /\ side L + 8 <= 2 ^ 64.

Lemma outside m a w z x :
  0 <= a < 2 ^ 64 -> a + Z.of_nat w <= 2 ^ 64 ->
  ~ (a <= bv_unsigned x < a + Z.of_nat w) -> store m a w z x = m x.
Proof.
  intros A B D. unfold store.
  destruct (Z_lt_ge_dec (bv_unsigned x) a).
  - apply wbytes_below; rewrite ?length_Z_to_le_bytes, u_zw_small by lia; lia.
  - apply wbytes_above. rewrite length_Z_to_le_bytes, u_zw_small by lia. lia.
Qed.

Lemma footprint L t m :
  fits L -> modifies (support (payload L)) m (write L t m).
Proof.
  destruct L as [p lf df [last mode|segs sp ra shadow]];
    intros (P & Bound & Aux & Limit) x D;
    cbn [payload star support mapped state side route] in *;
    cbn [write state route];
    repeat (rewrite outside by (cbn; lia)); reflexivity.
Qed.
