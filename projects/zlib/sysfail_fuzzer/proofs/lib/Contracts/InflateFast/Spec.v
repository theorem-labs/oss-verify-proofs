(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Generalize the cell and array rules of InflA_LenF. *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.J6S Require FastResult.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
Local Open Scope Z_scope.

Definition framed (ranges : franges) :=
  Footprint.preserves (fun x => in_franges ranges (bv_unsigned x)).

Lemma link {extra segs scalar message writes m c r zp i p n w} :
  FastResult.post extra agree_out segs scalar message writes m c r zp i p n w ->
  FastResult.post extra framed segs scalar message writes m c r zp i p n w.
Proof.
  intros (Regs & Input & Totals & Len & Bytes & Out & Z0 & Z8 & Z24 & Z32 & State & Msg & Same & Rest).
  do 12 (split; [assumption|]). split; [apply Footprint.lift; exact Same | exact Rest].
Qed.

Lemma outside {ranges m n} : framed ranges m n -> agree_out ranges m n.
Proof. exact (Footprint.outside _ _ _). Qed.

Section Caller.
Variable segs : list Segment.
Context {sp size P0 ON ZP S : Z} {m n : heap}.
Variable top : Z.
Hypothesis Frame : framed (FastResult.stores sp size P0 ON ZP S) m n.
Hypothesis EndStack : sp + size = top.

Lemma keep_cell : forall a (w : nat) x,
  cell segs m a w x -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 ->
  (a + Z.of_nat w <= sp \/ top <= a) ->
  (a + Z.of_nat w <= P0 \/ P0 + ON <= a) ->
  (a + Z.of_nat w <= ZP \/ ZP + 12 <= a) ->
  (a + Z.of_nat w <= ZP + 24 \/ ZP + 36 <= a) ->
  (a + Z.of_nat w <= ZP + 48 \/ ZP + 56 <= a) ->
  (a + Z.of_nat w <= S + 8 \/ S + 12 <= a) ->
  (a + Z.of_nat w <= S + 96 \/ S + 108 <= a) -> cell segs n a w x.
Proof.
  intros a w x Hc Ha Hw D1 D2 D3 D4 D5 D6 D7.
  apply (cell_agree_out segs _ m n a w x (outside Frame)); [|exact Ha|exact Hw|exact Hc].
  intros y Hy. unfold FastResult.stores. cbn [in_franges]. lia.
Qed.

Lemma keep_array : forall P st (w : nat) count f,
  cells segs m P st w count f -> Z.of_nat w <= st -> 0 <= P -> P + st * count <= 2 ^ 64 ->
  (P + st * count <= sp \/ top <= P) ->
  (P + st * count <= P0 \/ P0 + ON <= P) ->
  (P + st * count <= ZP \/ ZP + 56 <= P) ->
  (P + st * count <= S + 8 \/ S + 108 <= P) -> cells segs n P st w count f.
Proof.
  intros P st w count f Hc Hwst HP HPn D1 D2 D3 D4.
  apply (cells_agree_out segs _ m n P st w count f (outside Frame)); [|exact Hwst|exact HP|exact HPn|exact Hc].
  intros y Hy. unfold FastResult.stores. cbn [in_franges]. lia.
Qed.
End Caller.
