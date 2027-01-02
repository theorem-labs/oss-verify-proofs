(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of                 (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * ZL2.J1FrameE1 — erratum 1 to the frozen ZL2/J1Frame.v (                                ) (pc-inflate,
                ; finding by g-residue       , g-residue/d6/ovl/d4cp/ZL2/D4cJ1Fals.v). DRAFT r1, not frozen.

    The frozen file is not edited. This file replaces ONE conjunct of [J1FlushPoint] and nothing else:
    - FROZEN:   [dec_nonfinal B [] = Some Xk]: the blocks of B, decoded with B ALONE;
    - ERRATUM:  [dec_until (length T) (B ++ T) [] = Some Xk]: the same blocks, decoded IN PLACE, inside B ++ T,
                stopping where T starts.
    Why: the declarative decoder aligns a stored block to the end of the list it is given ([align_byte] drops
    [length mod 8] bits). B ++ T is whole bytes, so in place a stored block aligns to the byte; B alone is not whole
    bytes after a partial flush (T is the head of _tr_align's empty fixed block), so B alone reads a stored block's
    LEN / NLEN off by T's length mod 8. A partial flush after a sync or full flush (or level 0) is reachable, and
    there the frozen clause is FALSE ([D4cJ1Fals.j1_flushpoint_false], Closed).
    With T = [] the two conjuncts are the same ([dec_until_nil] below), so sync and full flush points read as before.

    PARAMETER ORDER AND POSITIONS ARE THE FROZEN ONES: [J1FlushPoint1 f enc n Xk], [J1FlushPoints1 f enc X pts]; the
    binders [B T] and the three conjuncts keep their places, only the second conjunct's text changes. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Checksum
  Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1Frame.
Import ListNotations.
Local Open Scope Z_scope.

(** Decode whole non-final blocks from [bits] until exactly [k] bits are left. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Fixpoint dec_until_fuel (fuel k : nat) (bits : list bool) (acc : list Z) : option (list Z) :=
  match fuel with
  | O => None
  | S f =>
      if Nat.eqb (length bits) k then Some acc
      else match dec_blk bits acc with
           | Some (false, acc', rem) => dec_until_fuel f k rem acc'
           | _ => None
           end
  end.

Definition dec_until (k : nat) (bits : list bool) (acc : list Z) : option (list Z) :=
  dec_until_fuel (S (length bits)) k bits acc.

Definition J1FlushPoint1 (f : j1_fmt) (enc : list Z) (n : nat) (Xk : list Z) : Prop :=
  (j1_hlen f <= n)%nat
  /\ exists B T,
       bytes_bits (firstn (n - j1_hlen f) (skipn (j1_hlen f) enc)) = B ++ T
       /\ dec_until (length T) (B ++ T) [] = Some Xk
       /\ (T = [] \/ exists E rem, dec_blk (T ++ E) Xk = Some (false, Xk, rem)).

Definition J1FlushPoints1 (f : j1_fmt) (enc X : list Z) (pts : list (nat * nat)) : Prop :=
  Forall (fun p => J1FlushPoint1 f enc (snd p) (firstn (fst p) X)) pts.

(** ** With nothing after the blocks, the erratum's conjunct is the frozen one *)

Lemma dec_until_fuel_nil : forall fuel bits acc,
  dec_until_fuel fuel 0 bits acc = dec_nonfinal_fuel fuel bits acc.
Proof.
  induction fuel as [|f IH]; intros bits acc; [reflexivity|]. cbn [dec_until_fuel dec_nonfinal_fuel].
  destruct bits as [|b bits]; [reflexivity|]. cbn [length Nat.eqb].
  destruct (dec_blk (b :: bits) acc) as [[[[|] acc'] rem]|]; [reflexivity | apply IH | reflexivity].
Qed.

Lemma dec_until_nil : forall bits acc, dec_until 0 bits acc = dec_nonfinal bits acc.
Proof. intros bits acc. unfold dec_until, dec_nonfinal. apply dec_until_fuel_nil. Qed.

End RtBudS.
