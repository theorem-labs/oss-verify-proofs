(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D6Blk —        D6, part 3: J1's block checker split into its header half (D6) and its symbol half (D2).

    OWNER: g-residue (          ;          , D6 off mmap-port's list). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    J1's [blk_ok_b W bits] (ZL2/J1Frame, frozen 7edc0ed7, l.99-124) asks two things of one block: a dynamic block's
    header passes [dyn_hdr_zlib_ok_b] (D6), and every back-reference is at most W back (D2). [blk_ok_b_split] says it
    is exactly the conjunction of [blk_hdr_ok_b] (the first) and [blk_syms_ok_b W] (the second, J1's own text with
    the [dyn_hdr_zlib_ok_b] conjunct taken out), so each piece can be supplied per block by its owner.
    [blk_hdr_ok_nondyn]: a stored or fixed block's header half holds as soon as its 3 header bits are written. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.ZBitsOut
  Core.Spec.PngModel.BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.J1Frame.
Import ListNotations.

Local Open Scope Z_scope.

(** The header half: a dynamic block's code-set check; nothing more for the other block types. *)
Definition blk_hdr_ok_b (bits : list bool) : bool :=
  match read_bits 1%nat bits with
  | None => false
  | Some (_, r1) =>
      match read_bits 2%nat r1 with
      | None => false
      | Some (btype, r2) => if Z.eqb btype 2 then J1Frame.dyn_hdr_zlib_ok_b r2 else true
      end
  end.

(** The symbol half: J1's [blk_ok_b] without the [dyn_hdr_zlib_ok_b] conjunct. *)
Definition blk_syms_ok_b (W : Z) (bits : list bool) : bool :=
  match read_bits 1%nat bits with
  | None => false
  | Some (_, r1) =>
      match read_bits 2%nat r1 with
      | None => false
      | Some (btype, r2) =>
          if Z.eqb btype 0 then true
          else if Z.eqb btype 1 then
            match decode_symbols fixed_lit_lengths fixed_dist_lengths r2 with
            | None => false
            | Some (syms, _) => J1Frame.syms_within_b W syms
            end
          else if Z.eqb btype 2 then
            match decode_dynamic_tables r2 with
            | None => false
            | Some (lit, dst, r3) =>
                match decode_symbols lit dst r3 with
                | None => false
                | Some (syms, _) => J1Frame.syms_within_b W syms
                end
            end
          else false
      end
  end.

(* The checkers' bodies never need unfolding here; sealing them keeps every conversion below small (an unsealed
   [reflexivity] on these goals ran past a 600 s cap, build d6a-b1). *)
Local Opaque J1Frame.dyn_hdr_zlib_ok_b J1Frame.syms_within_b decode_symbols decode_dynamic_tables.

Lemma blk_ok_b_split : forall W bits,
  J1Frame.blk_ok_b W bits = blk_hdr_ok_b bits && blk_syms_ok_b W bits.
Proof.
  intros W bits. unfold J1Frame.blk_ok_b, blk_hdr_ok_b, blk_syms_ok_b.
  destruct (read_bits 1%nat bits) as [[b0 r1]|]; [|reflexivity].
  destruct (read_bits 2%nat r1) as [[bt r2]|]; [|reflexivity].
  destruct (Z.eqb_spec bt 0) as [E0|N0].
  { assert (F : Z.eqb bt 2 = false) by (apply Z.eqb_neq; lia).
    rewrite F. cbv beta iota. reflexivity. }
  destruct (Z.eqb_spec bt 1) as [E1|N1].
  { assert (F : Z.eqb bt 2 = false) by (apply Z.eqb_neq; lia).
    rewrite F. cbv beta iota. rewrite andb_true_l. reflexivity. }
  destruct (Z.eqb_spec bt 2) as [E2|N2].
  { cbv beta iota. reflexivity. }
  cbv beta iota. reflexivity.
Qed.

(** J1's block check from the two halves. *)
Lemma blk_ok_b_of_halves : forall W bits,
  blk_hdr_ok_b bits = true -> blk_syms_ok_b W bits = true -> J1Frame.blk_ok_b W bits = true.
Proof. intros W bits H1 H2. rewrite blk_ok_b_split, H1, H2. reflexivity. Qed.

(** A stored (btype 0) or fixed (btype 1) block: the header half holds once its 3 header bits are written. *)
Lemma blk_hdr_ok_nondyn : forall last btype rest,
  (last = 0 \/ last = 1) -> (btype = 0 \/ btype = 1) ->
  blk_hdr_ok_b (zwrite 3 (Z.shiftl btype 1 + last) ++ rest) = true.
Proof.
  intros last btype rest Hl Hb. unfold blk_hdr_ok_b.
  destruct Hl as [-> | ->]; destruct Hb as [-> | ->].
  - change (zwrite 3 (Z.shiftl 0 1 + 0)) with [false; false; false].
    change (read_bits 1%nat ([false; false; false] ++ rest)) with (Some (0, [false; false] ++ rest)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([false; false] ++ rest)) with (Some (0, rest)).
    reflexivity.
  - change (zwrite 3 (Z.shiftl 1 1 + 0)) with [false; true; false].
    change (read_bits 1%nat ([false; true; false] ++ rest)) with (Some (0, [true; false] ++ rest)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([true; false] ++ rest)) with (Some (1, rest)).
    reflexivity.
  - change (zwrite 3 (Z.shiftl 0 1 + 1)) with [true; false; false].
    change (read_bits 1%nat ([true; false; false] ++ rest)) with (Some (1, [false; false] ++ rest)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([false; false] ++ rest)) with (Some (0, rest)).
    reflexivity.
  - change (zwrite 3 (Z.shiftl 1 1 + 1)) with [true; true; false].
    change (read_bits 1%nat ([true; true; false] ++ rest)) with (Some (1, [true; false] ++ rest)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([true; false] ++ rest)) with (Some (1, rest)).
    reflexivity.
Qed.

(** A dynamic block (btype 2): the header half is J1's code-set check on the bits after the 3 header bits. *)
Lemma blk_hdr_ok_dyn : forall last rest,
  (last = 0 \/ last = 1) ->
  blk_hdr_ok_b (zwrite 3 (Z.shiftl 2 1 + last) ++ rest) = J1Frame.dyn_hdr_zlib_ok_b rest.
Proof.
  intros last rest Hl. unfold blk_hdr_ok_b.
  destruct Hl as [-> | ->].
  - change (zwrite 3 (Z.shiftl 2 1 + 0)) with [false; false; true].
    change (read_bits 1%nat ([false; false; true] ++ rest)) with (Some (0, [false; true] ++ rest)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([false; true] ++ rest)) with (Some (2, rest)).
    reflexivity.
  - change (zwrite 3 (Z.shiftl 2 1 + 1)) with [true; false; true].
    change (read_bits 1%nat ([true; false; true] ++ rest)) with (Some (1, [false; true] ++ rest)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([false; true] ++ rest)) with (Some (2, rest)).
    reflexivity.
Qed.
