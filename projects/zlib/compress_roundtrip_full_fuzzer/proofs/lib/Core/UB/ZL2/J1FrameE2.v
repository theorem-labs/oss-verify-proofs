(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of                 (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * ZL2.J1FrameE2 — J1's erratum 2: a flush point's leftover bits lie inside the partial flush's empty block
      (pc-inflate,           ;                         ). NEW. DRAFT r2 for the TL's ruling, not frozen.

    J1FrameE1.J1FlushPoint1 (erratum 1, mine) lets the leftover T be anything that SOME bits complete to an empty
    block: T may hold a whole empty block and then the start of the next block, data included, and IH4 is false
    there (ZL2/Z2IH4Probe.ih4_false_zo2: real zlib output for "A", Z_PARTIAL_FLUSH, "B"; its first 7 bytes give
    "AB", while J1FlushPoint1 enc 7 "A" holds).
    [J1FlushPoint2]: the bytes so far are B ++ T, where
    - B is m whole non-final blocks giving Xk, and decoding them leaves exactly T ([dec_nb], the remainder-returning
      walk; the deflate side's ZL2/D4cFold.dec_n word for word);
    - T is a prefix of [mark], the 10 bits of the non-final empty static block deflate writes at a partial flush
      (_tr_align: BFINAL 0, BTYPE 01, the static END_BLOCK code 0000000). A sync or full flush leaves T = [] (j = 0).
    [fp2_fp1]: every J1FlushPoint2 is a J1FlushPoint1, so a consumer of the old form keeps working. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Checksum
  Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.DeclIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1FrameE1.
Import ListNotations.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

(** m whole non-final blocks: the bits left and the output (D4cFold.dec_n's text). *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Fixpoint dec_nb (m : nat) (bits : list bool) (acc : list Z) : option (list bool * list Z) :=
  match m with
  | O => Some (bits, acc)
  | S m' =>
      match dec_blk bits acc with
      | Some (false, acc', rem) => dec_nb m' rem acc'
      | _ => None
      end
  end.

(** The partial flush's marker: a non-final static block with only END_BLOCK. *)
Definition mark : list bool := [false; true; false; false; false; false; false; false; false; false].

Definition J1FlushPoint2 (f : j1_fmt) (enc : list Z) (n : nat) (Xk : list Z) : Prop :=
  (j1_hlen f <= n)%nat
  /\ exists B T m,
       bytes_bits (firstn (n - j1_hlen f) (skipn (j1_hlen f) enc)) = B ++ T
       /\ dec_nb m (B ++ T) [] = Some (T, Xk)
       /\ (exists j, (j <= 10)%nat /\ T = firstn j mark).

Lemma mark_dec : forall acc, dec_blk mark acc = Some (false, acc, []).
Proof.
  intros acc. unfold dec_blk.
  assert (R1 : read_bits 1%nat mark = Some (0, skipn 1 mark)) by (vm_compute; reflexivity).
  rewrite R1. cbv beta iota.
  assert (R2 : read_bits 2%nat (skipn 1 mark) = Some (1, skipn 3 mark)) by (vm_compute; reflexivity).
  rewrite R2. cbv beta iota. change (Z.eqb 1 0) with false. change (Z.eqb 1 1) with true. cbv beta iota.
  assert (R3 : decode_symbols fixed_lit_lengths fixed_dist_lengths (skipn 3 mark) = Some ([LzEnd], []))
    by (vm_compute; reflexivity).
  rewrite R3. cbv beta iota. change (Z.eqb 0 1) with false.
  assert (R4 : resolve_lz [LzEnd] acc = Some acc) by reflexivity.
  rewrite R4. reflexivity.
Qed.

Lemma dec_nb_le : forall m bits acc T Xk, dec_nb m bits acc = Some (T, Xk) -> (m + length T <= length bits)%nat.
Proof.
  induction m as [|m IH]; intros bits acc T Xk H; cbn [dec_nb] in H.
  - injection H as <- _. lia.
  - destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate]. destruct fin; [discriminate|].
    pose proof (dec_blk_shorter _ _ _ _ _ Eb). specialize (IH r acc1 T Xk H). lia.
Qed.

(** dec_nb's walk is dec_until's, stopped at the remainder's length. *)
Lemma dec_nb_until : forall m bits acc T Xk, dec_nb m bits acc = Some (T, Xk) ->
  forall f, (m < f)%nat -> dec_until_fuel f (length T) bits acc = Some Xk.
Proof.
  induction m as [|m IH]; intros bits acc T Xk H f Hf; destruct f as [|f]; try lia.
  - cbn [dec_nb] in H. injection H as <- <-. cbn [dec_until_fuel]. rewrite Nat.eqb_refl. reflexivity.
  - cbn [dec_nb] in H. cbn [dec_until_fuel].
    destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate]. destruct fin; [discriminate|].
    assert (Hlt : (length r < length bits)%nat) by exact (dec_blk_shorter _ _ _ _ _ Eb).
    assert (HT : (length T <= length r)%nat).
    { clear -H. revert r acc1 H. induction m as [|m IHm]; intros r acc1 H; cbn [dec_nb] in H.
      - injection H as <- _. lia.
      - destruct (dec_blk r acc1) as [[[fin a2] r2]|] eqn:E2; [|discriminate]. destruct fin; [discriminate|].
        pose proof (dec_blk_shorter _ _ _ _ _ E2). specialize (IHm r2 a2 H). lia. }
    destruct (Nat.eqb_spec (length bits) (length T)) as [E | E]; [lia|].
    exact (IH r acc1 T Xk H f ltac:(lia)).
Qed.

Theorem fp2_fp1 : forall f enc n Xk, J1FlushPoint2 f enc n Xk -> J1FlushPoint1 f enc n Xk.
Proof.
  intros f enc n Xk (Hn & B & T & m & Hb & Hd & j & Hj & ET).
  split; [exact Hn|]. exists B, T. split; [exact Hb|].
  split; [unfold dec_until; exact (dec_nb_until m (B ++ T) [] T Xk Hd (S (length (B ++ T)))
                                      ltac:(pose proof (dec_nb_le _ _ _ _ _ Hd); lia))|].
  destruct (Nat.eq_dec j 0) as [E0 | E0]; [left; subst j; exact ET|].
  right. exists (skipn j mark), []. rewrite ET, firstn_skipn. exact (mark_dec Xk).
Qed.

End RtBudS.
