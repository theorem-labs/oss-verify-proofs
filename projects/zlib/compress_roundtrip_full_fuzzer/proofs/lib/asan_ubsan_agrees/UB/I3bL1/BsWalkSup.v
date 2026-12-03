(* UB twin of                   (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.BsWalkSup — the block walk's small facts (              ,           ;        I3b link 1).

    [typedo_off]: a TYPEDO step keeps the offset. [blk_ok_fixed] / [blk_ok_dyn]: J1's per-block check gives
    syms_within_b at the block's decoded symbols, read off blk_ok_b's own parse. *)

From Stdlib Require Import ZArith List Lia Bool.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Bits.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  ZBitsIn.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Huff.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  DeflateSpec.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.InflateFast.
Require Import
  OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.Spec.PngModel.Inflate.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.ZL2.I3bRtW.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtEntry.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.I3bL1.RtOff.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma typedo_off : forall c q q', inf_TYPEDO c q = InfCont q' ->
  u_offset (s_cur (q_st q')) = u_offset (s_cur (q_st q)).
Proof.
  intros c q q' H. revert H. unfold inf_TYPEDO. cbv zeta.
  dsplit; intro H; try discriminate H; injection H as <-; reflexivity.
Qed.

Lemma blk_ok_fixed : forall W bits bf r1 bt r2 syms r,
  blk_ok_b W bits = true -> read_bits 1 bits = Some (bf, r1) -> read_bits 2 r1 = Some (bt, r2) -> bt = 1 ->
  decode_symbols fixed_lit_lengths fixed_dist_lengths r2 = Some (syms, r) -> syms_within_b W syms = true.
Proof.
  (* rewrite by HD BEFORE any reduction: a reduction of H's matches makes the kernel whnf the decode at the
     concrete fixed lengths (code tables in unary arithmetic), which does not finish in 300 s *)
  intros W bits bf r1 bt r2 syms r H E1 E2 Ebt HD.
  unfold blk_ok_b in H. rewrite E1, E2 in H. subst bt. rewrite HD in H.
  exact H.
Qed.

Lemma blk_ok_dyn : forall W bits bf r1 bt r2 lit dst r3 syms r,
  blk_ok_b W bits = true -> read_bits 1 bits = Some (bf, r1) -> read_bits 2 r1 = Some (bt, r2) -> bt = 2 ->
  decode_dynamic_tables r2 = Some (lit, dst, r3) -> decode_symbols lit dst r3 = Some (syms, r) ->
  syms_within_b W syms = true.
Proof.
  intros W bits bf r1 bt r2 lit dst r3 syms r H E1 E2 Ebt HDD HD.
  unfold blk_ok_b in H. rewrite E1, E2 in H. subst bt.
  change (Z.eqb 2 0) with false in H. change (Z.eqb 2 1) with false in H. change (Z.eqb 2 2) with true in H.
  cbv beta iota in H.
  apply andb_prop in H. destruct H as (_ & H).
  rewrite HDD, HD in H. exact H.
Qed.

End RtBudS.
