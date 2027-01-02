(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of                  (pc-inflate           , P5 of every size,                         ): Requires and qualified paths of the U-sensitive modules point at their UB twins; the model definition files are Required with their U add-ons after them. *)
(** * R2.ZMatchChunk — one MATCH trip writes the first [c] bytes of the LZ77 copy (pc-inflate,           ; Z1's S2) *)

From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.Prog.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateFast.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateFastU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.ZlibSpec.zmodel.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZlibSpec.zmodel.InflateArmsU.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZSem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMore.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsA.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsC.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsD.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZArmsE.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZHist.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMatchFull.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMatchLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.R2.ZMatchSrc.
Import ListNotations.
Local Open Scope Z_scope.

(** Every byte the chunk reads is the copy's byte, whichever source [match_fc] picked. *)
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma chunk_src : forall iv w from cp k' ob',
  let o := is_offset (w_s w) in let p := ir_put (w_r w) in
  1 <= o < 2 ^ 32 -> 0 <= p < 2 ^ 64 -> 0 <= is_wnext (w_s w) < 2 ^ 32 -> 0 <= is_length (w_s w) ->
  match_fc iv (w_s w) p p = Some (from, cp) -> 0 <= k' < cp ->
  WrInv (ic_outbuf (w_c w)) ob' p k' (lzb w o) ->
  mc_read (is_window (w_s w)) ob' (from_add from (Z.to_nat k')) = lzb w o k'.
Proof.
  intros iv w from cp k' ob' o p Ho Hp Hn Hl Hfc Hk Hw. unfold match_fc in Hfc. cbv zeta in Hfc. fold o in Hfc.
  destruct (Z.ltb_spec p o) as [Lt|Ge]; cbv beta iota in Hfc.
  - rewrite ?(wrap32_id (o - p)) in Hfc by lia.
    destruct ((is_whave (w_s w) <? o - p) && (if iv_aux iv then negb (is_sane (w_s w) =? 0) else true));
      cbv beta iota in Hfc; [discriminate Hfc|].
    destruct (Z.ltb_spec (is_wnext (w_s w)) (o - p)) as [W|W]; cbv beta iota in Hfc.
    + rewrite ?(wrap32_id (o - p - is_wnext (w_s w))) in Hfc by lia. injection Hfc as <- <-.
      apply (src_win_b w o k' ob'); [lia | lia |].
      revert Hk. destruct (Z.ltb_spec (is_length (w_s w)) (o - p - is_wnext (w_s w))); lia.
    + injection Hfc as <- <-. apply (src_win_a w o k' ob'); [lia | lia |].
      revert Hk. destruct (Z.ltb_spec (is_length (w_s w)) (o - p)); lia.
  - injection Hfc as <- <-. apply src_out; [lia | lia | exact Hw].
Qed.

(** The chunk's output: the copy's first [c] bytes at [put], the rest unchanged. *)
Lemma chunk_wr : forall iv w from cp c,
  let o := is_offset (w_s w) in let p := ir_put (w_r w) in
  1 <= o < 2 ^ 32 -> 0 <= p < 2 ^ 64 -> 0 <= is_wnext (w_s w) < 2 ^ 32 -> 0 <= is_length (w_s w) ->
  match_fc iv (w_s w) p p = Some (from, cp) -> 0 <= c <= cp -> p + c <= arr_len (ic_outbuf (w_c w)) ->
  WrInv (ic_outbuf (w_c w))
        (fst (fst (mc_nat (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) p from))) p c (lzb w o).
Proof.
  intros iv w from cp c o p Ho Hp Hn Hl Hfc Hc Hlen.
  pose proof (mc_lz (Z.to_nat c) (is_window (w_s w)) (ic_outbuf (w_c w)) p (lzb w o) from 0 (ic_outbuf (w_c w)))
    as L.
  replace (p + 0) with p in L by lia. cbn [Z.to_nat from_add] in L. rewrite Z2Nat.id in L by lia.
  replace (0 + c) with c in L by lia. apply L; [lia | lia | lia | |].
  - split; [intros i Hi; lia | split; [intros j _; reflexivity | reflexivity]].
  - intros k' ob' Hk' Hw. apply (chunk_src iv w from cp k' ob'); try assumption. lia.
Qed.

End RtBudS.
