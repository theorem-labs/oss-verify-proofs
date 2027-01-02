(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D4bCb —        D4b: the symbols a Huffman block decodes to are its tokens, and its symbol half is their
    window check.

    OWNER: mmap-port (          ). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    CbFold.compress_block_decodes leaves the decoded symbol list existential; [compress_block_syms] names it:
    [map tok_to_lz toks ++ [LzEnd]] (EmitSym.emit_decode_seq, through compress_block_emits), for every delta the
    block's stream equation admits.  [syms_within_toks]: tokens no farther back than [md] pass J1's window check at
    any [W >= md].  [static_arm_syms]: a static block's symbol half is exactly that check (G3Static's arm, the symbol
    half only). *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Chunk Core.Spec.PngModel.Bits Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.BwStream
  Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Trees Core.Spec.PngModel.CbEmit
  Core.Spec.PngModel.CbFold Core.Spec.PngModel.EmitSym Core.Spec.PngModel.TokLzBridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.G3Static Core.ZRTreeState.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.ZL2.D6Blk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.J1Frame.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** compress_block_decodes with its symbol list named. *)
Theorem compress_block_syms : forall sym symnext lt dt ll dl nl nd b toks,
  tree_codes_upto lt ll nl -> tree_codes_upto dt dl nd ->
  (256 < nl)%nat -> bw_wf b ->
  BufToks sym 0 symnext toks ->
  Forall (tok_ok ll dl nl nd) toks ->
  (exists cw, code_for ll 15%nat 256%nat = Some cw) ->
  ValidLengths ll 15%nat -> ValidLengths dl 15%nat ->
  forall delta,
    bw_stream (compress_block sym symnext lt dt b) = bw_stream b ++ delta ->
    forall suffix,
      decode_symbols ll dl (delta ++ suffix) = Some (map tok_to_lz toks ++ [LzEnd], suffix).
Proof.
  intros sym symnext lt dt ll dl nl nd b toks Hlt Hdt Hnl Hwf Hbuf Hok Heob HVl HVd delta Hs suffix.
  destruct (compress_block_emits sym symnext lt dt ll dl nl nd b toks Hlt Hdt Hnl Hwf Hbuf Hok Heob)
    as (bss & bend & Hs' & Hf2 & Hend & _).
  rewrite Hs' in Hs. apply app_inv_head in Hs. subst delta.
  rewrite <- app_assoc.
  exact (emit_decode_seq ll dl (map tok_to_lz toks) bss bend suffix HVl HVd Hf2 (tok_to_lz_not_end toks) Hend).
Qed.

(** Tokens no farther back than [md] pass J1's window check at any [W >= md]. *)
Lemma syms_within_toks : forall W md toks,
  md <= W -> 0 <= W -> Forall (WinOkTok md) toks ->
  J1Frame.syms_within_b W (map tok_to_lz toks ++ [LzEnd]) = true.
Proof.
  intros W md toks HW H0 H. unfold J1Frame.syms_within_b. apply forallb_forall. intros s Hin.
  apply in_app_or in Hin. destruct Hin as [Hin | Hin].
  - apply in_map_iff in Hin. destruct Hin as (t & <- & Ht).
    pose proof (proj1 (Forall_forall _ _) H t Ht) as Hw.
    destruct t as [b | len dist]; cbn [tok_to_lz]; cbv beta iota; [reflexivity|].
    cbn [WinOkTok] in Hw. apply Z.leb_le. lia.
  - destruct Hin as [<- | []]. reflexivity.
Qed.

(** G3Static's arm, the symbol half: for every delta of the static block's stream equation, the symbol half is the
    tokens' window check. *)
Theorem static_arm_syms : forall sym symnext toks b last,
  bw_wf b ->
  last = 0 \/ last = 1 ->
  BufToks sym 0 symnext toks ->
  cEnc toks ->
  forall delta,
    bw_stream (compress_block sym symnext static_ltree static_dtree
                 (bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 b))
      = bw_stream b ++ delta ->
    forall W suffix,
      blk_syms_ok_b W (delta ++ suffix) = J1Frame.syms_within_b W (map tok_to_lz toks ++ [LzEnd]).
Proof.
  intros sym symnext toks b last Hwf Hl Hbuf Henc delta Hs W suffix.
  destruct (bw_send_bits_stream (Z.shiftl STATIC_TREES 1 + last) 3 b Hwf
              ltac:(unfold Buf_size; lia)
              ltac:(destruct Hl as [El | El]; rewrite El; vm_compute; (split; [discriminate | reflexivity])))
    as [S0 W0].
  set (b0 := bw_send_bits (Z.shiftl STATIC_TREES 1 + last) 3 b) in *.
  destruct (compress_block_emits sym symnext static_ltree static_dtree
              fixed_lit_lengths fixed_dist_lengths 288 30 b0 toks
              static_ltree_codes static_dtree_codes ltac:(lia) W0 Hbuf
              (cEnc_tok_ok_static toks Henc)
              ltac:(apply lit_coded; lia))
    as (bss & bend & Hs' & Hf2 & Hend & _).
  rewrite Hs', S0, <- !app_assoc in Hs. apply app_inv_head in Hs. subst delta.
  assert (Hdec : decode_symbols fixed_lit_lengths fixed_dist_lengths ((concat bss ++ bend) ++ suffix)
                 = Some (map tok_to_lz toks ++ [LzEnd], suffix)).
  { rewrite <- app_assoc.
    exact (emit_decode_seq _ _ (map tok_to_lz toks) bss bend suffix fixed_lit_valid fixed_dist_valid Hf2
             (tok_to_lz_not_end toks) Hend). }
  rewrite <- !app_assoc. rewrite <- !app_assoc in Hdec.
  destruct Hl as [-> | ->]; unfold blk_syms_ok_b.
  - change (zwrite 3 (Z.shiftl STATIC_TREES 1 + 0)) with [false; true; false].
    change (read_bits 1%nat ([false; true; false] ++ ?r)) with (Some (0, [true; false] ++ r)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([true; false] ++ ?r)) with (Some (1, r)).
    cbv beta iota zeta.
    cbn [Z.eqb].
    rewrite Hdec. reflexivity.
  - change (zwrite 3 (Z.shiftl STATIC_TREES 1 + 1)) with [true; true; false].
    change (read_bits 1%nat ([true; true; false] ++ ?r)) with (Some (1, [true; false] ++ r)).
    cbv beta iota zeta.
    change (read_bits 2%nat ([true; false] ++ ?r)) with (Some (1, r)).
    cbv beta iota zeta.
    cbn [Z.eqb].
    rewrite Hdec. reflexivity.
Qed.
