(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(** * ZL2.D6Hdr —        D6, part 1: the dynamic header deflate writes passes J1's code-set check.

    OWNER: g-residue (          ;          , D6 off mmap-port's list). NEW.

    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT.

    J1 (ZL2/J1Frame, frozen 7edc0ed7) checks every dynamic block's header with [dyn_hdr_zlib_ok_b]: HLIT <= 29,
    HDIST <= 29 and the three code sets complete (Kraft sum exactly 2^7 / 2^15 / 2^15 over the lists the header
    parses). [dynamic_header_roundtrip_j1] is q5-emitter's ZRStrictHdr.dynamic_header_roundtrip_strict with that
    boolean in place of [decode_dynamic_tables_strict]: the same parse of the bits [send_all_trees] writes (header
    fields, the scattered code-length vector, one read_lengths across both trees, the split at nlit), with the three
    builder-accept premises replaced by the Kraft equalities. [dynamic_header_j1] is the same at
    ZRStrictHdr.dynamic_header_decode_strict's emitter-state premises. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.Trees Core.Spec.PngModel.DeflateSpec
  Core.Spec.PngModel.ZBitsOut Core.Spec.PngModel.ZBitsBridge Core.Spec.PngModel.BwStream.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.HuffGenCodes
  Core.Spec.PngModel.ClStream Core.Spec.PngModel.SendItems Core.Spec.PngModel.SendGo Core.Spec.PngModel.SendGoLens
  Core.Spec.PngModel.SendGoWf Core.Spec.PngModel.SendTreeRT.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.LdDynSeam
  Core.Spec.PngModel.LdDynSplit Core.Spec.PngModel.LdDynHdr Core.Spec.PngModel.LdDynCl Core.Spec.PngModel.LdDynEmit
  Core.Spec.PngModel.LdDynRT Core.Spec.PngModel.LdDynV.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.J1Frame.
Import ListNotations.
Unset Lia Cache.
Unset Nia Cache.
Unset Nra Cache.

Local Open Scope Z_scope.

(** Same seal as LdDynRT / ZRStrictHdr: [cbn] must not unfold the bit primitives. *)
Local Opaque write_bits read_bits read_3bit_vals scatter_cl read_lengths.

(** ** The round trip, J1's check *)

Theorem dynamic_header_roundtrip_j1 :
  forall lcodes dcodes blcodes bl cl tL tD bitsL bitsD rest,
  0 <= lcodes - 257 < 32 -> 0 <= dcodes - 1 < 32 -> 0 <= blcodes - 4 < 16 ->
  0 <= blcodes <= 19 ->
  cl = scatter_cl (sat_vals (Z.to_nat BL_CODES + 1) 0 blcodes bl) ->
  ValidLengths cl 7%nat ->
  (forall r, 0 <= r < blcodes -> 0 <= t_len bl (bl_order r) < 8) ->
  cl_bits cl (send_tree_items tL (lcodes - 1)) = Some bitsL ->
  cl_bits cl (send_tree_items tD (dcodes - 1)) = Some bitsD ->
  CLWf [] (send_tree_items tL (lcodes - 1)) ->
  CLWf [] (send_tree_items tD (dcodes - 1)) ->
  cl_lens (send_tree_items tL (lcodes - 1)) = tree_lens tL (lcodes - 1) ->
  cl_lens (send_tree_items tD (dcodes - 1)) = tree_lens tD (dcodes - 1) ->
  (* the three code sets are complete *)
  (kraft_sum cl 7 = 2 ^ 7)%nat ->
  (kraft_sum (tree_lens tL (lcodes - 1)) 15 = 2 ^ 15)%nat ->
  (kraft_sum (tree_lens tD (dcodes - 1)) 15 = 2 ^ 15)%nat ->
  lcodes <= 286 ->
  dcodes <= 30 ->
  J1Frame.dyn_hdr_zlib_ok_b
    (hdr_bits lcodes dcodes blcodes
       ++ sat_bits (Z.to_nat BL_CODES + 1) 0 blcodes bl
       ++ bitsL ++ bitsD ++ rest)
  = true.
Proof.
  intros lcodes dcodes blcodes bl cl tL tD bitsL bitsD rest
         Hl Hd Hc Hbc Hcl HV7 HBL8 HbL HbD HwL HwD HlensL HlensD
         HK7 HKL HKD Hlc286 Hdc30.
  destruct (header_decode lcodes dcodes blcodes
              (sat_bits (Z.to_nat BL_CODES + 1) 0 blcodes bl
                 ++ bitsL ++ bitsD ++ rest) Hl Hd Hc) as [H1 [H2 H3]].
  unfold J1Frame.dyn_hdr_zlib_ok_b.
  rewrite H1. cbn [fst snd]. rewrite H2. cbn [fst snd]. rewrite H3.
  cbn [fst snd].
  (* the code-length vector *)
  assert (Hncl : (Z.to_nat (blcodes - 4) + 4)%nat
                 = length (sat_vals (Z.to_nat BL_CODES + 1) 0 blcodes bl)).
  { assert (Hb : 0 <= blcodes - 0 <= Z.of_nat (Z.to_nat BL_CODES + 1))
      by (unfold BL_CODES; cbn [Z.to_nat]; lia).
    pose proof (sat_vals_length (Z.to_nat BL_CODES + 1) 0 blcodes bl Hb) as HL.
    lia. }
  unfold read_cl_lengths.
  rewrite Hncl.
  rewrite (read_3bit_vals_sat (Z.to_nat BL_CODES + 1) 0 blcodes bl
             (bitsL ++ bitsD ++ rest))
    by (exact HBL8).
  cbn [fst snd].
  rewrite <- Hcl.
  (* one read_lengths across BOTH trees *)
  assert (Hnl : (Z.to_nat (lcodes - 257) + 257)%nat
                = length (cl_lens (send_tree_items tL (lcodes - 1))))
    by (rewrite HlensL, tree_lens_length; lia).
  assert (Hnd : (Z.to_nat (dcodes - 1) + 1)%nat
                = length (cl_lens (send_tree_items tD (dcodes - 1))))
    by (rewrite HlensD, tree_lens_length; lia).
  rewrite Hnl, Hnd.
  rewrite (read_lengths_spans_two_trees cl
             (send_tree_items tL (lcodes - 1)) (send_tree_items tD (dcodes - 1))
             bitsL bitsD rest HV7 HwL HwD HbL HbD).
  cbn [fst snd].
  (* split the concatenated vector back at nlit *)
  rewrite <- Hnl.
  rewrite HlensL, HlensD.
  assert (Hsplit : (Z.to_nat (lcodes - 257) + 257)%nat
                   = length (tree_lens tL (lcodes - 1)))
    by (rewrite tree_lens_length; lia).
  rewrite Hsplit, firstn_app_exact, skipn_app_exact.
  (* J1's five checks *)
  assert (E1 : Z.leb (lcodes - 257) 29 = true) by (apply Z.leb_le; lia).
  assert (E2 : Z.leb (dcodes - 1) 29 = true) by (apply Z.leb_le; lia).
  rewrite E1, E2, HK7, HKL, HKD, !Nat.eqb_refl.
  reflexivity.
Qed.

(** ** The wire wrapper (mirror of ZRStrictHdr.dynamic_header_decode_strict, at the emitter state) *)

Theorem dynamic_header_j1 :
  forall lcodes dcodes blcodes s blt maxcbl blc cl bitsL bitsD blockbits,
  0 <= lcodes - 257 < 32 -> 0 <= dcodes - 1 < 32 -> 0 <= blcodes - 4 < 16 ->
  0 <= blcodes <= 19 ->
  ts_trees s TK_BL = gen_codes blt maxcbl blc ->
  length cl = 19%nat ->
  LensOf blt cl -> BlcOf blc cl -> ValidLengths cl 7%nat ->
  AbsentBeyond cl maxcbl -> -1 <= maxcbl <= 288 ->
  (forall r, 0 <= r < blcodes ->
   0 <= t_len (ts_trees s TK_BL) (bl_order r) < 8) ->
  (forall j, 0 <= j <= 18 -> 0 <= t_len blt (bl_order j)) ->
  (forall j, blcodes <= j <= 18 -> t_len blt (bl_order j) = 0) ->
  0 <= lcodes - 1 <= 285 ->
  (forall i, 0 <= i <= lcodes - 1 -> 0 <= t_len (ts_trees s TK_L) i <= 15) ->
  0 <= dcodes - 1 <= 285 ->
  (forall i, 0 <= i <= dcodes - 1 -> 0 <= t_len (ts_trees s TK_D) i <= 15) ->
  cl_bits cl (send_tree_items (ts_trees s TK_L) (lcodes - 1)) = Some bitsL ->
  cl_bits cl (send_tree_items (ts_trees s TK_D) (dcodes - 1)) = Some bitsD ->
  (forall i, 0 <= t_len (ts_trees s TK_L) i) ->
  t_len (ts_trees s TK_L) (lcodes - 1 + 1) = 65535 ->
  (forall i, 0 <= t_len (ts_trees s TK_D) i) ->
  t_len (ts_trees s TK_D) (dcodes - 1 + 1) = 65535 ->
  (kraft_sum cl 7 = 2 ^ 7)%nat ->
  (kraft_sum (tree_lens (ts_trees s TK_L) (lcodes - 1)) 15 = 2 ^ 15)%nat ->
  (kraft_sum (tree_lens (ts_trees s TK_D) (dcodes - 1)) 15 = 2 ^ 15)%nat ->
  lcodes <= 286 ->
  dcodes <= 30 ->
  J1Frame.dyn_hdr_zlib_ok_b
    (hdr_bits lcodes dcodes blcodes
       ++ sat_bits (Z.to_nat BL_CODES + 1) 0 blcodes (ts_trees s TK_BL)
       ++ bitsL ++ bitsD ++ blockbits)
  = true.
Proof.
  intros lcodes dcodes blcodes s blt maxcbl blc cl bitsL bitsD blockbits
         Hl Hd Hc Hbc Hbl Hcllen Hlens Hblc HV7 Hab Hmcbl
         HBL8 Hnn0 Htail HLmc HL15 HDmc HD15 HbL HbD
         HLnn HLg HDnn HDg
         HK7 HKL HKD Hlc286 Hdc30.
  assert (Hcl : cl = scatter_cl (sat_vals (Z.to_nat BL_CODES + 1) 0 blcodes
                                   (ts_trees s TK_BL))).
  { rewrite Hbl.
    exact (cl_is_the_scattered_vector blt maxcbl blc cl blcodes
             Hbc Hcllen Hlens Hnn0 Htail). }
  exact (dynamic_header_roundtrip_j1 lcodes dcodes blcodes
           (ts_trees s TK_BL) cl
           (ts_trees s TK_L) (ts_trees s TK_D) bitsL bitsD blockbits
           Hl Hd Hc Hbc Hcl HV7 HBL8
           HbL HbD
           (send_tree_items_wf (ts_trees s TK_L) (lcodes - 1) HLmc HLg HL15)
           (send_tree_items_wf (ts_trees s TK_D) (dcodes - 1) HDmc HDg HD15)
           (send_tree_items_lens (ts_trees s TK_L) (lcodes - 1) HLmc HLg HL15)
           (send_tree_items_lens (ts_trees s TK_D) (dcodes - 1) HDmc HDg HD15)
           HK7 HKL HKD Hlc286 Hdc30).
Qed.
