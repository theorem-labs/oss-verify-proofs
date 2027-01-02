(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* UB twin of                  (pc-inflate           , I4d E1 measuring pass,                        ): Requires and qualified paths of link 1's model-dependent modules point at their UB twins. *)
(** * I3bL1.J1Strict — J1's body gives the machine-accept (strict) decode, also with any whole-byte tail after it
      (              ,           ;        I3b link 1). NEW.

    J1Body asks the lax decoder [dec_stream_rem] to succeed and every block to pass [J1Frame.blk_ok_b], whose
    dynamic arm checks [dyn_hdr_zlib_ok_b]: both counts in range and all three code sets complete. That is what the
    strict decoder's extra guards need ([Gap7Bridge.build_accepts_of_kraft_holds] with the landed
    [EnoughFitsB14.enough_fits_capped_final] instance). [j1_body_strict]: the strict decode and J1's block checks
    both hold over the body's bits followed by any whole-byte tail (the trailer), as the RT walk reads them.

    TRUST BOUNDARY: pure Gallina, image-independent. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
Import ListNotations.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.Inftrees Core.Spec.PngModel.DeflateSpec.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Decapp Core.Gap7Strict
  Core.DecappStrict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Gap7Bridge.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.EnoughFitsB14.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.J1Frame.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.

Lemma vlb_le : forall l m, valid_lengths_b l m = true -> forall len, In len l -> (len <= m)%nat.
Proof. intros l m H. exact (proj1 (valid_lengths_b_true l m H)). Qed.

(** ** 1. The three builder accepts, from complete code sets *)

Lemma accepts_codes : forall cl, length cl = 19%nat -> valid_lengths_b cl 7 = true ->
  kraft_sum cl 7 = Nat.pow 2 7 -> build_accepts_b CT_CODES cl 7 = true.
Proof.
  intros cl HL HV HK.
  apply Gap7Bridge.build_accepts_of_kraft_holds.
  - left. refine (conj eq_refl (conj _ (conj eq_refl (conj HK (vlb_le cl 7 HV))))). lia.
  - intros c st HP.
    refine (EnoughFitsB14.enough_fits_capped_final CT_CODES cl 7 c st _ _ HP).
    + left. refine (conj eq_refl (conj _ eq_refl)). lia.
    + intros len Hin. pose proof (vlb_le cl 7 HV len Hin). lia.
Qed.

Lemma accepts_lens : forall l, (length l <= 286)%nat -> valid_lengths_b l 15 = true ->
  kraft_sum l 15 = Nat.pow 2 15 -> build_accepts_b CT_LENS l 9 = true.
Proof.
  intros l HL HV HK.
  apply Gap7Bridge.build_accepts_of_kraft_holds.
  - right. left. exact (conj eq_refl (conj HL (conj eq_refl (conj (or_introl HK) (vlb_le l 15 HV))))).
  - intros c st HP.
    refine (EnoughFitsB14.enough_fits_capped_final CT_LENS l 9 c st _ _ HP).
    + right. left. exact (conj eq_refl (conj HL eq_refl)).
    + exact (vlb_le l 15 HV).
Qed.

Lemma accepts_dists : forall l, (length l <= 30)%nat -> valid_lengths_b l 15 = true ->
  kraft_sum l 15 = Nat.pow 2 15 -> build_accepts_b CT_DISTS l 6 = true.
Proof.
  intros l HL HV HK.
  apply Gap7Bridge.build_accepts_of_kraft_holds.
  - right. right. exact (conj eq_refl (conj HL (conj eq_refl (conj (or_introl HK) (vlb_le l 15 HV))))).
  - intros c st HP.
    refine (EnoughFitsB14.enough_fits_capped_final CT_DISTS l 6 c st _ _ HP).
    + right. right. exact (conj eq_refl (conj HL eq_refl)).
    + exact (vlb_le l 15 HV).
Qed.

(** ** 2. One dynamic header, one block *)

Lemma dyn_strict_of_j1 : forall r2 lit dst r3,
  decode_dynamic_tables r2 = Some (lit, dst, r3) ->
  J1Frame.dyn_hdr_zlib_ok_b r2 = true ->
  decode_dynamic_tables_strict r2 = Some (lit, dst, r3).
Proof.
  intros r2 lit dst r3 H HJ.
  unfold decode_dynamic_tables in H. unfold J1Frame.dyn_hdr_zlib_ok_b in HJ.
  unfold decode_dynamic_tables_strict.
  destruct (read_bits 5%nat r2) as [[hlit r1]|] eqn:E1; [|discriminate].
  destruct (read_bits 5%nat r1) as [[hdist r2']|] eqn:E2; [|discriminate].
  destruct (read_bits 4%nat r2') as [[hclen r3']|] eqn:E3; [|discriminate].
  cbv zeta in H, HJ |- *.
  destruct (read_cl_lengths (Z.to_nat hclen + 4)%nat r3') as [[cl r4]|] eqn:E4; [|discriminate].
  destruct (valid_lengths_b cl 7%nat) eqn:Ev7; [|discriminate].
  destruct (read_lengths cl ((Z.to_nat hlit + 257) + (Z.to_nat hdist + 1))%nat r4)
    as [[ls r5]|] eqn:E5; [|discriminate].
  destruct (valid_lengths_b (firstn (Z.to_nat hlit + 257)%nat ls) 15%nat
            && valid_lengths_b (skipn (Z.to_nat hlit + 257)%nat ls) 15%nat) eqn:Ev15; [|discriminate].
  injection H as <- <- <-.
  apply andb_prop in Ev15 as [Evl Evd].
  apply andb_prop in HJ as [HJ HKd]. apply andb_prop in HJ as [HJ HKl].
  apply andb_prop in HJ as [HJ HKc]. apply andb_prop in HJ as [Hhl Hhd].
  apply Z.leb_le in Hhl. apply Z.leb_le in Hhd.
  apply Nat.eqb_eq in HKc. apply Nat.eqb_eq in HKl. apply Nat.eqb_eq in HKd.
  pose proof (read_cl_lengths_length _ _ _ _ E4) as HL19.
  assert (HLs : length ls = (Z.to_nat hlit + 257 + (Z.to_nat hdist + 1))%nat).
  { unfold read_lengths in E5. pose proof (read_lengths_fuel_length _ _ _ _ _ _ _ E5) as HL.
    cbn [length] in HL. lia. }
  assert (HLl : (length (firstn (Z.to_nat hlit + 257)%nat ls) <= 286)%nat)
    by (rewrite length_firstn; lia).
  assert (HLd : (length (skipn (Z.to_nat hlit + 257)%nat ls) <= 30)%nat)
    by (rewrite length_skipn; lia).
  rewrite (accepts_codes cl HL19 Ev7 HKc). cbn [andb].
  rewrite (proj2 (Nat.leb_le _ _) HLl), (proj2 (Nat.leb_le _ _) HLd).
  rewrite (accepts_lens _ HLl Evl HKl), (accepts_dists _ HLd Evd HKd).
  reflexivity.
Qed.

Lemma dec_blk_strict_j1 : forall W bits acc r,
  dec_blk bits acc = Some r -> J1Frame.blk_ok_b W bits = true -> dec_blk_strict bits acc = Some r.
Proof.
  intros W bits acc r H HB. unfold dec_blk in H. unfold J1Frame.blk_ok_b in HB. unfold dec_blk_strict.
  destruct (read_bits 1%nat bits) as [[bf r1]|] eqn:E1; [|discriminate].
  destruct (read_bits 2%nat r1) as [[bt r2]|] eqn:E2; [|discriminate].
  cbv zeta in H |- *.
  destruct (Z.eqb bt 0); [exact H|].
  destruct (Z.eqb bt 1); [exact H|].
  destruct (Z.eqb bt 2); [|discriminate].
  destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|] eqn:E3; [|discriminate].
  apply andb_prop in HB as [HH _].
  rewrite (dyn_strict_of_j1 r2 lit dst r3 E3 HH). exact H.
Qed.

(** ** 3. J1's checks survive a tail *)

Lemma dyn_hdr_app : forall r2 T lit dst r3,
  decode_dynamic_tables r2 = Some (lit, dst, r3) ->
  J1Frame.dyn_hdr_zlib_ok_b (r2 ++ T) = J1Frame.dyn_hdr_zlib_ok_b r2.
Proof.
  intros r2 T lit dst r3 H. unfold decode_dynamic_tables in H. unfold J1Frame.dyn_hdr_zlib_ok_b.
  destruct (read_bits 5%nat r2) as [[hlit r1]|] eqn:E1; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E1). cbv beta iota.
  destruct (read_bits 5%nat r1) as [[hdist r2']|] eqn:E2; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E2). cbv beta iota.
  destruct (read_bits 4%nat r2') as [[hclen r3']|] eqn:E3; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E3). cbv beta iota.
  cbv zeta in H |- *.
  destruct (read_cl_lengths (Z.to_nat hclen + 4)%nat r3') as [[cl r4]|] eqn:E4; [|discriminate].
  rewrite (read_cl_lengths_app _ _ T _ _ E4). cbv beta iota.
  destruct (valid_lengths_b cl 7%nat) eqn:Ev7; [|discriminate].
  destruct (read_lengths cl ((Z.to_nat hlit + 257) + (Z.to_nat hdist + 1))%nat r4)
    as [[ls r5]|] eqn:E5; [|discriminate].
  rewrite (read_lengths_app _ _ _ T _ _ (valid_lengths_b_true _ _ Ev7) E5).
  reflexivity.
Qed.

Lemma blk_ok_b_app : forall W bits T acc fin acc2 rem,
  dec_blk bits acc = Some (fin, acc2, rem) ->
  J1Frame.blk_ok_b W bits = true -> J1Frame.blk_ok_b W (bits ++ T) = true.
Proof.
  intros W bits T acc fin acc2 rem H HB. unfold dec_blk in H. unfold J1Frame.blk_ok_b in HB |- *.
  destruct (read_bits 1%nat bits) as [[bf r1]|] eqn:E1; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E1). cbv beta iota.
  destruct (read_bits 2%nat r1) as [[bt r2]|] eqn:E2; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E2). cbv beta iota.
  cbv zeta in H.
  destruct (Z.eqb bt 0); [reflexivity|].
  destruct (Z.eqb bt 1).
  { destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2) as [[syms r3]|] eqn:E3; [|discriminate].
    rewrite (decode_symbols_app _ _ _ T _ _ fixed_lit_valid fixed_dist_valid E3).
    cbv beta iota in HB |- *. exact HB. }
  destruct (Z.eqb bt 2); [|discriminate].
  destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|] eqn:E3; [|discriminate].
  rewrite (dyn_hdr_app r2 T lit dst r3 E3).
  rewrite (decode_dynamic_tables_app _ T _ _ _ E3). cbv beta iota in HB |- *.
  destruct (decode_symbols lit dst r3) as [[syms r4]|] eqn:E4; [|discriminate].
  destruct (decode_dynamic_tables_valid _ _ _ _ E3) as [HVl HVd].
  rewrite (decode_symbols_app _ _ _ T _ _ HVl HVd E4).
  cbv beta iota in HB |- *. exact HB.
Qed.

(** ** 4. The stream *)

Lemma j1_strict_fuel : forall T, (length T mod 8 = 0)%nat ->
  forall f W bits acc X rem,
    dec_stream_fuel f bits acc = Some (X, rem) ->
    J1Frame.blocks_ok_fuel f W bits acc = true ->
    dec_stream_strict_fuel f (bits ++ T) acc = Some (X, rem ++ T)
    /\ J1Frame.blocks_ok_fuel f W (bits ++ T) acc = true.
Proof.
  intros T H8. induction f as [|f IH]; intros W bits acc X rem HD HB; [discriminate HD|].
  cbn [dec_stream_fuel] in HD. cbn [J1Frame.blocks_ok_fuel] in HB.
  cbn [dec_stream_strict_fuel J1Frame.blocks_ok_fuel].
  destruct (dec_blk bits acc) as [[[fin acc'] r]|] eqn:EB; [|discriminate HD].
  cbv beta iota in HD, HB.
  apply andb_prop in HB as [HB1 HB2].
  rewrite (dec_blk_strict_app bits T acc fin acc' r H8 (dec_blk_strict_j1 W bits acc _ EB HB1)).
  rewrite (dec_blk_app bits T acc fin acc' r H8 EB).
  cbv beta iota.
  rewrite (blk_ok_b_app W bits T acc fin acc' r EB HB1). cbn [andb].
  destruct fin.
  - injection HD as <- <-. split; reflexivity.
  - exact (IH W r acc' X rem HD HB2).
Qed.

Lemma j1_body_strict : forall w body X T,
  J1Frame.J1Body w body X -> (length T mod 8 = 0)%nat ->
  exists rem, (length rem < 8)%nat
    /\ dec_stream_strict_fuel (S (length (bytes_bits body))) (bytes_bits body ++ T) [] = Some (X, rem ++ T)
    /\ J1Frame.blocks_ok_fuel (S (length (bytes_bits body))) (2 ^ J1Frame.j1_weff w) (bytes_bits body ++ T) []
       = true.
Proof.
  intros w body X T (HBy & (rem & HD & HR) & HB) H8.
  exists rem. split; [exact HR|].
  exact (j1_strict_fuel T H8 _ _ _ _ X rem HD HB).
Qed.

End RtBudS.
