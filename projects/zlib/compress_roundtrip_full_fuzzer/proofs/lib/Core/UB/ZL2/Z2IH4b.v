(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (                  , R-3's RT slice, by hand: gen_zu_chain's Require rule + the RtBudS wrap). *)
(** * ZL2.Z2IH4b — IH4 against J1FrameE2.J1FlushPoint2, from IH2, for any zops (pc-inflate,           ; the consumer
      side of the J1 erratum 2 draft). NEW.

    The surgery of ZL2/Z2IH4a at every J1FlushPoint2: the bytes up to the flush point start another J1 frame of the
    data so far. With T = [] it is Z2IH4a.frame_T0. With T = firstn j mark (1 <= j <= 10) the new body is the old
    body's first bytes, then [tl j]: the rest of the marker, a final empty static block and zero padding. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.Spec.PngModel.Base
  Core.Spec.PngModel.Bits Core.Spec.PngModel.Huff Core.Spec.PngModel.DeflateSpec Core.Spec.PngModel.Checksum
  Core.Spec.PngModel.Chunk.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.DeclIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.Decapp.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1Frame.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1FrameE1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.RtGlueJ1.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.J1FrameE2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.ZL2.Z2IH4a.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.RtGlueIface.
Import ListNotations.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.


(** ** 1. The two static blocks under any suffix *)

Definition finS : list bool := [true; true; false; false; false; false; false; false; false; false].

Lemma static_empty_app : forall bf S acc, read_bits 1%nat [bf] = Some (if bf then 1 else 0, []) ->
  dec_blk ([bf; true; false; false; false; false; false; false; false; false] ++ S) acc
  = Some (Z.eqb (if bf then 1 else 0) 1, acc, S).
Proof.
  intros bf S acc _. unfold dec_blk. cbn [app].
  assert (R1 : read_bits 1%nat [bf] = Some (if bf then 1 else 0, [])) by (destruct bf; vm_compute; reflexivity).
  assert (R1' := read_bits_app _ _ _ _ ([true; false; false; false; false; false; false; false; false] ++ S) R1).
  cbn [app] in R1'. rewrite R1'. cbv beta iota.
  assert (R2 : read_bits 2%nat [true; false] = Some (1, [])) by (vm_compute; reflexivity).
  assert (R2' := read_bits_app _ _ _ _ ([false; false; false; false; false; false; false] ++ S) R2).
  cbn [app] in R2'. rewrite R2'. cbv beta iota. change (Z.eqb 1 0) with false. change (Z.eqb 1 1) with true.
  cbv beta iota.
  assert (R3 : decode_symbols fixed_lit_lengths fixed_dist_lengths [false; false; false; false; false; false; false]
               = Some ([LzEnd], [])) by (vm_compute; reflexivity).
  pose proof (Decapp.decode_symbols_app _ _ _ S _ _ fixed_lit_valid fixed_dist_valid R3) as R3'.
  cbn [app] in R3'. rewrite R3'. cbv beta iota.
  assert (R4 : resolve_lz [LzEnd] acc = Some acc) by reflexivity. rewrite R4. reflexivity.
Qed.

Lemma mark_app : forall S acc, dec_blk (mark ++ S) acc = Some (false, acc, S).
Proof. intros S acc. exact (static_empty_app false S acc ltac:(vm_compute; reflexivity)). Qed.

Lemma finS_app : forall S acc, dec_blk (finS ++ S) acc = Some (true, acc, S).
Proof. intros S acc. exact (static_empty_app true S acc ltac:(vm_compute; reflexivity)). Qed.

Lemma static_ok_app : forall W bf S, blk_ok_b W ([bf; true; false; false; false; false; false; false; false; false] ++ S)
  = true.
Proof.
  intros W bf S. unfold blk_ok_b. cbn [app].
  assert (R1 : read_bits 1%nat [bf] = Some (if bf then 1 else 0, [])) by (destruct bf; vm_compute; reflexivity).
  assert (R1' := read_bits_app _ _ _ _ ([true; false; false; false; false; false; false; false; false] ++ S) R1).
  cbn [app] in R1'. rewrite R1'. cbv beta iota.
  assert (R2 : read_bits 2%nat [true; false] = Some (1, [])) by (vm_compute; reflexivity).
  assert (R2' := read_bits_app _ _ _ _ ([false; false; false; false; false; false; false] ++ S) R2).
  cbn [app] in R2'. rewrite R2'. cbv beta iota. change (Z.eqb 1 0) with false. change (Z.eqb 1 1) with true.
  cbv beta iota.
  assert (R3 : decode_symbols fixed_lit_lengths fixed_dist_lengths [false; false; false; false; false; false; false]
               = Some ([LzEnd], [])) by (vm_compute; reflexivity).
  pose proof (Decapp.decode_symbols_app _ _ _ S _ _ fixed_lit_valid fixed_dist_valid R3) as R3'.
  cbn [app] in R3'. rewrite R3'. reflexivity.
Qed.

(** ** 2. The tails: the rest of the marker, a final empty static block, zero padding to a byte *)

Definition bitv (b : bool) : Z := if b then 1 else 0.
Fixpoint pack8 (bs : list bool) : list Z :=
  match bs with
  | b0 :: b1 :: b2 :: b3 :: b4 :: b5 :: b6 :: b7 :: r =>
      (bitv b0 + 2 * bitv b1 + 4 * bitv b2 + 8 * bitv b3 + 16 * bitv b4 + 32 * bitv b5 + 64 * bitv b6
       + 128 * bitv b7) :: pack8 r
  | _ => []
  end.

Definition padn (j : nat) : nat := ((j + 4) mod 8)%nat.
Definition tlbits (j : nat) : list bool := skipn j mark ++ finS ++ repeat false (padn j).
Definition tl (j : nat) : list Z := pack8 (tlbits j).

Lemma tl_facts : forall j, (1 <= j <= 10)%nat ->
  bytes_bits (tl j) = tlbits j /\ j1_bytes (tl j) /\ (length (repeat false (padn j)) < 8)%nat.
Proof.
  intros j Hj.
  assert (Hc : j = 1%nat \/ j = 2%nat \/ j = 3%nat \/ j = 4%nat \/ j = 5%nat \/ j = 6%nat \/ j = 7%nat \/ j = 8%nat
               \/ j = 9%nat \/ j = 10%nat) by lia.
  repeat (destruct Hc as [Hc|Hc]; [subst j|]);
    try (split; [vm_compute; reflexivity | split; [| vm_compute; lia]];
         unfold j1_bytes; apply Forall_forall; intros x Hx; vm_compute in Hx;
         repeat (destruct Hx as [Hx|Hx]; [subst x; lia|]); contradiction).
  subst j. split; [vm_compute; reflexivity | split; [| vm_compute; lia]].
  unfold j1_bytes; apply Forall_forall; intros x Hx; vm_compute in Hx.
  repeat (destruct Hx as [Hx|Hx]; [subst x; lia|]); contradiction.
Qed.

(** ** 3. m whole blocks with remainder T, then a byte-multiple suffix *)

Lemma nb_stream : forall m bits acc T Xk R h X rem, (length R mod 8 = 0)%nat ->
  dec_nb m bits acc = Some (T, Xk) -> dec_stream_fuel h (T ++ R) Xk = Some (X, rem) ->
  dec_stream_fuel (h + m) (bits ++ R) acc = Some (X, rem).
Proof.
  induction m as [|m IH]; intros bits acc T Xk R h X rem H8 Hn Hs; cbn [dec_nb] in Hn.
  - injection Hn as <- <-. rewrite Nat.add_0_r. exact Hs.
  - destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate]. destruct fin; [discriminate|].
    replace (h + S m)%nat with (S (h + m))%nat by lia. cbn [dec_stream_fuel].
    rewrite (Decapp.dec_blk_app _ R _ _ _ _ H8 Eb). cbv beta iota.
    exact (IH r acc1 T Xk R h X rem H8 Hn Hs).
Qed.

Lemma nb_blocks : forall m W bits acc T Xk R Rorig g h, (length R mod 8 = 0)%nat -> (length Rorig mod 8 = 0)%nat ->
  dec_nb m bits acc = Some (T, Xk) -> blocks_ok_fuel g W (bits ++ Rorig) acc = true ->
  blocks_ok_fuel h W (T ++ R) Xk = true -> blocks_ok_fuel (h + m) W (bits ++ R) acc = true.
Proof.
  induction m as [|m IH]; intros W bits acc T Xk R Rorig g h H8 H8o Hn Ho Hr; cbn [dec_nb] in Hn.
  - injection Hn as <- <-. rewrite Nat.add_0_r. exact Hr.
  - destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate]. destruct fin; [discriminate|].
    destruct g as [|g]; [discriminate|]. cbn [blocks_ok_fuel] in Ho.
    rewrite (Decapp.dec_blk_app _ Rorig _ _ _ _ H8o Eb) in Ho. apply andb_true_iff in Ho as [Ho1 Ho2].
    rewrite (blk_ok_app W bits Rorig _ _ _ _ H8o Eb) in Ho1.
    replace (h + S m)%nat with (S (h + m))%nat by lia. cbn [blocks_ok_fuel].
    rewrite (Decapp.dec_blk_app _ R _ _ _ _ H8 Eb). rewrite (blk_ok_app W bits R _ _ _ _ H8 Eb), Ho1. cbn [andb].
    exact (IH W r acc1 T Xk R Rorig g h H8 H8o Hn Ho2 Hr).
Qed.

Lemma read_bits_len : forall n bits v r, read_bits n bits = Some (v, r) -> (n <= length bits)%nat.
Proof.
  induction n as [|n IH]; intros bits v r H; [lia|]. destruct bits as [|b bits]; [discriminate|].
  cbn [read_bits] in H. destruct (read_bits n bits) as [[v1 r1]|] eqn:E; [|discriminate].
  pose proof (IH bits v1 r1 E). cbn [length]. lia.
Qed.

Lemma dec_blk_len3 : forall bits acc fin out rem, dec_blk bits acc = Some (fin, out, rem) ->
  (3 + length rem <= length bits)%nat.
Proof.
  intros bits acc fin out rem H. pose proof (dec_blk_shorter _ _ _ _ _ H) as Hs.
  unfold dec_blk in H.
  destruct (read_bits 1%nat bits) as [[bf r1]|] eqn:E1; [|discriminate].
  destruct (read_bits 2%nat r1) as [[bt r2]|] eqn:E2; [|discriminate].
  pose proof (read_bits_rem _ _ _ _ E1) as R1. pose proof (read_bits_rem _ _ _ _ E2) as R2.
  pose proof (read_bits_len _ _ _ _ E1). pose proof (read_bits_len _ _ _ _ E2).
  assert (Hr : (length rem <= length r2)%nat).
  { destruct (Z.eqb bt 0).
    - destruct (decode_stored r2) as [[pl r3]|] eqn:E3; [|discriminate]. injection H as _ _ <-.
      exact (decode_stored_le _ _ _ E3).
    - destruct (Z.eqb bt 1).
      + destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2) as [[syms r3]|] eqn:E3; [|discriminate].
        destruct (resolve_lz syms acc); [|discriminate]. injection H as _ _ <-.
        pose proof (decode_symbols_shorter _ _ _ _ _ E3). lia.
      + destruct (Z.eqb bt 2); [|discriminate].
        destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|] eqn:E3; [|discriminate].
        destruct (decode_symbols lit dst r3) as [[syms r4]|] eqn:E4; [|discriminate].
        destruct (resolve_lz syms acc); [|discriminate]. injection H as _ _ <-.
        pose proof (decode_dynamic_tables_le _ _ _ _ E3). pose proof (decode_symbols_shorter _ _ _ _ _ E4). lia. }
  subst r1 r2. rewrite !length_skipn in *. lia.
Qed.

(** Past the body, the final block comes before the leftover, so a leftover of at most 10 bits is inside the body. *)
Lemma stream_nb_len : forall g bits acc X rem E m T Xk, (length E mod 8 = 0)%nat ->
  dec_stream_fuel g bits acc = Some (X, rem) -> dec_nb m (bits ++ E) acc = Some (T, Xk) ->
  (length E + 3 <= length T)%nat.
Proof.
  induction g as [|g IH]; intros bits acc X rem E m T Xk H8 Hs Hn; [discriminate|].
  cbn [dec_stream_fuel] in Hs.
  destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate].
  destruct m as [|m]; cbn [dec_nb] in Hn.
  - injection Hn as <- _. rewrite length_app. pose proof (dec_blk_len3 _ _ _ _ _ Eb). lia.
  - rewrite (Decapp.dec_blk_app _ E _ _ _ _ H8 Eb) in Hn. destruct fin; [discriminate|].
    exact (IH r acc1 X rem E m T Xk H8 Hs Hn).
Qed.

(** ** 4. The body and the frame at T = firstn j mark, 1 <= j <= 10 *)

Lemma tail_stream : forall j T Xk, (1 <= j <= 10)%nat -> T = firstn j mark ->
  dec_stream_fuel 2 (T ++ tlbits j) Xk = Some (Xk, repeat false (padn j)).
Proof.
  intros j T Xk Hj ET. subst T. unfold tlbits. rewrite app_assoc, firstn_skipn.
  cbn [dec_stream_fuel]. rewrite mark_app. cbv beta iota. rewrite finS_app. reflexivity.
Qed.

Lemma tail_blocks : forall W j T Xk, (1 <= j <= 10)%nat -> T = firstn j mark ->
  blocks_ok_fuel 2 W (T ++ tlbits j) Xk = true.
Proof.
  intros W j T Xk Hj ET. subst T. unfold tlbits. rewrite app_assoc, firstn_skipn.
  cbn [blocks_ok_fuel]. rewrite mark_app. cbv beta iota. rewrite finS_app.
  assert (O1 : blk_ok_b W (mark ++ finS ++ repeat false (padn j)) = true) by exact (static_ok_app W false _).
  assert (O2 : blk_ok_b W (finS ++ repeat false (padn j)) = true) by exact (static_ok_app W true _).
  rewrite O1, O2. reflexivity.
Qed.

Theorem body_T2 : forall w body X k Xk B T m j, J1Body w body X ->
  bytes_bits (firstn k body) = B ++ T -> dec_nb m (B ++ T) [] = Some (T, Xk) -> (1 <= j <= 10)%nat ->
  T = firstn j mark -> J1Body w (firstn k body ++ tl j) Xk.
Proof.
  intros w body X k Xk B T m j (Hb & _ & Ho) Hbits Hn Hj ET.
  destruct (tl_facts j Hj) as (Htl & Htb & Hpad).
  assert (H8 : (length (tlbits j) mod 8 = 0)%nat) by (rewrite <- Htl; apply Decapp.bytes_bits_mod8).
  assert (Hlen : (length (tlbits j) >= 10)%nat) by (unfold tlbits, finS; rewrite !length_app; cbn [length]; lia).
  pose proof (dec_nb_le _ _ _ _ _ Hn) as Hle.
  split; [unfold j1_bytes in *; apply Forall_app; split; [apply forall_firstn; exact Hb | exact Htb]|].
  rewrite bytes_bits_app, Htl, Hbits.
  split.
  - exists (repeat false (padn j)). split; [|exact Hpad].
    unfold dec_stream_rem, dec_stream_from.
    apply (Decapp.dec_stream_fuel_mono (2 + m)); [rewrite !length_app in *; lia|].
    exact (nb_stream m (B ++ T) [] T Xk (tlbits j) 2 _ _ H8 Hn (tail_stream j T Xk Hj ET)).
  - unfold blocks_ok_b in *.
    assert (Eb : bytes_bits body = (B ++ T) ++ bytes_bits (skipn k body))
      by (rewrite <- Hbits, <- bytes_bits_app, firstn_skipn; reflexivity).
    rewrite Eb in Ho.
    apply (blocks_ok_mono (2 + m)); [rewrite !length_app in *; lia|].
    exact (nb_blocks m _ (B ++ T) [] T Xk (tlbits j) (bytes_bits (skipn k body)) _ 2 H8
             (Decapp.bytes_bits_mod8 _) Hn Ho (tail_blocks _ j T Xk Hj ET)).
Qed.

Lemma k_le_body2 : forall w body X trl k B T m Xk, J1Body w body X -> (1 <= length trl)%nat ->
  bytes_bits (firstn k (body ++ trl)) = B ++ T -> dec_nb m (B ++ T) [] = Some (T, Xk) -> (length T <= 10)%nat ->
  (k <= length body)%nat.
Proof.
  intros w body X trl k B T m Xk (_ & (rem & Hd & _) & _) Htr Hbits Hn HT.
  destruct (Nat.le_gt_cases k (length body)) as [L | L]; [exact L|]. exfalso.
  rewrite firstn_app, firstn_all2 in Hbits by lia. rewrite bytes_bits_app in Hbits.
  set (E := bytes_bits (firstn (k - length body) trl)) in *.
  assert (HE : (length E >= 8)%nat) by (unfold E; rewrite bytes_bits_length, length_firstn; lia).
  rewrite <- Hbits in Hn. unfold dec_stream_rem, dec_stream_from in Hd.
  pose proof (stream_nb_len _ _ _ _ _ E m T Xk (Decapp.bytes_bits_mod8 _) Hd Hn). lia.
Qed.

(** THE SURGERY, T = firstn j mark with 1 <= j <= 10. *)
Theorem frame_T2 : forall f w enc X n Xk B T m j, J1Frame f w enc X -> (j1_hlen f <= n)%nat ->
  bytes_bits (firstn (n - j1_hlen f) (skipn (j1_hlen f) enc)) = B ++ T ->
  dec_nb m (B ++ T) [] = Some (T, Xk) -> (1 <= j <= 10)%nat -> T = firstn j mark ->
  exists rest, J1Frame f w (firstn n enc ++ rest) Xk.
Proof.
  intros f w enc X n Xk B T m j (Hw & HF) Hn Hbits Hnb Hj ET.
  assert (HT : (length T <= 10)%nat) by (rewrite ET, length_firstn; cbn [length mark]; lia).
  destruct f; cbn [j1_hlen] in Hn, Hbits |- *.
  - (* raw *)
    exists (tl j). split; [exact Hw|]. rewrite Nat.sub_0_r in Hbits. cbn [skipn] in Hbits.
    exact (body_T2 w enc X n Xk B T m j HF Hbits Hnb Hj ET).
  - (* zlib *)
    destruct HF as (b0 & b1 & body & ad & Hfr & Hb0 & Hb1 & Hok & Hci & HB & Htr).
    hnf in Hfr. subst enc.
    change (skipn 2 ([b0; b1] ++ body ++ be32 ad)) with (body ++ be32 ad) in Hbits.
    assert (Hk : (n - 2 <= length body)%nat)
      by exact (k_le_body2 w body X (be32 ad) (n - 2) B T m Xk HB ltac:(cbn; lia) Hbits Hnb HT).
    rewrite (firstn_app_le _ _ _ Hk) in Hbits.
    destruct n as [|[|n']]; [lia | lia|]. replace (S (S n') - 2)%nat with n' in Hbits, Hk by lia.
    exists (tl j ++ be32 (adler32_z adler_init false Xk)).
    change (firstn (S (S n')) ([b0; b1] ++ body ++ be32 ad)) with ([b0; b1] ++ firstn n' (body ++ be32 ad)).
    rewrite (firstn_app_le _ _ _ Hk).
    split; [exact Hw|].
    exists b0, b1, (firstn n' body ++ tl j), (adler32_z adler_init false Xk).
    split; [hnf; rewrite <- !app_assoc; reflexivity|].
    split; [exact Hb0|]. split; [exact Hb1|]. split; [exact Hok|]. split; [exact Hci|].
    split; [exact (body_T2 w body X n' Xk B T m j HB Hbits Hnb Hj ET) | reflexivity].
  - (* gzip *)
    destruct HF as (hd & body & Henc & Hhd & Hhb & HB). subst enc.
    set (trl := zr_le32 (crc32_z zr_crc_init false 0 X) ++ zr_le32 (zlen X)) in *.
    assert (Hpre : length ([31; 139; 8; 0] ++ hd) = 10%nat) by (rewrite length_app, Hhd; reflexivity).
    assert (Hsk : skipn 10 ([31; 139; 8; 0] ++ hd ++ body ++ trl) = body ++ trl).
    { rewrite app_assoc, skipn_app, Hpre, Nat.sub_diag, skipn_all2 by (rewrite Hpre; lia). reflexivity. }
    rewrite Hsk in Hbits.
    assert (Hk : (n - 10 <= length body)%nat)
      by exact (k_le_body2 w body X trl (n - 10) B T m Xk HB ltac:(unfold trl; cbn; lia) Hbits Hnb HT).
    rewrite (firstn_app_le _ _ _ Hk) in Hbits.
    exists (tl j ++ zr_le32 (crc32_z zr_crc_init false 0 Xk) ++ zr_le32 (zlen Xk)).
    assert (Hfi : firstn n ([31; 139; 8; 0] ++ hd ++ body ++ trl)
                  = ([31; 139; 8; 0] ++ hd) ++ firstn (n - 10) (body ++ trl)).
    { rewrite app_assoc, firstn_app, Hpre, firstn_all2 by (rewrite Hpre; lia). reflexivity. }
    rewrite Hfi, (firstn_app_le _ _ _ Hk).
    split; [exact Hw|].
    exists hd, (firstn (n - 10) body ++ tl j).
    split; [rewrite <- !app_assoc; reflexivity|].
    split; [exact Hhd|]. split; [exact Hhb|]. exact (body_T2 w body X (n - 10) Xk B T m j HB Hbits Hnb Hj ET).
Qed.

(** Every J1FlushPoint2: the bytes so far start a J1 frame of the data so far. *)
Theorem frame_fp2 : forall f w enc X n Xk, J1Frame f w enc X -> J1FlushPoint2 f enc n Xk ->
  exists rest, J1Frame f w (firstn n enc ++ rest) Xk.
Proof.
  intros f w enc X n Xk HJ (Hn & B & T & m & Hbits & Hnb & j & Hj & ET).
  destruct (Nat.eq_dec j 0) as [E0 | E0].
  - subst j. cbn [firstn] in ET. subst T. rewrite app_nil_r in Hbits, Hnb.
    apply (frame_T0 f w enc X n Xk HJ Hn). rewrite Hbits. unfold dec_until.
    exact (dec_nb_until m B [] [] Xk Hnb (S (length B)) ltac:(pose proof (dec_nb_le _ _ _ _ _ Hnb); lia)).
  - exact (frame_T2 f w enc X n Xk B T m j HJ Hn Hbits Hnb ltac:(lia) ET).
Qed.

(** ** 5. IH4 against J1FlushPoint2, from IH2, for any zops *)

Definition IH4_2 (zo : RtLoop.zops) : Prop :=
  forall f w enc X iwb s0 ops s u obs outs t n,
    J1Frame f w enc X -> RtGlueIface.rt_iwb_ok f w iwb -> RtLoop.i_init zo iwb = (RtLoop.RZ_OK, s0) ->
    Forall RtGlueIface.harness_iop ops -> J1FlushPoint2 f enc n (firstn t X) ->
    RtGlueIface.ifed ops = firstn n enc -> RtGlueIface.irun zo s0 [] ops = (s, u, obs, outs) ->
    RtGlueIface.ifeed_ok zo s0 ops -> (length outs <= t)%nat.

Theorem ih4_2_of_ih2 : forall zo, RtGlueIface.IH2 zo -> IH4_2 zo.
Proof.
  intros zo H2 f w enc X iwb s0 ops s u obs outs t n HJ Hrt Hi0 Hops HFP Hfed Hrun Hfd.
  destruct (frame_fp2 f w enc X n (firstn t X) HJ HFP) as [rest HJ2].
  destruct (H2 f w (firstn n enc ++ rest) (firstn t X) iwb s0 ops s u obs outs HJ2 Hrt Hi0 Hops
              ltac:(exists rest; rewrite Hfed; reflexivity) Hrun Hfd) as (_ & [y Hy] & _).
  apply (f_equal (@length Z)) in Hy. rewrite length_app, length_firstn in Hy. lia.
Qed.

End RtBudS.
