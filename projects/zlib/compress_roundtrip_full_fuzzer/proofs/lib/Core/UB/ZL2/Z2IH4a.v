(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* U twin of              (                  , R-3's RT slice, by hand: gen_zu_chain's Require rule + the RtBudS wrap). *)
(** * ZL2.Z2IH4a — IH4's frame surgery, the T = [] case (pc-inflate,           ;        I5, the 1-2 h measurement of
                       ). NEW, in progress.

    A session depends only on the bytes it was fed. Fed exactly the bytes up to a J1 flush point whose blocks end on
    a byte (T = []: a sync or full flush), the same bytes start another J1 frame, of the data so far: append a final
    empty stored block (01 00 00 FF FF) and that data's trailer. IH2's prefix clause at that frame bounds the output.
    This file: the declarative decoder's side of the surgery (DeflateSpec, with Decapp's append lemmas). *)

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
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.ZL2.RtLoop.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Core.UB.ZL2.RtGlueIface.
Import ListNotations.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Core.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.


(** The final empty stored block, on a byte boundary. *)
Definition fin0 : list Z := [1; 0; 0; 255; 255].

Lemma fin0_len8 : (length (bytes_bits fin0) mod 8 = 0)%nat.
Proof. apply Decapp.bytes_bits_mod8. Qed.

Lemma fin0_dec : forall acc, dec_blk (bytes_bits fin0) acc = Some (true, acc, []).
Proof.
  intros acc. unfold dec_blk.
  assert (R1 : read_bits 1%nat (bytes_bits fin0) = Some (1, skipn 1 (bytes_bits fin0))) by (vm_compute; reflexivity).
  rewrite R1. cbv beta iota.
  assert (R2 : read_bits 2%nat (skipn 1 (bytes_bits fin0)) = Some (0, skipn 3 (bytes_bits fin0)))
    by (vm_compute; reflexivity).
  rewrite R2. cbv beta iota. change (Z.eqb 0 0) with true. cbv beta iota.
  assert (R3 : decode_stored (skipn 3 (bytes_bits fin0)) = Some ([], [])) by (vm_compute; reflexivity).
  rewrite R3. cbv beta iota. change (Z.eqb 1 1) with true. rewrite app_nil_r. reflexivity.
Qed.

(** Whole non-final blocks decoded to the end of [bits], then any byte-multiple [R]: the stream over bits ++ R is
    the stream over R from the blocks' output. *)
Lemma until_stream : forall f bits acc Xk R h X rem, (length R mod 8 = 0)%nat ->
  dec_until_fuel f 0 bits acc = Some Xk -> dec_stream_fuel h R Xk = Some (X, rem) ->
  dec_stream_fuel (h + f) (bits ++ R) acc = Some (X, rem).
Proof.
  induction f as [|f IH]; intros bits acc Xk R h X rem H8 Hu Hs; [discriminate|].
  cbn [dec_until_fuel] in Hu.
  destruct (Nat.eqb_spec (length bits) 0) as [E0 | E0].
  - destruct bits; [|discriminate]. injection Hu as <-. cbn [app].
    exact (Decapp.dec_stream_fuel_mono h (h + S f) R acc _ _ ltac:(lia) Hs).
  - destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate].
    destruct fin; [discriminate|].
    replace (h + S f)%nat with (S (h + f))%nat by lia. cbn [dec_stream_fuel].
    rewrite (Decapp.dec_blk_app _ R _ _ _ _ H8 Eb). cbv beta iota.
    exact (IH r acc1 Xk R h X rem H8 Hu Hs).
Qed.

Lemma until_fin0 : forall bits Xk, dec_until 0 bits [] = Some Xk ->
  dec_stream_rem (bits ++ bytes_bits fin0) = Some (Xk, []).
Proof.
  intros bits Xk Hu. unfold dec_until in Hu. unfold dec_stream_rem, dec_stream_from.
  assert (Hs : dec_stream_fuel 1 (bytes_bits fin0) Xk = Some (Xk, [])).
  { cbn [dec_stream_fuel]. rewrite fin0_dec. reflexivity. }
  pose proof (until_stream _ bits [] Xk _ 1 _ _ fin0_len8 Hu Hs) as H.
  apply (Decapp.dec_stream_fuel_mono (1 + S (length bits))); [rewrite length_app; cbn; lia | exact H].
Qed.

(** ** The block checks of J1Body under a byte-multiple suffix *)

Lemma dyn_hdr_app : forall r T lit dst r', decode_dynamic_tables r = Some (lit, dst, r') ->
  dyn_hdr_zlib_ok_b (r ++ T) = dyn_hdr_zlib_ok_b r.
Proof.
  intros r T lit dst r' H. unfold decode_dynamic_tables in H. unfold dyn_hdr_zlib_ok_b.
  destruct (read_bits 5%nat r) as [[hlit r1]|] eqn:E1; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E1). cbv beta iota zeta in H |- *.
  destruct (read_bits 5%nat r1) as [[hdist r2]|] eqn:E2; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E2). cbv beta iota zeta in H |- *.
  destruct (read_bits 4%nat r2) as [[hclen r3]|] eqn:E3; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E3). cbv beta iota zeta in H |- *.
  destruct (read_cl_lengths (Z.to_nat hclen + 4)%nat r3) as [[cl r4]|] eqn:E4; [|discriminate].
  rewrite (Decapp.read_cl_lengths_app _ _ T _ _ E4). cbv beta iota zeta in H |- *.
  destruct (valid_lengths_b cl 7%nat) eqn:Ev7; [|discriminate].
  destruct (read_lengths cl ((Z.to_nat hlit + 257) + (Z.to_nat hdist + 1))%nat r4) as [[ls r5]|] eqn:E5;
    [|discriminate].
  rewrite (Decapp.read_lengths_app _ _ _ T _ _ (valid_lengths_b_true _ _ Ev7) E5). reflexivity.
Qed.

Lemma blk_ok_app : forall W bits T acc fin acc2 rem, (length T mod 8 = 0)%nat ->
  dec_blk bits acc = Some (fin, acc2, rem) -> blk_ok_b W (bits ++ T) = blk_ok_b W bits.
Proof.
  intros W bits T acc fin acc2 rem H8 H. unfold dec_blk in H. unfold blk_ok_b.
  destruct (read_bits 1%nat bits) as [[bf r1]|] eqn:E1; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E1). cbv beta iota in H |- *.
  destruct (read_bits 2%nat r1) as [[bt r2]|] eqn:E2; [|discriminate].
  rewrite (read_bits_app _ _ _ _ T E2). cbv beta iota in H |- *.
  destruct (Z.eqb bt 0); [reflexivity|].
  destruct (Z.eqb bt 1).
  { destruct (decode_symbols fixed_lit_lengths fixed_dist_lengths r2) as [[syms r3]|] eqn:E3; [|discriminate].
    rewrite (Decapp.decode_symbols_app _ _ _ T _ _ fixed_lit_valid fixed_dist_valid E3). reflexivity. }
  destruct (Z.eqb bt 2); [|discriminate].
  destruct (decode_dynamic_tables r2) as [[[lit dst] r3]|] eqn:E3; [|discriminate].
  rewrite (dyn_hdr_app _ T _ _ _ E3), (Decapp.decode_dynamic_tables_app _ T _ _ _ E3). cbv beta iota.
  destruct (decode_symbols lit dst r3) as [[syms r4]|] eqn:E4; [|discriminate].
  destruct (decode_dynamic_tables_valid _ _ _ _ E3) as [HVl HVd].
  rewrite (Decapp.decode_symbols_app _ _ _ T _ _ HVl HVd E4). reflexivity.
Qed.

Lemma blocks_ok_mono : forall f f' W bits acc, (f <= f')%nat ->
  blocks_ok_fuel f W bits acc = true -> blocks_ok_fuel f' W bits acc = true.
Proof.
  induction f as [|f IH]; intros f' W bits acc Hle H; [discriminate|].
  destruct f' as [|f']; [lia|]. cbn [blocks_ok_fuel] in H |- *.
  destruct (dec_blk bits acc) as [[[fin acc1] r]|]; [|discriminate].
  apply andb_true_iff in H as [H1 H2]. rewrite H1. cbn [andb].
  destruct fin; [reflexivity|]. exact (IH f' W r acc1 ltac:(lia) H2).
Qed.

(** Whole non-final blocks to the end of [bits]: their checks hold over [bits ++ Rorig] (the original body), so they
    hold over [bits ++ R] for any byte-multiple R whose own blocks pass. *)
Lemma until_blocks : forall f W bits acc Xk R Rorig g h, (length R mod 8 = 0)%nat -> (length Rorig mod 8 = 0)%nat ->
  dec_until_fuel f 0 bits acc = Some Xk -> blocks_ok_fuel g W (bits ++ Rorig) acc = true ->
  blocks_ok_fuel h W R Xk = true -> blocks_ok_fuel (h + f) W (bits ++ R) acc = true.
Proof.
  induction f as [|f IH]; intros W bits acc Xk R Rorig g h H8 H8o Hu Ho Hr; [discriminate|].
  cbn [dec_until_fuel] in Hu.
  destruct (Nat.eqb_spec (length bits) 0) as [E0 | E0].
  - destruct bits; [|discriminate]. injection Hu as <-. cbn [app].
    exact (blocks_ok_mono h (h + S f) W R acc ltac:(lia) Hr).
  - destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate].
    destruct fin; [discriminate|].
    destruct g as [|g]; [discriminate|]. cbn [blocks_ok_fuel] in Ho.
    rewrite (Decapp.dec_blk_app _ Rorig _ _ _ _ H8o Eb) in Ho. apply andb_true_iff in Ho as [Ho1 Ho2].
    rewrite (blk_ok_app W bits Rorig _ _ _ _ H8o Eb) in Ho1.
    replace (h + S f)%nat with (S (h + f))%nat by lia. cbn [blocks_ok_fuel].
    rewrite (Decapp.dec_blk_app _ R _ _ _ _ H8 Eb). rewrite (blk_ok_app W bits R _ _ _ _ H8 Eb), Ho1. cbn [andb].
    exact (IH W r acc1 Xk R Rorig g h H8 H8o Hu Ho2 Hr).
Qed.

Lemma fin0_blocks : forall W Xk, blocks_ok_fuel 1 W (bytes_bits fin0) Xk = true.
Proof.
  intros W Xk. cbn [blocks_ok_fuel]. rewrite fin0_dec.
  assert (E : blk_ok_b W (bytes_bits fin0) = true) by (vm_compute; reflexivity). rewrite E. reflexivity.
Qed.

(** ** The body, then the frame *)

Lemma fin0_bytes : j1_bytes fin0.
Proof. unfold j1_bytes, fin0. repeat constructor; lia. Qed.

Lemma forall_firstn : forall (P : Z -> Prop) k l, Forall P l -> Forall P (firstn k l).
Proof. intros P k l H. rewrite <- (firstn_skipn k l) in H. apply Forall_app in H. exact (proj1 H). Qed.

Lemma firstn_app_le : forall (l1 l2 : list Z) k, (k <= length l1)%nat -> firstn k (l1 ++ l2) = firstn k l1.
Proof.
  intros l1 l2 k Hk. rewrite firstn_app. replace (k - length l1)%nat with 0%nat by lia. cbn. apply app_nil_r.
Qed.

Theorem body_T0 : forall w body X k Xk, J1Body w body X ->
  dec_until 0 (bytes_bits (firstn k body)) [] = Some Xk -> J1Body w (firstn k body ++ fin0) Xk.
Proof.
  intros w body X k Xk (Hb & _ & Ho) Hu.
  split; [unfold j1_bytes in *; apply Forall_app; split; [apply forall_firstn; exact Hb | exact fin0_bytes]|].
  split.
  - exists []. rewrite bytes_bits_app. split; [exact (until_fin0 _ _ Hu) | cbn; lia].
  - unfold blocks_ok_b in *. rewrite bytes_bits_app.
    set (B := bytes_bits (firstn k body)) in *.
    assert (Eb : bytes_bits body = B ++ bytes_bits (skipn k body))
      by (unfold B; rewrite <- bytes_bits_app, firstn_skipn; reflexivity).
    rewrite Eb in Ho. unfold dec_until in Hu.
    apply (blocks_ok_mono (1 + S (length B))); [rewrite length_app; cbn; lia|].
    exact (until_blocks (S (length B)) _ B [] Xk (bytes_bits fin0) (bytes_bits (skipn k body)) _ 1 fin0_len8
             (Decapp.bytes_bits_mod8 _) Hu Ho (fin0_blocks _ _)).
Qed.

(** A flush point's whole blocks are inside the body: past the body, the final block comes first. *)
Lemma stream_until_none : forall g bits acc X rem E, (length E mod 8 = 0)%nat ->
  dec_stream_fuel g bits acc = Some (X, rem) -> forall f, dec_until_fuel f 0 (bits ++ E) acc = None.
Proof.
  induction g as [|g IH]; intros bits acc X rem E H8 Hs f; [discriminate|].
  destruct f as [|f]; [reflexivity|].
  cbn [dec_stream_fuel] in Hs. cbn [dec_until_fuel].
  destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate].
  destruct (Nat.eqb_spec (length (bits ++ E)) 0) as [E0 | E0].
  { exfalso. rewrite length_app in E0. destruct bits; [|cbn in E0; lia].
    unfold dec_blk in Eb. cbn in Eb. discriminate. }
  rewrite (Decapp.dec_blk_app _ E _ _ _ _ H8 Eb). destruct fin; [reflexivity|].
  exact (IH r acc1 X rem E H8 Hs f).
Qed.

Lemma k_le_body : forall w body X trl k Xk, J1Body w body X -> j1_bytes trl ->
  dec_until 0 (bytes_bits (firstn k (body ++ trl))) [] = Some Xk -> (k <= length body)%nat.
Proof.
  intros w body X trl k Xk (_ & (rem & Hd & _) & _) _ Hu.
  destruct (Nat.le_gt_cases k (length body)) as [L | L]; [exact L|]. exfalso.
  rewrite firstn_app, firstn_all2 in Hu by lia. rewrite bytes_bits_app in Hu.
  unfold dec_until in Hu. unfold dec_stream_rem, dec_stream_from in Hd.
  rewrite (stream_until_none _ _ _ _ _ _ (Decapp.bytes_bits_mod8 _) Hd) in Hu. discriminate.
Qed.

(** THE SURGERY, T = []: the bytes up to the flush point start a J1 frame of the data so far. *)
Theorem frame_T0 : forall f w enc X n Xk, J1Frame f w enc X -> (j1_hlen f <= n)%nat ->
  dec_until 0 (bytes_bits (firstn (n - j1_hlen f) (skipn (j1_hlen f) enc))) [] = Some Xk ->
  exists rest, J1Frame f w (firstn n enc ++ rest) Xk.
Proof.
  intros f w enc X n Xk (Hw & HF) Hn Hu.
  destruct f; cbn [j1_hlen] in Hn, Hu |- *.
  - (* raw *)
    exists fin0. split; [exact Hw|]. rewrite Nat.sub_0_r in Hu. cbn [skipn] in Hu. exact (body_T0 w enc X n Xk HF Hu).
  - (* zlib *)
    destruct HF as (b0 & b1 & body & ad & Hfr & Hb0 & Hb1 & Hok & Hci & HB & Htr).
    hnf in Hfr. subst enc.
    change (skipn 2 ([b0; b1] ++ body ++ be32 ad)) with (body ++ be32 ad) in Hu.
    assert (Hk : (n - 2 <= length body)%nat) by exact (k_le_body w body X (be32 ad) (n - 2) Xk HB (be32_bytes ad) Hu).
    rewrite (firstn_app_le _ _ _ Hk) in Hu.
    destruct n as [|[|n']]; [lia | lia|]. replace (S (S n') - 2)%nat with n' in Hu, Hk by lia.
    exists (fin0 ++ be32 (adler32_z adler_init false Xk)).
    change (firstn (S (S n')) ([b0; b1] ++ body ++ be32 ad)) with ([b0; b1] ++ firstn n' (body ++ be32 ad)).
    rewrite (firstn_app_le _ _ _ Hk).
    split; [exact Hw|].
    exists b0, b1, (firstn n' body ++ fin0), (adler32_z adler_init false Xk).
    split; [hnf; rewrite <- !app_assoc; reflexivity|].
    split; [exact Hb0|]. split; [exact Hb1|]. split; [exact Hok|]. split; [exact Hci|].
    split; [exact (body_T0 w body X n' Xk HB Hu) | reflexivity].
  - (* gzip *)
    destruct HF as (hd & body & Henc & Hhd & Hhb & HB). subst enc.
    set (trl := zr_le32 (crc32_z zr_crc_init false 0 X) ++ zr_le32 (zlen X)) in *.
    assert (Hpre : length ([31; 139; 8; 0] ++ hd) = 10%nat) by (rewrite length_app, Hhd; reflexivity).
    assert (Hsk : skipn 10 ([31; 139; 8; 0] ++ hd ++ body ++ trl) = body ++ trl).
    { rewrite app_assoc, skipn_app, Hpre, Nat.sub_diag, skipn_all2 by (rewrite Hpre; lia). reflexivity. }
    rewrite Hsk in Hu.
    assert (Htb : j1_bytes trl) by (unfold trl, j1_bytes; apply Forall_app; split; apply le32_bytes).
    assert (Hk : (n - 10 <= length body)%nat) by exact (k_le_body w body X trl (n - 10) Xk HB Htb Hu).
    rewrite (firstn_app_le _ _ _ Hk) in Hu.
    exists (fin0 ++ zr_le32 (crc32_z zr_crc_init false 0 Xk) ++ zr_le32 (zlen Xk)).
    assert (Hfi : firstn n ([31; 139; 8; 0] ++ hd ++ body ++ trl)
                  = ([31; 139; 8; 0] ++ hd) ++ firstn (n - 10) (body ++ trl)).
    { rewrite app_assoc, firstn_app, Hpre, firstn_all2 by (rewrite Hpre; lia). reflexivity. }
    rewrite Hfi, (firstn_app_le _ _ _ Hk).
    split; [exact Hw|].
    exists hd, (firstn (n - 10) body ++ fin0).
    split; [rewrite <- !app_assoc; reflexivity|].
    split; [exact Hhd|]. split; [exact Hhb|]. exact (body_T0 w body X (n - 10) Xk HB Hu).
Qed.

(** ** IH4 at the byte-aligned flush points, from IH2, for any zops *)

Theorem ih4_T0_of_ih2 : forall zo, RtGlueIface.IH2 zo ->
  forall f w enc X iwb s0 ops s u obs outs t n,
    J1Frame f w enc X -> RtGlueIface.rt_iwb_ok f w iwb -> RtLoop.i_init zo iwb = (RtLoop.RZ_OK, s0) ->
    Forall RtGlueIface.harness_iop ops ->
    J1FlushPoint1 f enc n (firstn t X) ->
    (forall B T, bytes_bits (firstn (n - j1_hlen f) (skipn (j1_hlen f) enc)) = B ++ T ->
                 dec_until (length T) (B ++ T) [] = Some (firstn t X) -> T = []) ->
    RtGlueIface.ifed ops = firstn n enc -> RtGlueIface.irun zo s0 [] ops = (s, u, obs, outs) ->
    RtGlueIface.ifeed_ok zo s0 ops -> (length outs <= t)%nat.
Proof.
  intros zo H2 f w enc X iwb s0 ops s u obs outs t n HJ Hrt Hi0 Hops HFP HT0 Hfed Hrun Hfd.
  destruct HFP as (Hn & B & T & Hbits & Hdec & _).
  pose proof (HT0 B T Hbits Hdec) as ET. subst T. rewrite app_nil_r in Hbits, Hdec. rewrite <- Hbits in Hdec.
  destruct (frame_T0 f w enc X n (firstn t X) HJ Hn Hdec) as [rest HJ2].
  destruct (H2 f w (firstn n enc ++ rest) (firstn t X) iwb s0 ops s u obs outs HJ2 Hrt Hi0 Hops
              ltac:(exists rest; rewrite Hfed; reflexivity) Hrun Hfd) as (_ & [y Hy] & _).
  apply (f_equal (@length Z)) in Hy. rewrite length_app, length_firstn in Hy. lia.
Qed.

End RtBudS.
