(* U twin of             (                  , R-3's RT slice, by hand: gen_zu_chain's Require rule + the RtBudS wrap). *)
(** * ZL2.Z2FpS — piece (b1) of IH3 (iii): the blocks before a flush point decode strictly (pc-inflate,           ;
          ).

    J1FrameE2.J1FlushPoint2 decodes the m blocks before the flush point with DeflateSpec's lenient [dec_blk]. RT's
    block walk (I3bL1.BsAsmW) reads the strict decode (Gap7Strict.dec_blk_strict) and J1's per-block checks
    ([blk_ok_b]). Here: under J1Frame, the same m blocks decode strictly and pass the checks, read on the flush
    point's own bits B ++ T ([fp_strict]). As ZL2/Z2IH4b.nb_blocks, with I3bL1/J1Strict.dec_blk_strict_j1. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Bits plain_halts.Spec.PngModel.Huff plain_halts.Spec.PngModel.DeflateSpec plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.Chunk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.DeclIface.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZRepro.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import plain_halts.Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Decapp.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1Frame.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1FrameE1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.RtGlueJ1.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.J1FrameE2.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.Z2IH4a.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.ZL2.Z2IH4b.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.UB.I3bL1.J1Strict.
Import ListNotations.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.plain_halts.UB.RtBud.
Section RtBudS.
Context `{rtbud_inst__ : RtBud}.
Let rtbud_ge__ := @rt_bud_ge rtbud_inst__.


(** m non-final blocks, decoded strictly. *)
Fixpoint dec_nb_strict (m : nat) (bits : list bool) (acc : list Z) : option (list bool * list Z) :=
  match m with
  | O => Some (bits, acc)
  | S m' =>
      match dec_blk_strict bits acc with
      | Some (false, acc', rem) => dec_nb_strict m' rem acc'
      | _ => None
      end
  end.

(** J1's per-block checks over m non-final blocks. *)
Fixpoint blocks_ok_nb (m : nat) (W : Z) (bits : list bool) (acc : list Z) : bool :=
  match m with
  | O => true
  | S m' =>
      match dec_blk bits acc with
      | Some (false, acc', rem) => blk_ok_b W bits && blocks_ok_nb m' W rem acc'
      | _ => false
      end
  end.

Lemma nb_strict : forall m W bits acc T Xk R g, (length R mod 8 = 0)%nat ->
  dec_nb m bits acc = Some (T, Xk) -> blocks_ok_fuel g W (bits ++ R) acc = true ->
  dec_nb_strict m bits acc = Some (T, Xk) /\ blocks_ok_nb m W bits acc = true.
Proof.
  induction m as [|m IH]; intros W bits acc T Xk R g H8 Hn Ho; cbn [dec_nb] in Hn.
  - injection Hn as <- <-. split; reflexivity.
  - destruct (dec_blk bits acc) as [[[fin acc1] r]|] eqn:Eb; [|discriminate]. destruct fin; [discriminate|].
    destruct g as [|g]; [discriminate|]. cbn [blocks_ok_fuel] in Ho.
    rewrite (Decapp.dec_blk_app _ R _ _ _ _ H8 Eb) in Ho. apply andb_true_iff in Ho as [Ho1 Ho2].
    rewrite (blk_ok_app W bits R _ _ _ _ H8 Eb) in Ho1.
    destruct (IH W r acc1 T Xk R g H8 Hn Ho2) as (S1 & S2).
    cbn [dec_nb_strict blocks_ok_nb].
    rewrite (J1Strict.dec_blk_strict_j1 W bits acc _ Eb Ho1), Eb. cbv beta iota.
    rewrite Ho1. split; [exact S1 | exact S2].
Qed.

(** The body of a J1 frame: its first k bytes start with m blocks that decode strictly. *)
Lemma body_strict : forall w body X k B T m Xk, J1Body w body X ->
  bytes_bits (firstn k body) = B ++ T -> dec_nb m (B ++ T) [] = Some (T, Xk) ->
  dec_nb_strict m (B ++ T) [] = Some (T, Xk) /\ blocks_ok_nb m (2 ^ j1_weff w) (B ++ T) [] = true.
Proof.
  intros w body X k B T m Xk (_ & _ & Ho) Hbits Hn.
  unfold blocks_ok_b in Ho.
  assert (Eb : bytes_bits body = (B ++ T) ++ bytes_bits (skipn k body))
    by (rewrite <- Hbits, <- bytes_bits_app, firstn_skipn; reflexivity).
  rewrite Eb in Ho.
  exact (nb_strict m _ (B ++ T) [] T Xk (bytes_bits (skipn k body)) _ (Decapp.bytes_bits_mod8 _) Hn Ho).
Qed.

(** Every J1FlushPoint2 of a J1 frame: its m blocks decode strictly and pass J1's checks. *)
Theorem fp_strict : forall f w enc X n Xk B T m, J1Frame f w enc X -> (j1_hlen f <= n)%nat ->
  bytes_bits (firstn (n - j1_hlen f) (skipn (j1_hlen f) enc)) = B ++ T ->
  dec_nb m (B ++ T) [] = Some (T, Xk) -> (length T <= 10)%nat ->
  dec_nb_strict m (B ++ T) [] = Some (T, Xk) /\ blocks_ok_nb m (2 ^ j1_weff w) (B ++ T) [] = true.
Proof.
  intros f w enc X n Xk B T m (Hw & HF) Hn Hbits Hnb HT.
  destruct f; cbn [j1_hlen] in Hn, Hbits.
  - (* raw *)
    rewrite Nat.sub_0_r in Hbits. cbn [skipn] in Hbits.
    exact (body_strict w enc X n B T m Xk HF Hbits Hnb).
  - (* zlib *)
    destruct HF as (b0 & b1 & body & ad & Hfr & Hb0 & Hb1 & Hok & Hci & HB & Htr).
    hnf in Hfr. subst enc.
    change (skipn 2 ([b0; b1] ++ body ++ be32 ad)) with (body ++ be32 ad) in Hbits.
    assert (Hk : (n - 2 <= length body)%nat)
      by exact (k_le_body2 w body X (be32 ad) (n - 2) B T m Xk HB ltac:(cbn; lia) Hbits Hnb HT).
    rewrite (firstn_app_le _ _ _ Hk) in Hbits.
    exact (body_strict w body X (n - 2) B T m Xk HB Hbits Hnb).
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
    exact (body_strict w body X (n - 10) B T m Xk HB Hbits Hnb).
Qed.

End RtBudS.
