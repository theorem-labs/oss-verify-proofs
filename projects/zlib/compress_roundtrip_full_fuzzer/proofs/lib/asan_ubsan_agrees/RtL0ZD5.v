(** * RtL0ZD5 — D5: level 0's stream is J1's zlib frame at window 15, outright (no cap, no D5d premise).
    DRAFT (              ,           ).

    Level 0 is stored blocks: ZReproL0B.zr_deflate_l0_shape pins the bytes for every input, ZReproL0D's
    block-list induction decodes them with nothing left over, and a stored block passes J1's block check at any
    window (blk_ok_b reads BTYPE 0 and accepts), so D5Blocks holds here by the same induction. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import
  Base Checksum Chunk Bits BwStream Huff DeflateSpec StoredRt.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0 OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0B OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0C OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZReproL0D OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import J1Frame D5Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

(** The body decodes to the payload with nothing left (the stored blocks end on a byte). *)
Lemma zr_l0_body_rem : forall x, Forall (fun b => 0 <= b < 256) x ->
  dec_stream_rem (bytes_bits (zr_stored_body (zr_body_fuel x) x)) = Some (x, []).
Proof.
  intros x Hb.
  unfold dec_stream_rem, dec_stream_from.
  set (bits := bytes_bits (zr_stored_body (zr_body_fuel x) x)).
  rewrite (dec_stream_fuel_indep (S (length bits))
             (Nat.max (zr_body_fuel x) (S (length bits))) bits [])
    by lia.
  unfold bits.
  rewrite (zr_body_dec_fuel (zr_body_fuel x) x []
             (Nat.max (zr_body_fuel x)
                (S (length (bytes_bits (zr_stored_body (zr_body_fuel x) x)))))
             Hb ltac:(unfold zr_body_fuel; lia) (Nat.le_max_l _ _)).
  reflexivity.
Qed.

(** One stored block passes J1's block check at any bound. *)
Lemma zr_blk_ok_stored : forall W last len chunk tail,
  last = 0 \/ last = 1 -> len = zlen chunk -> 0 <= len < 65536 ->
  blk_ok_b W (bytes_bits (zr_stored_hdr last len ++ map u8 chunk) ++ tail) = true.
Proof.
  intros W last len chunk tail Hl Hlen Hr.
  rewrite zr_block_bits by auto.
  rewrite <- app_assoc.
  destruct Hl; subst last; unfold blk_ok_b.
  - change (zwrite 3 0) with [false; false; false]. reflexivity.
  - change (zwrite 3 1) with [true; false; false]. reflexivity.
Qed.

(** The block-list induction, as ZReproL0D.zr_body_dec_fuel walks it. *)
Lemma zr_l0_blocks_fuel : forall f (x : list Z) acc g W,
  Forall (fun b => 0 <= b < 256) x ->
  (Z.to_nat (zlen x / 65535) < f)%nat ->
  (f <= g)%nat ->
  blocks_ok_fuel g W (bytes_bits (zr_stored_body f x)) acc = true.
Proof.
  induction f as [|f IH]; intros x acc g W Hb Hf Hg; [lia|].
  destruct g as [|g]; [lia|].
  pose proof (zlen_nonneg x) as Hxnn.
  cbn [zr_stored_body].
  destruct (Z.leb_spec (zlen x) 65535) as [Hle|Hgt].
  - cbn [blocks_ok_fuel].
    rewrite <- (app_nil_r
      (bytes_bits (zr_stored_hdr 1 (zlen x) ++ map u8 x))).
    rewrite (zr_dec_blk_stored 1 (zlen x) x [] acc
               (or_intror eq_refl) eq_refl ltac:(lia) Hb eq_refl).
    rewrite (zr_blk_ok_stored W 1 (zlen x) x [] (or_intror eq_refl) eq_refl ltac:(lia)).
    reflexivity.
  - assert (Hchunk : zlen (firstn (Z.to_nat 65535) x) = 65535).
    { unfold zlen in *. rewrite length_firstn. lia. }
    cbn [blocks_ok_fuel].
    rewrite app_assoc, bytes_bits_app.
    rewrite (zr_dec_blk_stored 0 65535 (firstn (Z.to_nat 65535) x)
               (bytes_bits (zr_stored_body f (skipn (Z.to_nat 65535) x))) acc
               (or_introl eq_refl) (eq_sym Hchunk) ltac:(lia)
               (zr_forall_firstn _ _ _ Hb)
               (zr_bits_len_mod8 _)).
    rewrite (zr_blk_ok_stored W 0 65535 (firstn (Z.to_nat 65535) x)
               (bytes_bits (zr_stored_body f (skipn (Z.to_nat 65535) x)))
               (or_introl eq_refl) (eq_sym Hchunk) ltac:(lia)).
    cbn [Z.eqb andb].
    assert (Hq : (zlen x - 65535) / 65535 = zlen x / 65535 - 1).
    { replace (zlen x - 65535) with (zlen x + (-1) * 65535) by lia.
      now rewrite Z.div_add by lia. }
    assert (Hqpos : 1 <= zlen x / 65535).
    { replace (zlen x) with (65536 + (zlen x - 65536)) by lia.
      apply Z.div_le_lower_bound; lia. }
    exact (IH (skipn (Z.to_nat 65535) x)
              (acc ++ firstn (Z.to_nat 65535) x) g W
              (zr_forall_skipn _ _ _ Hb)
              ltac:(rewrite zlen_skipn_65535 by lia; rewrite Hq; lia)
              ltac:(lia)).
Qed.

Lemma zr_l0_blocks : forall x, Forall (fun b => 0 <= b < 256) x ->
  D5Blocks (zr_stored_body (zr_body_fuel x) x).
Proof.
  intros x Hb. unfold D5Blocks, blocks_ok_b.
  apply zr_l0_blocks_fuel; [exact Hb | unfold zr_body_fuel; lia |].
  rewrite bytes_bits_length.
  pose proof (zlen_body (zr_body_fuel x) x (Nat.le_refl _)) as Hz.
  unfold zlen at 1 in Hz.
  set (n := length (zr_stored_body (zr_body_fuel x) x)) in *.
  pose proof (zlen_nonneg x) as Hxn.
  pose proof (nblocks_pos x) as Hnb.
  assert (Hd : zlen x / 65535 <= zlen x) by (apply Z.div_le_upper_bound; lia).
  assert (Hq0 : 0 <= zlen x / 65535) by (apply Z.div_pos; lia).
  unfold zr_body_fuel.
  set (q := zlen x / 65535) in *.
  lia.
Qed.

(** Level 0's J1 frame, for every byte input. *)
Theorem zr_l0z_j1 : forall x, Forall (fun b => 0 <= b < 256) x ->
  exists enc, zr_deflate 0 15 x = Some enc /\ J1Frame J1Zlib 15 enc x.
Proof.
  intros x Hb.
  exists (zr_l0_stream x). split; [apply zr_deflate_l0_shape|].
  apply (j1_zlib15_of_parts (zr_l0_stream x) 1 (zr_stored_body (zr_body_fuel x) x)
           (adler32_z adler_init false x) x).
  - unfold ZlibFramed, zr_l0_stream. rewrite (map_u8_id x Hb). unfold adler_init. reflexivity.
  - lia.
  - unfold ZlibHeaderOk.
    assert (H7 : Z.shiftr (u8 120) 4 = 7) by reflexivity.
    split; [reflexivity | split; [rewrite H7; lia | split; reflexivity]].
  - split; [apply zr_body_bytes|]. split.
    + exists []. split; [exact (zr_l0_body_rem x Hb) | cbn; lia].
    + exact (zr_l0_blocks x Hb).
  - reflexivity.
Qed.

(** The common level-face form, for D5's assembly. *)
Theorem zr_l0z_d5face : D5LevelFace 0.
Proof.
  intros x Hx _.
  exists (zr_l0_stream x), (zr_stored_body (zr_body_fuel x) x).
  split; [apply zr_deflate_l0_shape|]. split.
  - exists 120, 1, (adler32_z adler_init false x).
    unfold ZlibFramed, zr_l0_stream. rewrite (map_u8_id x Hx). unfold adler_init. reflexivity.
  - intros _. destruct (zr_l0z_j1 x Hx) as (enc & Ez & HJ).
    rewrite zr_deflate_l0_shape in Ez. injection Ez as <-. exact HJ.
Qed.
