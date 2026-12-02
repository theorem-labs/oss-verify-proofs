(** * ZL2.D5Frame — D5's frame glue, level-independent. DRAFT (              ,           ).

    The per-level faces (RtL<L>ZClose28 for 4..9, RtL<N>ZCap28 for 1..3, ZReproL0B / ZReproL0D for 0) give, for
    [zr_deflate L 15 x = Some enc]: the zlib frame [enc = [b0; b1] ++ body ++ be32 ad], the header clauses, the
    trailer, the byte ranges and the STRICT decode of the body with fewer than 8 bits left. J1's zlib arm asks for
    the same facts in its own spelling, plus [blocks_ok_b 32768] over the body (mmap-port's D5d), which this file
    leaves as the named premise [D5Blocks]. *)

From Stdlib Require Import ZArith List Lia Bool Arith.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Spec.PngModel Require Import Base Bits Huff DeflateSpec Checksum Chunk.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.DeclIface OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZRepro OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.Gap7Strict.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_ubsan_agrees.ZL2 Require Import J1Frame.
Import ListNotations.
Import SymbolIdDeclIface.
Local Open Scope Z_scope.

(** D5d's one fact about a body: every block checked at J1's window 15 bound, 2 ^ 15. *)
Definition D5Blocks (body : list Z) : Prop := blocks_ok_b 32768 (bytes_bits body) = true.

(** D5d's fact for one level: the body of every stream [zr_deflate L 15] writes for an input under the cap. *)
Definition D5BlocksL (L : Z) : Prop :=
  forall x enc b0 b1 body ad,
    Forall (fun b => 0 <= b < 256) x -> zlen x <= 2 ^ 28 ->
    zr_deflate L 15 x = Some enc -> ZlibFramed enc b0 b1 body ad -> D5Blocks body.

(** What each level file proves: [zr_deflate L 15] succeeds, and its stream is J1's zlib frame at window 15 once
    D5d's blocks fact holds for its body. *)
Definition D5LevelFace (L : Z) : Prop :=
  forall x, Forall (fun b => 0 <= b < 256) x -> zlen x <= 2 ^ 28 ->
    exists enc body,
      zr_deflate L 15 x = Some enc
      /\ (exists b0 b1 ad, ZlibFramed enc b0 b1 body ad)
      /\ (D5Blocks body -> J1Frame J1Zlib 15 enc x).

(** A level face and that level's blocks fact give J1's frame outright. *)
Lemma d5_level_j1 : forall L, D5LevelFace L -> D5BlocksL L ->
  forall x, Forall (fun b => 0 <= b < 256) x -> zlen x <= 2 ^ 28 ->
    exists enc, zr_deflate L 15 x = Some enc /\ J1Frame J1Zlib 15 enc x.
Proof.
  intros L HF HB x Hx Hcap.
  destruct (HF x Hx Hcap) as (enc & body & Ez & (b0 & b1 & ad & HZ) & HJ).
  exists enc. split; [exact Ez|]. exact (HJ (HB x enc b0 b1 body ad Hx Hcap Ez HZ)).
Qed.

(** The strict decode (Gap7Strict) is J1Body's decode, at the same value and remainder. *)
Lemma j1_body_15_of_strict : forall body X,
  Forall (fun b => 0 <= b < 256) body ->
  (exists rem, dec_stream_from_strict (bytes_bits body) [] = Some (X, rem) /\ (length rem < 8)%nat) ->
  D5Blocks body ->
  J1Body 15 body X.
Proof.
  intros body X Hb (rem & Hs & Hr) Hk.
  split; [exact Hb|]. split.
  - exists rem. split; [|exact Hr].
    unfold dec_stream_rem. exact (dec_stream_from_strict_weaken _ _ _ _ Hs).
  - exact Hk.
Qed.

(** J1's zlib arm at window 15 from the frame's parts: CMF 120 is deflate with CINFO 7 = j1_weff 15 - 8. *)
Lemma j1_zlib15_of_parts : forall enc b1 body ad X,
  ZlibFramed enc 120 b1 body ad ->
  0 <= b1 < 256 ->
  ZlibHeaderOk 120 b1 ->
  J1Body 15 body X ->
  TrailerMatchesPayload ad X ->
  J1Frame J1Zlib 15 enc X.
Proof.
  intros enc b1 body ad X HF Hb1 HH HJ HT.
  split; [unfold j1_window_ok; lia|].
  exists 120, b1, body, ad.
  refine (conj HF (conj _ (conj Hb1 (conj HH (conj _ (conj HJ HT)))))).
  - lia.
  - reflexivity.
Qed.

(** The second header byte is a byte when the stream is. *)
Lemma zlib_framed_b1_byte : forall enc b0 b1 body ad,
  ZlibFramed enc b0 b1 body ad -> Forall (fun b => 0 <= b < 256) enc -> 0 <= b1 < 256.
Proof.
  intros enc b0 b1 body ad HF Henc.
  rewrite Forall_forall in Henc. apply Henc. rewrite HF.
  apply in_or_app. left. right. left. reflexivity.
Qed.

Lemma d5_app_eq_len : forall (l1 l2 l3 l4 : list Z),
  length l1 = length l3 -> l1 ++ l2 = l3 ++ l4 -> l1 = l3.
Proof.
  induction l1 as [|a l1 IH]; intros l2 l3 l4 HL HE; destruct l3 as [|b l3]; cbn in *;
    try discriminate HL; try reflexivity.
  injection HE as Eab HE. subst b. f_equal. exact (IH l2 l3 l4 ltac:(lia) HE).
Qed.

(** One stream has one zlib frame: the header bytes and the body are determined (the trailer bytes are too, but
    [be32] is not injective off 32 bits, so [ad] is not). *)
Lemma zlib_framed_body_eq : forall enc b0 b1 body ad b0' b1' body' ad',
  ZlibFramed enc b0 b1 body ad -> ZlibFramed enc b0' b1' body' ad' ->
  b0 = b0' /\ b1 = b1' /\ body = body'.
Proof.
  unfold ZlibFramed. intros enc b0 b1 body ad b0' b1' body' ad' H1 H2.
  rewrite H1 in H2. cbn [app] in H2. injection H2 as E0 E1 E.
  split; [exact E0|]. split; [exact E1|].
  pose proof (f_equal (@length Z) E) as EL.
  rewrite !length_app in EL. unfold be32 in EL. cbn [length] in EL.
  exact (d5_app_eq_len body (be32 ad) body' (be32 ad') ltac:(lia) E).
Qed.

(** A stream that starts with 120 has CMF 120. *)
Lemma zlib_framed_b0_120 : forall enc b0 b1 body ad rest,
  ZlibFramed enc b0 b1 body ad -> enc = 120 :: rest -> b0 = 120.
Proof.
  intros enc b0 b1 body ad rest HF E. rewrite HF in E. cbn [app] in E. injection E as E0 _. exact E0.
Qed.

(** compress2's level -1 is level 6: deflateInit2 maps Z_DEFAULT_COMPRESSION first. *)
Lemma zr_deflate_m1_6 : forall x, zr_deflate (-1) 15 x = zr_deflate 6 15 x.
Proof. intro x. reflexivity. Qed.
