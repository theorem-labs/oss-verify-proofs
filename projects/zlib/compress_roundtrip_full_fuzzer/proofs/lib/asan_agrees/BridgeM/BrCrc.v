(** * BridgeM.BrCrc (        copy for spec/zmodel, R2 B1) — was Bridge.BrCrc — J2-G2 (a): CRC-32, S5 model vs RT model (g-residue,           ).

    S5's deflate [read_buf] at wrap 2 calls [Z.DeflateLz.crc32_upd crc buf = ZC.crc32_model (wrap32 crc) buf]:
    the bitwise byte loop ([crc_step c b = xtn 8 (c xor b)]) between the two 32-bit complements.  RT's [read_buf]
    calls [Spec.PngModel.Checksum.crc32_z_at crc 0 buf], zlib's braided CRC, which [ChecksumThy.crc32_braid_eq]
    shows equal to the table-driven byte loop [crc32_ref] on bytes.  The two byte loops agree by linearity of the
    shift register: [xtn 8 v = (v >> 8) xor xtn 8 (v & 0xff)], which is RT's [crc_word_step].

    Bridge style: EQUALITY of pure functions at the call shape both models use (buffer alignment 0), for byte
    buffers, any incoming check value. *)

From Stdlib Require Import ZArith List Lia Bool Btauto.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel Require ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require plain_halts.Spec.PngModel.Base plain_halts.Spec.PngModel.Checksum plain_halts.Spec.PngModel.ChecksumThy.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.BridgeM Require Import BrAdler.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Local Open Scope Z_scope.

(* S5's checksum file, by its full path ([ZChecksum] alone can name RT's Common/ZChecksum). *)
(* kitfix4 alias stage: Module ZC := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum expanded *)

(* ------------------------------------------------------------------------- *)
(* 1.  The shift register                                                    *)
(* ------------------------------------------------------------------------- *)

Lemma xt_xtime : forall c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.xt c = Checksum.xtime c.
Proof.
  intros c. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.xt, Checksum.xtime, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.POLY, Checksum.POLY.
  destruct (Z.odd c); [reflexivity | apply Z.lxor_0_r].
Qed.

Lemma xtn_xtimes : forall n c, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.xtn n c = Checksum.xtimes n c.
Proof.
  induction n as [|n IH]; intros c; [reflexivity|].
  cbn [OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.xtn Checksum.xtimes]. rewrite xt_xtime. apply IH.
Qed.

(** [n] even shifts take [w << n] back to [w]. *)
Lemma xtimes_shiftl : forall n w, Checksum.xtimes n (Z.shiftl w (Z.of_nat n)) = w.
Proof.
  induction n as [|n IH]; intros w.
  - cbn [Checksum.xtimes Z.of_nat]. apply Z.shiftl_0_r.
  - cbn [Checksum.xtimes].
    assert (E : Checksum.xtime (Z.shiftl w (Z.of_nat (S n))) = Z.shiftl w (Z.of_nat n)).
    { unfold Checksum.xtime.
      assert (Hodd : Z.odd (Z.shiftl w (Z.of_nat (S n))) = false).
      { rewrite <- Z.bit0_odd. apply Z.shiftl_spec_low. lia. }
      rewrite Hodd.
      rewrite Z.shiftr_shiftl_l by lia. f_equal. lia. }
    rewrite E. apply IH.
Qed.

Lemma split_byte : forall v, v = Z.lxor (Z.land v 255) (Z.shiftl (Z.shiftr v 8) 8).
Proof.
  intros v. apply Z.bits_inj'. intros m Hm.
  rewrite Z.lxor_spec, Z.land_spec.
  change 255 with (Z.ones 8).
  destruct (Z.ltb_spec m 8) as [Hlt|Hge].
  - rewrite Z.shiftl_spec_low by lia. rewrite Z.ones_spec_low by lia. btauto.
  - rewrite Z.shiftl_spec_high by lia. rewrite Z.shiftr_spec by lia.
    rewrite Z.ones_spec_high by lia.
    replace (m - 8 + 8) with m by lia. btauto.
Qed.

Lemma xtn8_word_step : forall v, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.xtn 8 v = Checksum.crc_word_step v.
Proof.
  intros v. rewrite xtn_xtimes.
  rewrite (split_byte v) at 1.
  rewrite ChecksumThy.xtimes_lxor.
  replace (Z.shiftl (Z.shiftr v 8) 8) with (Z.shiftl (Z.shiftr v 8) (Z.of_nat 8)) by reflexivity.
  rewrite xtimes_shiftl.
  unfold Checksum.crc_word_step, Checksum.crc_table, Checksum.crc_e.
  apply Z.lxor_comm.
Qed.

(* ------------------------------------------------------------------------- *)
(* 2.  The byte loops                                                        *)
(* ------------------------------------------------------------------------- *)

Lemma crc_step_byte : forall c b, 0 <= b < 256 -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.crc_step c b = Checksum.crc_byte c b.
Proof.
  intros c b Hb. unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.crc_step. rewrite xtn8_word_step.
  symmetry. apply ChecksumThy.crc_byte_step. exact Hb.
Qed.

Lemma crc_fold_bytes : forall bs c, bytes bs -> OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.crc_fold c bs = Checksum.crc_bytes c bs.
Proof.
  induction bs as [|b bs IH]; intros c Hb; [reflexivity|].
  unfold OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.crc_fold, Checksum.crc_bytes. cbn [fold_left].
  rewrite crc_step_byte by (apply Hb; left; reflexivity).
  exact (IH _ (fun x Hx => Hb x (or_intror Hx))).
Qed.

(** The pre-conditioning: S5 complements the 32-bit-masked value, RT the low 32 bits of the complement. *)
Lemma crc_init_eq : forall a, Z.lxor (wrap32 a) OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.MASK32 = Base.u32 (Z.lnot a).
Proof.
  intros a. rewrite ChecksumThy.u32_lnot_lxor.
  unfold wrap32, Base.u32, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.MASK32.
  change 4294967295 with (Z.ones 32) at 1.
  rewrite Z.land_ones by lia.
  reflexivity.
Qed.

(* ------------------------------------------------------------------------- *)
(* 3.  The pair                                                              *)
(* ------------------------------------------------------------------------- *)

Theorem br_crc32_upd : forall a bs,
  bytes bs -> DeflateLz.crc32_upd a bs = Checksum.crc32_z_at a 0 bs.
Proof.
  intros a bs Hb.
  rewrite (ChecksumThy.crc32_braid_eq a 0 bs Hb).
  unfold DeflateLz.crc32_upd, OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.asan_agrees.ZlibSpec.zmodel.ZChecksum.crc32_model, Checksum.crc32_ref.
  rewrite crc_init_eq, crc_fold_bytes by exact Hb.
  reflexivity.
Qed.

(** The gzip header's reset value: S5's [crc32_init] is RT's [crc32_z 0 true 0 []]. *)
Lemma br_crc32_init : DeflateLz.crc32_init = Checksum.crc32_z 0 true 0 [].
Proof. reflexivity. Qed.
