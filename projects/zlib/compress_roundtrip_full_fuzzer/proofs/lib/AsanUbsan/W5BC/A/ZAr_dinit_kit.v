(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5BR B carry, first pass (mmap-port           ,                     ): W5AC/A/ZAr_dinit_kit.v md5
  *)
(** * W5BC.A.ZAr_dinit_kit — the image-free pieces of deflateInit2_'s walks on the ASan round-trip image at every
      setting (mmap-port,           ; the ASan carry's deflate gap classes 1 + 2, road (B), step 3)

    - the stream's private cells as the caller leaves them: zalloc / zfree = [al_zalloc_init] / [al_zfree_init]
      ([zs_rawR]; msg cleared: [zs_rawRJ]), the RT_iface words of W5AR/A/Zr_dinit_ifaceAR;
    - deflateInit2_'s 176-byte frame ([dfr_frame], gzio's Zg_dinitGA.diA_frame);
    - the symbolic-geometry arithmetic of the walks: [sw_shl1] / [sw_shl128] / [sw_shl64] / [hshift_magic] (the sllw /
      mul-171 forms of w_size, hash_size, lit_bufsize and hash_shift),                                 (image-free);
    - [arm_flag1]: deflateInit2_'s a6 after the windowBits arms (1 only at the zlib wrap).
    NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Arr
  ubsan_halts.Lib.Bytes.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.P.Z_dinit_kit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5B.A.Zlib_iface.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import Asan.W5AR.P.ZAr_dinit_model.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BR.A.Zr_dinit_ifaceAR.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import AsanUbsan.W5BC.ZAllocator.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(** the stream's 112 bytes with the allocator's words (offsets 64 / 72), opaque 0 (80) *)
Definition zs_rawR {ALLOC : allocator} (ni ai ti no ao to : Z) (p1 p2 : list byte) (jmsg jstate dt : word) (p3 : list
  byte) (adl resv : word)
    : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 jmsg; C8 jstate; C8 (wz al_zalloc_init); C8 (wz al_zfree_init); C8 (wz 0); C4
    dt;
                                     CB 4 p3; C8 adl; C8 resv].

(** ... after deflateInit2_'s [strm->msg = Z_NULL] (offset 48) *)
Definition zs_rawRJ {ALLOC : allocator} (ni ai ti no ao to : Z) (p1 p2 : list byte) (jstate dt : word) (p3 : list byte)
  (adl resv : word)
    : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 jstate; C8 (wz ZG_ZALLOC); C8 (wz ZG_ZFREE); C8 (wz 0); C4 dt;
                                     CB 4 p3; C8 adl; C8 resv].

(** ... after [strm->state = s] (offset 56) *)
Definition zs_rawRA {ALLOC : allocator} (As ni ai ti no ao to : Z) (p1 p2 : list byte) (dt : word) (p3 : list byte) (adl
  resv : word)
    : list cell :=
  zs_pub ni ai ti no ao to p1 p2 ++ [C8 (wz 0); C8 (wz As); C8 (wz ZG_ZALLOC); C8 (wz ZG_ZFREE); C8 (wz 0); C4 dt;
                                     CB 4 p3; C8 adl; C8 resv].

(** the return address of its first allocation *)
Definition DI_RA1R : Z := (SymAddr.symaddr (Symbols.AsanUbsan.s_deflateInit2_ + 0x1d4)).

(** B: deflateInit2_'s [if (windowBits == 8) windowBits = 9] runs before the state's zalloc, so the window register
    (s6) holds the fixed value at the call (A fixes it after the call, in W5AC/A/Zr_dinitAR_w2) *)
Definition w9R (w : Z) : Z := if w =? 8 then 9 else w.

(** deflateInit2_'s frame: five scratch words (0 .. 32), strategy / level / memLevel / strm (40 .. 64), the saves *)
Definition dfr_frame (j0 j1 j2 j3 j4 : list byte) (v40 v48 v56 v64 : word)
    (s11 s10 s9 s8 s7 s6 s5 s4 s3 s2 s1 s0 ra : word) : list cell :=
  [CB 8 j0; CB 8 j1; CB 8 j2; CB 8 j3; CB 8 j4; C8 v40; C8 v48; C8 v56; C8 v64;
   C8 s11; C8 s10; C8 s9; C8 s8; C8 s7; C8 s6; C8 s5; C8 s4; C8 s3; C8 s2; C8 s1; C8 s0; C8 ra].

(** the state's first 212 bytes as ZALLOC leaves them (gzio's Zg_dinitGA.diA0, P/Z_dinit_kit's junk views) *)
Definition diR0 (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz (swrap32 (init_u32 g 8 0))); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (init_u64 g 24 0)); C8 pPO;
   C8 (wz (init_u64 g 40 0)); C4 (wz (swrap32 (init_u32 g 48 0))); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0));
   C1 (Z_to_bv 8 (init_u8 g 72 0)); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz (init_u32 g 80 0));
   C4 (wz (init_u32 g 84 0)); C4 (wz (init_u32 g 88 0)); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP;
   C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz (init_u32 g 132 0)); C4 (wz (init_u32 g 136 0)); C4 (wz (init_u32 g 140 0));
   C4 (wz (init_u32 g 144 0)); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0));
   C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0));
   C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0));
   C4 (wz (swrap32 (init_u32 g 196 0))); C4 (wz (swrap32 (init_u32 g 200 0))); C4 (wz (init_u32 g 204 0));
   C4 (wz (swrap32 (init_u32 g 208 0)))].

(** ... after deflateInit2_'s first stores (gzio's diA2 at any wrap / window / memory level): status INIT_STATE (42),
    wrap, w_size / w_bits / w_mask, hash_size / hash_bits / hash_mask / hash_shift *)
Definition diR2 (wr wb ml : Z) (g : Z -> Z) (jks : list byte) (pS pPB pPO pGZ pW pP pH : word) : list cell :=
  [C8 pS; C4 (wz 42); CB 4 (jp jks 12 4); C8 pPB; C8 (wz (init_u64 g 24 0)); C8 pPO;
   C8 (wz (init_u64 g 40 0)); C4 (wz wr); CB 4 (jp jks 52 4); C8 pGZ; C8 (wz (init_u64 g 64 0));
   C1 (Z_to_bv 8 (init_u8 g 72 0)); CB 3 (jp jks 73 3); C4 (wz (swrap32 (init_u32 g 76 0))); C4 (wz (Z.shiftl 1 wb));
   C4 (wz wb); C4 (wz (Z.shiftl 1 wb + -1)); CB 4 (jp jks 92 4); C8 pW; C8 (wz (init_u64 g 104 0)); C8 pP;
   C8 pH; C4 (wz (init_u32 g 128 0)); C4 (wz (Z.shiftl 1 (ml + 7))); C4 (wz (ml + 7)); C4 (wz (Z.shiftl 1 (ml + 7) + -1));
   C4 (wz ((ml + 7 + 3 - 1) / 3)); CB 4 (jp jks 148 4); C8 (wz (swrap64 (init_u64 g 152 0))); C4 (wz (init_u32 g 160 0));
   C4 (wz (init_u32 g 164 0)); C4 (wz (swrap32 (init_u32 g 168 0))); C4 (wz (init_u32 g 172 0)); C4 (wz (init_u32 g 176 0));
   C4 (wz (init_u32 g 180 0)); C4 (wz (init_u32 g 184 0)); C4 (wz (init_u32 g 188 0)); C4 (wz (init_u32 g 192 0));
   C4 (wz (swrap32 (init_u32 g 196 0))); C4 (wz (swrap32 (init_u32 g 200 0))); C4 (wz (init_u32 g 204 0));
   C4 (wz (swrap32 (init_u32 g 208 0)))].

(** a6 after the windowBits arms: 1 at the zlib wrap, 0 at raw and gzip *)
Definition arm_flag1 (wba : Z) : Z := if arm_wrap wba =? 1 then 1 else 0.

(** a hypothesis wrapper the walk tactics leave alone (W5A/P/Z_dinit_kit's Box, whose cone holds a red text) *)
Inductive BoxR (P : Prop) : Prop := boxR : P -> BoxR P.
Lemma unboxR : forall P : Prop, BoxR P -> P.
Proof. intros P [H]. exact H. Qed.

Lemma Zland7_mod8R : forall a, a mod 8 = 0 -> Z.land a 7 = 0.
Proof. intros a H. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. change (2 ^ 3) with 8. exact H. Qed.

Lemma pow_rngR : forall a lo hi, lo <= a <= hi -> 0 <= lo -> 2 ^ lo <= 2 ^ a <= 2 ^ hi.
Proof. intros a lo hi H H0. split; apply Z.pow_le_mono_r; lia. Qed.

Lemma sw_shlR : forall c k, 0 <= c -> 0 <= k < 32 -> Z.shiftl c k < 2 ^ 31 ->
  bv_swrap 32 (Z.shiftl c (k mod 32)) = Z.shiftl c k.
Proof.
  intros c k Hc Hk Hl. rewrite Z.mod_small by lia. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32 / 2) with (2 ^ 31). pose proof (proj2 (Z.shiftl_nonneg c k) Hc). lia.
Qed.

Lemma sw_shl1R : forall wb, 0 <= wb <= 15 -> bv_swrap 32 (Z.shiftl 1 (wb mod 32)) = Z.shiftl 1 wb.
Proof.
  intros wb H. apply sw_shlR; [lia| lia|]. rewrite Z.shiftl_1_l. pose proof (pow_rngR wb 0 15 ltac:(lia) ltac:(lia)) as X.
  change (2 ^ 15) with 32768 in X. change (2 ^ 31) with 2147483648. lia.
Qed.

Lemma sw_shl_cR : forall c e ml, c = 2 ^ e -> 0 <= e <= 7 -> 0 <= ml <= 9 ->
  bv_swrap 32 (Z.shiftl c (ml mod 32)) = Z.shiftl 1 (ml + e).
Proof.
  intros c e ml Ec He Hm. rewrite sw_shlR.
  - rewrite Ec, Z.shiftl_mul_pow2, Z.shiftl_1_l, Z.pow_add_r by lia. lia.
  - rewrite Ec. apply Z.pow_nonneg. lia.
  - lia.
  - rewrite Ec, Z.shiftl_mul_pow2, <- Z.pow_add_r by lia. pose proof (pow_rngR (e + ml) 0 16 ltac:(lia) ltac:(lia)) as X.
    change (2 ^ 16) with 65536 in X. change (2 ^ 31) with 2147483648. lia.
Qed.

Lemma sw_shl128R : forall ml, 0 <= ml <= 9 -> bv_swrap 32 (Z.shiftl 128 (ml mod 32)) = Z.shiftl 1 (ml + 7).
Proof. intros ml H. apply (sw_shl_cR 128 7 ml); [reflexivity| lia| lia]. Qed.

Lemma sw_shl64R : forall ml, 0 <= ml <= 9 -> bv_swrap 32 (Z.shiftl 64 (ml mod 32)) = Z.shiftl 1 (ml + 6).
Proof. intros ml H. apply (sw_shl_cR 64 6 ml); [reflexivity| lia| lia]. Qed.

Lemma hshift_magicR : forall ml, 1 <= ml <= 9 ->
  Z.shiftr (Z.land (Z.land (ml + 9) 255 * 171) 18446744073709551615) 9 = (ml + 7 + 3 - 1) / 3.
Proof.
  intros ml H.
  assert (ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) as C by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma swrap32_small : forall z, - 2 ^ 31 <= z < 2 ^ 31 -> bv_swrap 32 z = z.
Proof.
  intros z H. apply bv_swrap_small. unfold bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32 / 2) with (2 ^ 31). lia.
Qed.

(** deflateInit2_'s [windowBits & ~7] (andi a2, a3, -8) at the windows it accepts *)
Lemma land_m8R : forall w, 8 <= w <= 15 -> Z.land w 18446744073709551608 = 8.
Proof.
  intros w H.
  assert (w = 8 \/ w = 9 \/ w = 10 \/ w = 11 \/ w = 12 \/ w = 13 \/ w = 14 \/ w = 15) as C by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->| ->]]]]]]]; reflexivity.
Qed.

(** [(windowBits != 8) | (wrap == 1)] (sltu / or at        ) is 1 at the accepted (window, flag) pairs *)
Lemma lor_w8R : forall w f, 8 <= w <= 15 -> (f = 0 \/ f = 1) -> (w = 8 -> f = 1) -> Z.lor (Z.b2z (0 <? w + -8)) f = 1.
Proof.
  intros w f Hw Hf H8. destruct (Z.eqb_spec w 8) as [E | E].
  - subst w. rewrite (H8 eq_refl). reflexivity.
  - replace (0 <? w + -8) with true by (symmetry; apply Z.ltb_lt; lia). destruct Hf as [-> | ->]; reflexivity.
Qed.

(** pending_buf_size (slli 2) and sym_end (slli 1; add; addi -3), in the model's forms (RefDeflSafeI5b's
    [lit_bufsize * 4] and [(lit_bufsize - 1) * 3]) *)
Lemma shl2_mul4R : forall x, Z.shiftl x 2 = x * 4.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.
Lemma shl1_symR : forall x, Z.shiftl x 1 + x + -3 = (x - 1) * 3.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

(** deflateReset's head index (lw; addi -1; slli 32; srli 31 / srli 32; slli 1) *)
Lemma idx_srl31R : forall x, 0 <= x < 2 ^ 31 -> Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 31 = 2 * x.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; change (2 ^ 64) with 18446744073709551616; lia).
  rewrite Z.shiftr_div_pow2 by lia. change (2 ^ 32) with (2 * 2 ^ 31). rewrite Z.mul_assoc.
  rewrite Z.div_mul by (change (2 ^ 31) with 2147483648; lia). lia.
Qed.
Lemma idx_srl32R : forall x, 0 <= x < 2 ^ 31 -> Z.shiftr (Z.land (Z.shiftl x 32) 18446744073709551615) 32 = x.
Proof.
  intros x H. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
  rewrite Z.shiftl_mul_pow2 by lia. rewrite Z.mod_small by (change (2 ^ 32) with 4294967296; change (2 ^ 64) with 18446744073709551616; lia).
  rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by (change (2 ^ 32) with 4294967296; lia). reflexivity.
Qed.
Lemma land_ones32R : forall x, 0 <= x < 2 ^ 32 -> Z.land x 4294967295 = x.
Proof. intros x H. change 4294967295 with (Z.ones 32). rewrite Z.land_ones by lia. apply Z.mod_small. exact H. Qed.
Lemma shl1_twiceR : forall x, Z.shiftl x 1 = 2 * x.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. lia. Qed.

Lemma land_ones64R : forall x, Z.land x 18446744073709551615 = x mod 18446744073709551616.
Proof. intros x. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. reflexivity. Qed.

(** the sizes' ranges at the accepted settings *)
Lemma wsAR_range : forall wb, 9 <= wb <= 15 -> 512 <= wsAR wb <= 32768.
Proof.
  intros wb H. unfold wsAR. rewrite Z.shiftl_1_l. pose proof (pow_rngR wb 9 15 ltac:(lia) ltac:(lia)) as X.
  change (2 ^ 9) with 512 in X. change (2 ^ 15) with 32768 in X. exact X.
Qed.

Lemma hsAR_range : forall ml, 1 <= ml <= 9 -> 256 <= hsAR ml <= 65536.
Proof.
  intros ml H. unfold hsAR. rewrite Z.shiftl_1_l. pose proof (pow_rngR (ml + 7) 8 16 ltac:(lia) ltac:(lia)) as X.
  change (2 ^ 8) with 256 in X. change (2 ^ 16) with 65536 in X. exact X.
Qed.

Lemma lbAR_range : forall ml, 1 <= ml <= 9 -> 128 <= lbAR ml <= 32768.
Proof.
  intros ml H. unfold lbAR. rewrite Z.shiftl_1_l. pose proof (pow_rngR (ml + 6) 7 15 ltac:(lia) ltac:(lia)) as X.
  change (2 ^ 7) with 128 in X. change (2 ^ 15) with 32768 in X. exact X.
Qed.

Lemma arm_flag1_cases : forall wba, arm_flag1 wba = 0 \/ arm_flag1 wba = 1.
Proof. intros wba. unfold arm_flag1. destruct (arm_wrap wba =? 1); lia. Qed.

Lemma eff_levelAR_range : forall lva, -1 <= lva <= 9 -> 0 <= eff_levelAR lva <= 9.
Proof. intros lva H. unfold eff_levelAR. destruct (Z.eqb_spec lva (-1)); lia. Qed.
