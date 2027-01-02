(* W5W (                  , the UBSan bridge, my gzip-header family). NEW: the U twin of        's                    
   crc32 calls for inflate's gzip arms on the 1.3.1 UBSan round-trip image (ZL2W/RtImageU), over the U crc32 contract
   W5W/GzUW/UCrc_top.crc32_specU (live GzUW's gzio-UBSan walk moved by                  ), in adler32_call's shape
   (the model arguments first, len an argument). Also: map_unsigned_bytes (image-free) and lxor_ones64 (the value of
   `not`, which UBSan's pointer-overflow guards use). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Arr.
Require Import OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.Z Require Import ZIface ZChecksum DeflateLz.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.ZL2W Require RtImageU.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.
Require OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation usegs := RtImageU.rtu_psegs.
Local Notation wz := (Z_to_bv 64).

Definition Z_CRC32U : Z := OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_kit.Z_CRC32.

(** crc32(crc, B, len) at         over d, len apart (= the list's length); post = adler32_call's shape *)
Lemma crc32_callU : forall (ra sp gp tp t0 t1 t2 s0 s1 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (crc B len lo : Z) (d : list byte),
  0 <= crc < 2^64 -> 0 < B -> B + Z.of_nat (length d) < 2^63 -> Z.of_nat (length d) < 2^32 ->
  bytes_at usegs m B d -> mem_inv usegs m ->
  stk usegs m lo (bv_unsigned sp) -> lo <= bv_unsigned sp - 128 -> bv_unsigned sp < 2^63 -> (B + Z.of_nat (length d) <= lo \/ bv_unsigned sp <= B) ->
  len = Z.of_nat (length d) ->
  evt usegs (OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5V.U.Zg_adler32_iface.adler32_postS ra sp gp tp s0 s1 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 F fc
               (crc32_upd crc (map (fun b : byte => bv_unsigned b) d)) lo m)
    (MS (mkR ra sp gp tp t0 t1 t2 s0 s1 (wz crc) (wz B) (wz len) a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6)
        F (wz Z_CRC32U) fc None m (seg_rom usegs)).
Proof. intros. subst. apply OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib.ubsan_agrees.W5W.GzUW.UCrc_top.crc32_specU; assumption. Qed.

Lemma map_unsigned_bytes : forall l : list Z, Forall (fun b => 0 <= b < 256) l ->
  map (fun b : byte => bv_unsigned b) (map (Z_to_bv 8) l) = l.
Proof.
  induction l as [|a l IH]; intros H; [reflexivity|].
  inversion H as [|? ? Ha Hl]; subst. cbn [map]. rewrite IH by exact Hl. f_equal.
  apply Z_to_bv_small. unfold bv_modulus. cbn. lia.
Qed.

(** `not` on a 64-bit value (xori -1): zs leaves Z.lxor x (2^64 - 1) *)
Lemma lxor_ones64 : forall x, 0 <= x < 2^64 -> Z.lxor x 18446744073709551615 = 18446744073709551615 - x.
Proof.
  intros x Hx. change 18446744073709551615 with (Z.ones 64).
  assert (L0 : Z.ldiff x (Z.ones 64) = 0).
  { destruct (Z.eq_dec x 0) as [->|NZ]; [reflexivity|]. apply Z.ldiff_ones_r_low; [lia|].
    apply (proj1 (Z.log2_lt_pow2 x 64 ltac:(lia))). lia. }
  rewrite (Z.sub_nocarry_ldiff (Z.ones 64) x L0).
  apply Z.bits_inj'. intros n Hn. rewrite Z.lxor_spec, Z.ldiff_spec.
  destruct (Z.lt_ge_cases n 64) as [L|L].
  - rewrite Z.ones_spec_low by lia. destruct (Z.testbit x n); reflexivity.
  - rewrite Z.ones_spec_high by lia.
    assert (Tx : Z.testbit x n = false).
    { destruct (Z.eq_dec x 0) as [->|NZ]; [apply Z.testbit_0_l|]. apply Z.bits_above_log2; [lia|].
      pose proof (proj1 (Z.log2_lt_pow2 x 64 ltac:(lia)) ltac:(lia)). lia. }
    rewrite Tx. reflexivity.
Qed.
