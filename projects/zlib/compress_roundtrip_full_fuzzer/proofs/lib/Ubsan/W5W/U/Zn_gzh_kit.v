(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* W5W (                  , the UBSan bridge, my gzip-header family):        's W5N/P/Zn_gzh_kit.v md5                                  on the 1.3.1 UBSan round-trip image (ZL2W/RtImageU) by                      SLOOP dropped, the rest verbatim over usegs *)
(* W5N (                  , N6: gzip and auto-detect). NEW. A kit for inflate's gzip header arms on rt292:
   - SLOOP: ILOOPg with s3 free (NAME / COMMENT's scan loop holds the byte it read in s3; inflate reloads s3 = 16209
     from its frame at +72 after the loop);
   - iin_slice_bytes: the input's bytes next .. next + k as a bytes_at (crc32 over a name / comment / extra field);
   - scan_step: Z/InflateArms.scan_zero's step, named, and scan_range (the scan takes 1 .. have bytes). *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Lib.Tac ubsan_halts.Lib.Image
  ubsan_halts.Lib.ZBridge ubsan_halts.Lib.Arr.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5U.U.Z_dview.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_ikit.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Z_infl_defs2.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.W5W.U.Zg_infl_pure.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require Import ubsan_halts.Z.ZIface
  ubsan_halts.Z.InflateState ubsan_halts.Z.InflateArms.
From OSSVerify.Proofs.zlib.compress_roundtrip_full_fuzzer.lib Require ubsan_halts.ZL2W.RtImageU.
Local Notation usegs := RtImageU.rtu_psegs.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

(*         (U): SLOOP / SLOOP_intro dropped: the plain register shape; the U walks state their loops on ILOOPh *)

Lemma iin_slice_bytes : forall m X a k, iin m X -> 0 <= a -> 0 <= k -> a + k <= arr_len (ix_input X) ->
  bytes_at usegs m (il_NI (ix_L X) + a) (map (Z_to_bv 8) (arr_slice (ix_input X) a k)).
Proof.
  intros m X a k H Ha Hk Hak. unfold iin, u8ro in H.
  rewrite <- (av8_sub (ix_input X) (arr_len (ix_input X)) a k) by lia.
  rewrite <- (firstn_skipn (Z.to_nat a) (av8 (ix_input X) (arr_len (ix_input X)))) in H. apply bytes_at_app in H. destruct H as [_ H].
  rewrite length_firstn, av8_length, Nat.min_l in H by lia.
  rewrite <- (firstn_skipn (Z.to_nat k) (skipn _ _)) in H. apply bytes_at_app in H. destruct H as [H _].
  replace (il_NI (ix_L X) + a) with (il_NI (ix_L X) + Z.of_nat (Z.to_nat a)) by lia. exact H.
Qed.

Lemma bv8_lit : forall v, 0 <= v < 256 -> bv_unsigned (Z_to_bv 8 v) = v.
Proof. intros v Hv. apply Z_to_bv_small. unfold bv_modulus. cbn. lia. Qed.

(** a flag bit, and the bits of flags' byte 1 that lbu 25(s9) reads (FHCRC 0x200, FNAME 0x800, FCOMMENT 0x1000) *)
Lemma land_pow2 : forall x b, 0 <= b -> Z.land x (2^b) = if Z.testbit x b then 2^b else 0.
Proof.
  intros x b Hb. apply Z.bits_inj'. intros n Hn. rewrite Z.land_spec, Z.pow2_bits_eqb by lia.
  destruct (Z.testbit x b) eqn:T; cbv iota.
  - rewrite Z.pow2_bits_eqb by lia. destruct (Z.eqb_spec b n) as [->|NE]; [rewrite T; reflexivity| apply Bool.andb_false_r].
  - rewrite Z.testbit_0_l. destruct (Z.eqb_spec b n) as [->|NE]; [rewrite T; reflexivity| apply Bool.andb_false_r].
Qed.

Lemma land_pow2' : forall x b p, 0 <= b -> p = 2^b -> Z.land x p = if Z.testbit x b then p else 0.
Proof. intros x b p Hb ->. apply land_pow2. exact Hb. Qed.

Lemma byte1_land : forall f b p, 0 <= f < 2^16 -> 0 <= b < 8 -> p = 2^b ->
  Z.land (bv_unsigned (Z_to_bv 8 (Z.shiftr f 8))) p = if Z.testbit f (b + 8) then p else 0.
Proof.
  intros f b p Hf Hb ->.
  assert (E : bv_unsigned (Z_to_bv 8 (Z.shiftr f 8)) = Z.shiftr f 8).
  { apply Z_to_bv_small. unfold bv_modulus. cbn. rewrite Z.shiftr_div_pow2 by lia.
    split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  rewrite E, land_pow2 by lia. rewrite Z.shiftr_spec by lia. reflexivity.
Qed.

(** the byte-1 test as the full flags test, for rewriting the machine's value *)
Lemma byte1_eq : forall f b p q, 0 <= f < 2^16 -> 0 <= b < 8 -> p = 2^b -> q = 2^(b + 8) ->
  Z.land (bv_unsigned (Z_to_bv 8 (Z.shiftr f 8))) p = if Z.land f q =? 0 then 0 else p.
Proof.
  intros f b p q Hf Hb Ep Eq. rewrite (byte1_land f b p Hf Hb Ep), (land_pow2' f (b + 8) q) by lia.
  destruct (Z.testbit f (b + 8)).
  - replace (q =? 0) with false by (symmetry; apply Z.eqb_neq; subst q; pose proof (Z.pow_pos_nonneg 2 (b + 8) ltac:(lia) ltac:(lia)); lia). reflexivity.
  - reflexivity.
Qed.

(** zs reads a C4 cell's value v as Z.land v (2^64 - 1) *)
Lemma land_ones64 : forall v, 0 <= v < 2^64 -> Z.land v 18446744073709551615 = v.
Proof. intros v Hv. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. exact Hv. Qed.


Definition scan_step (input : arr) (next have : Z) (cl : Z * Z) : bool * (Z * Z) :=
  let '(copy, _) := cl in
  let len := arr_get input (next + copy) in
  let copy := wrap32 (copy + 1) in
  (negb (len =? 0) && (copy <? have), (copy, len)).

Lemma scan_zero_eq : forall input next have, scan_zero input next have = loopZ have (scan_step input next have) (0, 0).
Proof. reflexivity. Qed.

(** one step of the scan, as it is *)
Lemma scan_step_w : forall input next have k l,
  scan_step input next have (k, l) = (negb (arr_get input (next + k) =? 0) && (wrap32 (k + 1) <? have), (wrap32 (k + 1), arr_get input (next + k))).
Proof. reflexivity. Qed.

(** one step of the scan at copy k (k + 1 below 2^32) *)
Lemma scan_step_k : forall input next have k l, 0 <= k < 2^31 ->
  scan_step input next have (k, l) = (negb (arr_get input (next + k) =? 0) && (k + 1 <? have), (k + 1, arr_get input (next + k))).
Proof. intros input next have k l Hk. unfold scan_step. cbv beta iota zeta. rewrite wrap32_id by lia. reflexivity. Qed.

(** from copy k with fuel have - k, the scan stops at copy k + 1 .. have *)
Lemma scan_range : forall n input next have k l, 0 <= k -> Z.of_nat n = have - k -> have < 2^31 -> (0 < n)%nat ->
  k + 1 <= fst (loopZ (Z.of_nat n) (scan_step input next have) (k, l)) <= have.
Proof.
  induction n as [|n IH]; intros input next have k l Hk Hn Hh Hpos; [lia|].
  rewrite Nat2Z.inj_succ in *. rewrite loopZ_step by lia. rewrite (scan_step_k input next have k l) by lia.
  (* the step at copy k, folded below *)
  destruct (negb (arr_get input (next + k) =? 0) && (k + 1 <? have)) eqn:EC; cbv iota.
  - apply andb_prop in EC as [_ EC]. apply Z.ltb_lt in EC.
    replace (Z.succ (Z.of_nat n) - 1) with (Z.of_nat n) by lia.
    pose proof (IH input next have (k + 1) (arr_get input (next + k)) ltac:(lia) ltac:(lia) Hh ltac:(lia)) as R. lia.
  - cbn [fst]. lia.
Qed.


(** the scan's last byte read is a byte *)
Lemma scan_snd_range : forall n input next have k l, (forall i, 0 <= arr_get input i < 256) -> 0 <= l < 256 ->
  0 <= snd (loopZ (Z.of_nat n) (scan_step input next have) (k, l)) < 256.
Proof.
  induction n as [|n IH]; intros input next have k l Hb Hl.
  - rewrite loopZ_le0 by (cbn; lia). exact Hl.
  - rewrite Nat2Z.inj_succ. rewrite loopZ_step by lia. rewrite (scan_step_w input next have k l).
    destruct (negb (arr_get input (next + k) =? 0) && (wrap32 (k + 1) <? have)); cbv iota.
    + replace (Z.succ (Z.of_nat n) - 1) with (Z.of_nat n) by lia. apply IH; [exact Hb| apply Hb].
    + cbn [snd]. apply Hb.
Qed.

(** lw / subw: a 32-bit value sign-extended (EXTRA's length: lw 92(s9), subw) *)
Lemma swrap32_small : forall z, 0 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma swrap32_big : forall z, 2^31 <= z < 2^32 -> bv_swrap 32 z = z - 2^32.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  rewrite <- (Z.mod_unique (z + 2147483648) 4294967296 1 (z + 2147483648 - 4294967296)); [lia| left; lia| lia].
Qed.

Lemma sx32_small : forall z, 0 <= z < 2^31 -> sx32 (Z_to_bv 64 z) = Z_to_bv 64 z.
Proof. intros z Hz. unfold sx32. rewrite (unsigned_lit z) by lia. rewrite swrap32_small by lia. reflexivity. Qed.

Lemma sx32_big : forall z, 2^31 <= z < 2^32 -> sx32 (Z_to_bv 64 z) = Z_to_bv 64 (z + 2^64 - 2^32).
Proof.
  intros z Hz. unfold sx32. rewrite (unsigned_lit z) by lia. rewrite swrap32_big by lia.
  apply bv_eq. rewrite !Z_to_bv_unsigned. unfold bv_wrap. change (bv_modulus 64) with (2^64).
  replace (z + 2^64 - 2^32) with (z - 2^32 + 1 * 2^64) by ring. rewrite Z.mod_add by lia. reflexivity.
Qed.

(** bv_swrap 32 reads only the low 32 bits *)
Lemma swrap32_mod : forall a, bv_swrap 32 a = bv_swrap 32 (a mod 2^32).
Proof.
  intros a. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. cbn [Z.of_N Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul].
  rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

Lemma swrap32_eq0 : forall a, bv_swrap 32 a = 0 <-> a mod 2^32 = 0.
Proof.
  intros a. rewrite swrap32_mod. pose proof (Z.mod_pos_bound a (2^32) ltac:(lia)) as R.
  destruct (Z_lt_le_dec (a mod 2^32) (2^31)) as [L|L];
    [rewrite swrap32_small by lia| rewrite swrap32_big by lia]; lia.
Qed.
