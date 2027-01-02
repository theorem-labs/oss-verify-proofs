(*        (          ; NEW): ZdPrimeKitA, deflatePrime's arithmetic lemmas (the masks and shifts of its bit loop),
   copied word for word out of U's raw walk DU/Zd/ZdPrimeRawU into a text that imports no walk and no image:
   ZdPrimeRawU is red at zlib 1.4 until its walk is redone, and the ASan walk (ZdPrimeA1) only needs these.
                        wrote it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require BitsModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdEnvA.   (*         the Ltac environment (load-time `Ltac X ::=` settings) *)
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(* ---- from DU/Zd/ZdPrimeRawU ---- *)

Lemma swrap_id32 : forall z, -2^31 <= z < 2^31 -> bv_swrap 32 z = z.
Proof.
  intros z Hz. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma lts_lit : forall a b, -2^63 <= a < 2^63 -> -2^63 <= b < 2^63 -> bv_lts (Z_to_bv 64 a) (Z_to_bv 64 b) = (a <? b).
Proof.
  intros a b Ha Hb. unfold bv_lts. rewrite !zb_signed, !unsigned_lit_wrap.
  destruct (Z.ltb_spec (a mod 2^64) (2^63)); destruct (Z.ltb_spec (b mod 2^64) (2^63));
  apply eq_true_iff_eq; rewrite !Z.ltb_lt; Z.div_mod_to_equations; lia.
Qed.

(** sllw / not / and: value & ((1 << put) - 1) *)
Lemma dp_mask : forall put value, 0 <= put <= 16 ->
  Z.land (Z.land value 18446744073709551615)
    (Z.lxor (Z.land (bv_swrap 32 (18446744073709551615 ≪ (put mod 32))) 18446744073709551615) 18446744073709551615)
  = Z.land value (2^put - 1).
Proof.
  intros put value Hp.
  assert (C : Z.lxor (Z.land (bv_swrap 32 (18446744073709551615 ≪ (put mod 32))) 18446744073709551615) 18446744073709551615
              = 2^put - 1).
  { assert (HIN : In put (map Z.of_nat (seq 0 17))) by (apply in_map_iff; exists (Z.to_nat put); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN. repeat destruct HIN as [<-|HIN]; try contradiction; vm_compute; reflexivity. }
  rewrite C, <- Z.land_assoc. f_equal. rewrite Z.land_comm. change 18446744073709551615 with (Z.ones 64).
  rewrite Z.land_ones by lia. apply Z.mod_small. split; [|apply (Z.lt_le_trans _ (2^put)); [lia | apply Z.pow_le_mono_r; lia]].
  pose proof (Z.pow_pos_nonneg 2 put ltac:(lia) ltac:(lia)). lia.
Qed.

Lemma dp_mask_range : forall put value, 0 <= put -> 0 <= Z.land value (2^put - 1) < 2^put.
Proof.
  intros put value Hp. replace (2^put - 1) with (Z.ones put) by (rewrite Z.ones_equiv; lia).
  rewrite Z.land_ones by lia. apply Z.mod_pos_bound. apply Z.pow_pos_nonneg; lia.
Qed.

(** the shift check: the masked bits shifted left by bi_valid stay inside the int (srlw by 31 - bi_valid is 0) *)
Lemma dp_shift_ok : forall M bv put, 0 <= bv <= 16 -> 0 <= put <= 16 - bv -> 0 <= M < 2^put ->
  bv_swrap 32 (bv_wrap 32 M ≫ (Z.lxor bv 18446744073709551615 mod 32)) = 0.
Proof.
  intros M bv put Hb Hp HM.
  assert (P16 : 2^put <= 2^16) by (apply Z.pow_le_mono_r; lia).
  assert (W : bv_wrap 32 M = M) by (unfold bv_wrap, bv_modulus; change (2 ^ Z.of_N 32) with (2^32); apply Z.mod_small; lia).
  rewrite W.
  assert (K : Z.lxor bv 18446744073709551615 mod 32 = 31 - bv).
  { assert (HIN : In bv (map Z.of_nat (seq 0 17))) by (apply in_map_iff; exists (Z.to_nat bv); split; [lia|]; apply in_seq; lia).
    vm_compute in HIN. repeat destruct HIN as [<-|HIN]; try contradiction; reflexivity. }
  rewrite K, Z.shiftr_div_pow2 by lia. rewrite Z.div_small.
  - reflexivity.
  - split; [lia|]. apply (Z.lt_le_trans _ (2^put)); [lia | apply Z.pow_le_mono_r; lia].
Qed.

(** the bi_buf store (lh ; sllw ; or ; sh): its low 16 bits are the model's [bi_buf | wrap16 (bits << bi_valid)] *)
Lemma dp_bb_store : forall bb bv put value, 0 <= bb < 2^16 -> 0 <= bv <= 16 -> 0 <= put <= 16 - bv ->
  le2 (Z_to_bv 64 (Z.lor (bv_unsigned (sx16 (Z_to_bv 64 bb)))
                         (Z.land (bv_swrap 32 (Z.land (Z.land value (2^put - 1)) 18446744073709551615 ≪ (bv mod 32)))
                                 18446744073709551615)))
  = le2 (Z_to_bv 64 (Z.lor bb (wrap16 (Z.shiftl (Z.land value (Z.shiftl 1 put - 1)) bv)))).
Proof.
  intros bb bv put value Hb Hv Hp.
  rewrite Z.shiftl_1_l.
  set (M := Z.land value (2^put - 1)).
  pose proof (dp_mask_range put value ltac:(lia)) as MR. fold M in MR.
  assert (P : 2^put * 2^bv <= 2^16) by (rewrite <- Z.pow_add_r by lia; apply Z.pow_le_mono_r; lia).
  assert (PB : 0 < 2^bv) by (apply Z.pow_pos_nonneg; lia).
  assert (SH : M ≪ bv = M * 2^bv) by (apply Z.shiftl_mul_pow2; lia).
  assert (SR : 0 <= M * 2^bv < 2^16) by nia.
  assert (E1 : Z.land (bv_swrap 32 (Z.land M 18446744073709551615 ≪ (bv mod 32))) 18446744073709551615 = M * 2^bv).
  { change 18446744073709551615 with (Z.ones 64). rewrite (Z.land_ones M) by lia. rewrite (Z.mod_small M) by lia.
    rewrite (Z.mod_small bv 32) by lia. rewrite SH, swrap_id32 by lia. rewrite Z.land_ones by lia. apply Z.mod_small. lia. }
  assert (E2 : wrap16 (M ≪ bv) = M * 2^bv) by (rewrite BitsModel.wrap16_mod', SH; apply Z.mod_small; lia).
  rewrite E1, E2.
  unfold le2. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 64) with (2^64).
  rewrite <- (Z_to_le_bytes_mod 2 (_ mod 2^64) 16) by lia. rewrite <- (Z_to_le_bytes_mod 2 (Z.lor bb _ mod 2^64) 16) by lia.
  f_equal.
  (* (forward only: the backward rewrite makes new instances of its own pattern) *)
  rewrite !(Z.mod_mod_divide _ (2^64) (2^16)) by (exists (2^48); reflexivity).
  rewrite <- !(Z.land_ones _ 16) by lia. rewrite !Z.land_lor_distr_l. f_equal.
  rewrite !Z.land_ones by lia. unfold sx16. rewrite ?Z_to_bv_unsigned.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 64) with 18446744073709551616. change (2 ^ Z.of_N 16) with 65536. change (65536 / 2) with 32768.
  change (2^16) with 65536. change (2^64) with 18446744073709551616.
  Z.div_mod_to_equations. lia.
Qed.

(** sraw of an int by put *)
Lemma dp_sraw : forall value put, -2^31 <= value < 2^31 -> 0 <= put <= 16 ->
  bv_swrap 32 (bv_swrap 32 (Z.land value 18446744073709551615) ≫ (put mod 32)) = Z.shiftr value put.
Proof.
  intros value put Hv Hp.
  assert (E : bv_swrap 32 (Z.land value 18446744073709551615) = value).
  { change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia.
    unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
    change (4294967296 / 2) with 2147483648. change (2^64) with 18446744073709551616. Z.div_mod_to_equations. lia. }
  rewrite E, (Z.mod_small put 32) by lia. rewrite Z.shiftr_div_pow2 by lia.
  assert (D : 1 <= 2^put) by (apply (Z.pow_le_mono_r 2 0 put); lia).
  apply swrap_id32. set (d := 2^put) in *. Z.div_mod_to_equations. nia.
Qed.
