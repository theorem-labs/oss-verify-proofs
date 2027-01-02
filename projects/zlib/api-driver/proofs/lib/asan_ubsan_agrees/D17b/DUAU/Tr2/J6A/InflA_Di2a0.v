(*                      (SPEED HELPER of          ;                             ,            J6A/InflA_Di2a[0TF], writer
            ): J6A/InflA_Di2a0, the SHARED TOP-LEVEL PREFIX of the InflA_Di2a speed edition, split out for the FILE rule:
   lines 31-163 of the pinned pre-split edition (md5         ) BYTE-IDENTICAL (its Requires, here_w_* / idx2_* /
   szwrap32_add_small, the Zify flag and the Lia cache lines). Imported by J6A/InflA_Di2aT and InflA_Di2aF. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6U Require InflDec6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.J6BP Require Import IbA_LenSym2p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require InflA_LenS1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflA_Di1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.   (* the placed image-free copy (            AU copy GONE) *)
(*     (         's ASan edition): symF_go's access branch without symexF_acc, for access goals the sweep closes *)
Local Ltac symF_untag := lazymatch goal with |- symF_todo _ ?G => change G; cbv beta iota; symex_cbn end.
Import ListNotations.
Local Open Scope Z_scope.

(** the entry word the both code keeps: its fields *)
Lemma here_w_add : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t * 2 ^ 16 + t mod 65536.
Proof.
  intros t. unfold here_w. symmetry. apply Z.add_nocarry_lor. apply Z.bits_inj'. intros k Hk.
  rewrite Z.land_spec, Z.bits_0. change 65536 with (2 ^ 16).
  destruct (Z.ltb_spec k 16) as [L|G].
  - rewrite Z.mul_pow2_bits_low by lia. reflexivity.
  - rewrite Z.mod_pow2_bits_high by lia. apply Bool.andb_false_r.
Qed.
Lemma here_w_op : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t mod 2 ^ 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t.
Proof.
  intros t. rewrite here_w_add, code_op_eq. change (2 ^ 16) with 65536. change (2 ^ 8) with 256.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma here_w_op4 : forall t, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t <= 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t mod 2 ^ 4 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_op t.
Proof.
  intros t. rewrite here_w_add, code_op_eq. change (2 ^ 16) with 65536. change (2 ^ 4) with 16.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma here_w_val : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 16 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_val t.
Proof.
  intros t. rewrite here_w_add. change (2 ^ 16) with 65536.
  pose proof (Z.mod_pos_bound t 65536 ltac:(lia)). Z.to_euclidean_division_equations. lia.
Qed.
Lemma here_w_bits : forall t, (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 8) mod 2 ^ 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t.
Proof. intros t. unfold here_w. apply InflA_LenS1a.here_bits_lo16. Qed.
Lemma here_w_bits5 : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t < 32 -> (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t / 2 ^ 8) mod 2 ^ 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t.
Proof.
  intros t Hb. rewrite <- (here_w_bits t) in Hb |- *. change (2 ^ 8) with 256 in *. change (2 ^ 5) with 32.
  Z.to_euclidean_division_equations. lia.
Qed.
Lemma here_w_range : forall t, 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t < 2 ^ 32.
Proof.
  intros t. rewrite here_w_add. pose proof (code_val_range t). pose proof (Z.mod_pos_bound t 65536 ltac:(lia)).
  change (2 ^ 16) with 65536. change (2 ^ 32) with 4294967296. lia.
Qed.
(** UBSan's check that here.bits is a shift amount: bits 13 .. 15 of the word are clear *)
Lemma here_w_e000 : forall t, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.code_bits t < 32 -> Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InflA_Di1a.here_w t) 57344 = 0.
Proof.
  intros t Hb. pose proof (code_bits_range t) as Rcb.
  apply Z.bits_inj'. intros k Hk. rewrite Z.land_spec, Z.bits_0.
  destruct (Z_lt_le_dec k 13) as [L13|G13].
  - change 57344 with (7 * 2 ^ 13). rewrite Z.mul_pow2_bits_low by lia. apply Bool.andb_false_r.
  - destruct (Z_lt_le_dec k 16) as [L16|G16].
    + assert (E : Z.testbit (here_w t) k = false); [| rewrite E; reflexivity].
      replace k with ((k - 8) + 8) by lia. rewrite <- Z.div_pow2_bits by lia.
      rewrite <- (Z.mod_pow2_bits_low (here_w t / 2 ^ 8) 8 (k - 8)) by lia.
      rewrite here_w_bits. rewrite <- (Z.mod_small (code_bits t) (2 ^ 5)) by lia.
      apply Z.mod_pow2_bits_high. lia.
    + change 57344 with (7 * 2 ^ 13). rewrite Z.mul_pow2_bits by lia.
      replace (Z.testbit 7 (k - 13)) with false; [apply Bool.andb_false_r|].
      symmetry. change 7 with (7 mod 2 ^ 3). apply Z.mod_pow2_bits_high. lia.
Qed.

(** the second level's index as the both code computes it before its zero-extension *)
Lemma idx2_plain_core : forall H m k val, 0 <= H -> 0 <= m <= 15 -> 0 <= k <= 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land H (Z.ones m)) k + val = val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv H m) k.
Proof.
  intros H m k val HH Hm Hk.
  rewrite Z.land_ones by lia. rewrite ls_BITSv_land, Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound H (2 ^ m) ltac:(apply Z.pow_pos_nonneg; lia)) as B.
  assert (P15 : 2 ^ m <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite zaluw_srl_small by (cbn in P15 |- *; lia). lia.
Qed.
Lemma idx2_plain : forall H m k val, 0 <= H < 2 ^ 64 -> 0 <= m <= 15 -> 0 <= k <= 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land H (Z.lxor (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SLL (-1) m) (-1))) k + val = val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv H m) k.
Proof.
  intros H m k val HH Hm Hk. rewrite ls_mask_exec by lia. rewrite <- (Z.land_ones H m) by lia.
  apply idx2_plain_core; lia.
Qed.
Lemma idx2_plain_pull : forall h b bits m k val,
  0 <= bits -> bits + 8 <= 64 -> 0 <= h < 2 ^ bits -> 0 <= b < 256 -> 0 <= m <= 15 -> 0 <= k <= 15 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zaluw ALU_SRL (Z.land (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zalu ALU_SLL b bits + h) (Z.ones m)) k + val
  = val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv (h + b * 2 ^ bits) m) k.
Proof.
  intros h b bits m k val Hb0 Hb64 Hh Hby Hm Hk.
  pose proof (ls_pull_hold_lt h b bits Hh Hb0 Hby) as P.
  assert (2 ^ (bits + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
  rewrite zalu_sll_small by lia. replace (b * 2 ^ bits + h) with (h + b * 2 ^ bits) by lia.
  apply idx2_plain_core; lia.
Qed.

(** UBSan's signed-overflow check on a 32-bit sum: addw and add agree when the sum fits *)
Lemma szwrap32_add_small : forall a c, - 2 ^ 31 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 a + c < 2 ^ 31 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 (a + c) = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.szwrap 32 a + c.
Proof.
  intros a c Hs. rewrite <- (szwrap32_small (szwrap 32 a + c)) by lia.
  apply szwrap_of_mod; [lia|].
  rewrite <- (Zplus_mod_idemp_l (szwrap 32 a) c). rewrite szwrap32_mod. rewrite Zplus_mod_idemp_l. reflexivity.
Qed.

(** the second level's index is small (it is zero-extended from 32 bits before the lookup) *)
Lemma idx2_small : forall H m k val, 0 <= m <= 15 -> 0 <= k -> 0 <= val < 2 ^ 16 ->
  0 <= val + Z.shiftr (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv H m) k < 2 ^ 17.
Proof.
  intros H m k val Hm Hk Hv.
  pose proof (BITSv_bound H m ltac:(lia)) as B.
  assert (P15 : 2 ^ m <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as Pk.
  assert (D : 0 <= BITSv H m / 2 ^ k <= BITSv H m).
  { split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [lia|]. nia. }
  change (2 ^ 15) with 32768 in P15. change (2 ^ 16) with 65536 in Hv. change (2 ^ 17) with 131072. lia.
Qed.

Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
