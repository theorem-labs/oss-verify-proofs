(*         (ZIB_P,           ): build-independent arithmetic for the LEN / DIST symbol decodes on P (IbA_LenSym1p ..).
   P computes a first-level index as `sllw -1, n; not; and hold` (mask first) and a second-level one as
   `((hold & mask) >> last.bits) + last.val`, zero-extended and times 4 (`sll 32; srl 30`). The lemmas are
   J6U/InflDec6's (testbit_high64, mask_exec, idx0_probe, idx2_core, idx2_pull, mask_reg, idx2_probe) and
   J6U/InflArmLib6's pull_hold_lt / BITSv_land, copied under ls_ names so no P file loads J6U / J6S's images. NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateInvDec
  InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma ls_pull_hold_lt : forall ho b bi, 0 <= ho < 2 ^ bi -> 0 <= bi -> 0 <= b < 256 -> 0 <= ho + b * 2 ^ bi < 2 ^ (bi + 8).
Proof.
  intros ho b bi Hho Hbi Hb. rewrite Z.pow_add_r by lia. change (2 ^ 8) with 256.
  pose proof (Z.pow_pos_nonneg 2 bi ltac:(lia) Hbi). nia.
Qed.

Lemma ls_BITSv_land : forall h n, 0 <= h -> 0 <= n <= 32 -> BITSv h n = Z.land h (Z.ones n).
Proof. intros h n Hh Hn. rewrite Z.land_ones by lia. apply BITSv_mod; lia. Qed.

Lemma ls_testbit_high64 : forall h m, 0 <= h < 2 ^ 64 -> 64 <= m -> Z.testbit h m = false.
Proof.
  intros h m Hh Hm. destruct (Z.eq_dec h 0) as [->|NZ]; [apply Z.bits_0|].
  apply Z.bits_above_log2; [lia|]. apply (Z.lt_le_trans _ 64); [| lia]. apply (proj1 (Z.log2_lt_pow2 h 64 ltac:(lia))). lia.
Qed.

Lemma ls_mask_exec : forall h e, 0 <= h < 2 ^ 64 -> 0 <= e < 32 ->
  Z.land h (Z.lxor (zaluw ALU_SLL (-1) e) (-1)) = h mod 2 ^ e.
Proof.
  intros h e Hh He. rewrite zaluw_sll_m1 by lia.
  replace (2 ^ 64 - 2 ^ e) with (Z.ldiff (Z.ones 64) (Z.ones e)).
  2:{ rewrite <- Z.sub_nocarry_ldiff.
      - unfold Z.ones. rewrite !Z.shiftl_1_l. lia.
      - apply Z.bits_inj'. intros m Hm. rewrite Z.ldiff_spec, Z.bits_0.
        destruct (Z_lt_le_dec m e); [| rewrite (Z.ones_spec_high e m) by lia; reflexivity].
        rewrite (Z.ones_spec_low e m), (Z.ones_spec_low 64 m) by lia. reflexivity. }
  rewrite Z.lxor_m1_r. rewrite <- Z.ldiff_land.
  rewrite <- (Z.land_ones h e) by lia.
  apply Z.bits_inj'. intros m Hm. rewrite Z.ldiff_spec, Z.ldiff_spec, Z.land_spec.
  destruct (Z_lt_le_dec m e).
  - rewrite (Z.ones_spec_low e m), (Z.ones_spec_low 64 m) by lia. cbn. rewrite andb_true_r. reflexivity.
  - rewrite (Z.ones_spec_high e m) by lia. destruct (Z_lt_le_dec m 64).
    + rewrite (Z.ones_spec_low 64 m) by lia. cbn. rewrite andb_false_r. reflexivity.
    + rewrite (Z.ones_spec_high 64 m) by lia. rewrite (ls_testbit_high64 h m) by lia. reflexivity.
Qed.

(* the first-level index as the walk computes it (mask first, as symex orders the and), and the other order *)
Lemma ls_idx0_probe : forall h n, 0 <= h < 2 ^ 64 -> 0 <= n < 32 ->
  Z.land (Z.lxor (zaluw ALU_SLL (-1) n) (-1)) h = BITSv h n.
Proof. intros h n Hh Hn. rewrite Z.land_comm, ls_mask_exec by lia. rewrite BITSv_mod by lia. reflexivity. Qed.
Lemma ls_idx0_probe' : forall h n, 0 <= h < 2 ^ 64 -> 0 <= n < 32 ->
  Z.land h (Z.lxor (zaluw ALU_SLL (-1) n) (-1)) = BITSv h n.
Proof. intros h n Hh Hn. rewrite ls_mask_exec by lia. rewrite BITSv_mod by lia. reflexivity. Qed.

(* the second level's index, times 4 *)
Lemma ls_idx2_core : forall H m k val,
  0 <= H -> 0 <= m <= 15 -> 0 <= k <= 15 -> 0 <= val < 2 ^ 16 ->
  ((zaluw ALU_SRL (Z.land H (Z.ones m)) k + val) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30 = 4 * (val + Z.shiftr (BITSv H m) k).
Proof.
  intros H m k val HH Hm Hk Hv.
  rewrite Z.land_ones by lia. rewrite ls_BITSv_land, Z.land_ones by lia. rewrite Z.shiftr_div_pow2 by lia.
  pose proof (Z.mod_pos_bound H (2 ^ m) ltac:(apply Z.pow_pos_nonneg; lia)) as B.
  assert (P15 : 2 ^ m <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
  rewrite zaluw_srl_small by (cbn in P15 |- *; lia).
  pose proof (Z.pow_pos_nonneg 2 k ltac:(lia) ltac:(lia)) as Pk.
  assert (D : 0 <= H mod 2 ^ m / 2 ^ k <= H mod 2 ^ m).
  { split; [apply Z.div_pos; lia|]. apply Z.div_le_upper_bound; [lia|]. nia. }
  rewrite Z.mod_small by (cbn in P15 |- *; lia).
  change (2 ^ 32) with (4 * 2 ^ 30). rewrite Z.mul_assoc, Z.div_mul by lia. lia.
Qed.

Lemma ls_idx2_pull : forall h b bits m k val,
  0 <= bits -> bits + 8 <= 64 -> 0 <= h < 2 ^ bits -> 0 <= b < 256 -> 0 <= m <= 15 -> 0 <= k <= 15 -> 0 <= val < 2 ^ 16 ->
  ((zaluw ALU_SRL (Z.land (zalu ALU_SLL b bits + h) (Z.ones m)) k + val) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30
  = 4 * (val + Z.shiftr (BITSv (h + b * 2 ^ bits) m) k).
Proof.
  intros h b bits m k val Hb0 Hb64 Hh Hby Hm Hk Hv.
  pose proof (ls_pull_hold_lt h b bits Hh Hb0 Hby) as P.
  assert (2 ^ (bits + 8) <= 2 ^ 64) by (apply Z.pow_le_mono_r; lia).
  rewrite zalu_sll_small by lia. replace (b * 2 ^ bits + h) with (h + b * 2 ^ bits) by lia.
  apply ls_idx2_core; lia.
Qed.

Lemma ls_mask_reg : forall n, 0 <= n < 32 -> zw (Z.lxor (zaluw ALU_SLL (-1) n) (-1)) = zw (Z.ones n).
Proof.
  intros n Hn. rewrite zaluw_sll_m1 by lia. rewrite Z.lxor_m1_r. unfold Z.lnot, Z.ones. rewrite Z.shiftl_1_l.
  apply zw_eqm. rewrite <- (Z.mod_add _ 1) by lia. f_equal. unfold Z.pred. lia.
Qed.

Lemma ls_idx2_probe : forall H m k val,
  0 <= H < 2 ^ 64 -> 0 <= m <= 15 -> 0 <= k <= 15 -> 0 <= val < 2 ^ 16 ->
  ((zaluw ALU_SRL (Z.land H (Z.lxor (zaluw ALU_SLL (-1) m) (-1))) k + val) * 2 ^ 32) mod 2 ^ 64 / 2 ^ 30
  = 4 * (val + Z.shiftr (BITSv H m) k).
Proof.
  intros H m k val HH Hm Hk Hv. rewrite ls_mask_exec by lia. rewrite <- (Z.land_ones H m) by lia. apply ls_idx2_core; lia.
Qed.
