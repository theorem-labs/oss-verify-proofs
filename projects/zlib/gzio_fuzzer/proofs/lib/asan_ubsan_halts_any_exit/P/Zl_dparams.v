(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11. *)
(* Modified by Theorem Labs, 2026-11: made from projects/zlib/example_large_fuzzer/proofs/lib/ubsan_halts_any_exit/P/Zl_dparams.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths and addresses changed; 391 lines of the source are left out. *)
From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Lib Require Import Tac Image ZBridge Arr.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.P Require Import InitMem Z_kit Z_dview Z_drep Z_dkit Z_trees_iface Z_defl_iface Z_slow_kit Z_defl_model Z_defl_kit Z_defl_path
     F_memset Z_fw_model Z_fw_kit Z_fw_slide Z_adler32 Zg_adler32_iface Zg_defl_path Zg_defl_iface Zl_defl_iface Zl_dparams_kit.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_halts_any_exit.Z Require Import ZIface DeflateState Trees DeflateLz DeflateBlk Deflate DeflateSafe DeflateParams FillWinModel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Definition ZL_DP_EPI : Z := 0x16ccc.
Definition ZL_DP_LV : Z := 0x16d64.
Definition ZL_DEFLATE : Z := 0x16e78.

Definition dp_frame (r : sregs) : list cell := [CB 8 []; C8 (r_s3 r); C8 (r_s2 r); C8 (r_s1 r); C8 (r_s0 r); C8 (r_ra r)].

Definition dp_tbl_st (X : deflate_state) (level strategy : Z) : deflate_state :=
  let '(good, lazy, nice, chain) := configuration_table level in
  set_strategy (set_max_chain_length (set_nice_match (set_good_match (set_max_lazy_match (set_level X level) lazy) good) nice) chain) strategy.

Definition dp_pre (X : deflate_state) : deflate_state :=
  if (ds_level X =? 0) && negb (ds_matches X =? 0) then set_matches (if ds_matches X =? 1 then slide_hash X else clear_hash X) 0 else X.

Lemma dp_set_level_eq : forall X level strategy,
  set_strategy (dparams_set_level X level) strategy = dp_tbl_st (dp_pre X) level strategy.
Proof.
  intros X level strategy. unfold dparams_set_level, dp_tbl_st, dp_pre.
  destruct ((ds_level X =? 0) && negb (ds_matches X =? 0)); [destruct (ds_matches X =? 1)|]; destruct (configuration_table level) as [[[g l] n] c]; reflexivity.
Qed.

Lemma u16s_zero : forall ws, Forall (fun w => w = wz 0) ws -> u16s ws = repeat (Z_to_bv 8 0) (2 * length ws).
Proof.
  induction ws as [|w ws IH]; intros H; [reflexivity|].
  inversion H; subst. cbn [u16s length]. rewrite IH by assumption.
  replace (2 * S (length ws))%nat with (S (S (2 * length ws))) by lia. reflexivity.
Qed.

Lemma av16_zero : forall a n, 0 <= n -> (forall i, 0 <= i < n -> arr_get a i = 0) -> Forall (fun w => w = wz 0) (av16 a n).
Proof.
  intros a n Hn H. apply Forall_forall. intros w Hw. apply In_nth_error in Hw. destruct Hw as [k Hk].
  assert (Hkl : (k < length (av16 a n))%nat) by (apply nth_error_Some; rewrite Hk; discriminate).
  rewrite av16_length in Hkl.
  pose proof (av16_nth a n (Z.of_nat k) ltac:(lia)) as E. rewrite Nat2Z.id in E. rewrite E in Hk. injection Hk as <-. rewrite H by lia. reflexivity.
Qed.

Lemma clear_hash_head : forall X, ds_hash_size X = 32768 -> arr_len (ds_head X) = 32768 ->
  u16s (av16 (ds_head (clear_hash X)) 32768) = repeat (Z_to_bv 8 0) (Z.to_nat 65536).
Proof.
  intros X HS HL. unfold clear_hash. dsred. rewrite HS.
  rewrite u16s_zero; [rewrite av16_length; f_equal; lia|].
  apply av16_zero; [lia|]. intros i Hi. rewrite arr_get_fill. unfold arr_inb. rewrite arr_len_set, HL.
  destruct (Z_lt_le_dec i 32767).
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (32768 - 1)) && ((0 <=? i) && (i <? 32768))) with true by (symmetry; rewrite !andb_true_iff, !Z.leb_le, !Z.ltb_lt; lia). reflexivity.
  - replace ((0 <=? i) && (i <? 0 + Z.max 0 (32768 - 1)) && ((0 <=? i) && (i <? 32768))) with false by (symmetry; rewrite !andb_false_iff, ?Z.ltb_ge; lia).
    rewrite arr_get_set. replace (32768 - 1 =? i) with true by (symmetry; apply Z.eqb_eq; lia).
    unfold arr_inb. rewrite HL. replace ((0 <=? 32768 - 1) && (32768 - 1 <? 32768)) with true by reflexivity. reflexivity.
Qed.

Lemma u16s_skipn : forall k ws, skipn (2 * k) (u16s ws) = u16s (skipn k ws).
Proof.
  induction k as [|k IH]; intros ws; [reflexivity|].
  destruct ws as [|w ws]; [rewrite skipn_nil; reflexivity|].
  replace (2 * S k)%nat with (S (S (2 * k))) by lia. cbn [u16s skipn app]. unfold le2, Z_to_le_bytes. cbn. apply IH.
Qed.

Lemma av16_last0 : forall a, arr_len a = 32768 ->
  skipn (Z.to_nat 65534) (u16s (av16 (arr_set a (32768 - 1) 0) 32768)) = [Z_to_bv 8 0; Z_to_bv 8 0].
Proof.
  intros a HL. replace (Z.to_nat 65534) with (2 * Z.to_nat 32767)%nat by lia. rewrite u16s_skipn.
  pose proof (av16_length (arr_set a (32768 - 1) 0) 32768) as LN.
  pose proof (av16_nth (arr_set a (32768 - 1) 0) 32768 32767 ltac:(lia)) as NT.
  rewrite arr_get_set in NT. replace (32768 - 1 =? 32767) with true in NT by reflexivity. unfold arr_inb in NT. rewrite HL in NT.
  replace ((0 <=? 32768 - 1) && (32768 - 1 <? 32768)) with true in NT by reflexivity. cbn [andb] in NT.
  remember (av16 (arr_set a (32768 - 1) 0) 32768) as ws eqn:Ews. clear Ews.
  rewrite <- (firstn_skipn (Z.to_nat 32767) ws) in NT. rewrite nth_error_app2 in NT by (rewrite length_firstn; lia).
  rewrite length_firstn in NT. replace (Z.to_nat 32767 - Nat.min (Z.to_nat 32767) (length ws))%nat with 0%nat in NT by lia.
  pose proof (length_skipn (Z.to_nat 32767) ws) as LS. rewrite LN in LS.
  destruct (skipn (Z.to_nat 32767) ws) as [|w [|w' l]]; cbn in LS; try lia.
  cbn in NT. injection NT as ->. reflexivity.
Qed.

