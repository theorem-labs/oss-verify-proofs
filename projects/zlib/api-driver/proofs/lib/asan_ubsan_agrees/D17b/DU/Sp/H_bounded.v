(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7) by                                       from                                   + SPEC                                                      literals through the evidence-based law (                         ); Rocq re-verifies every word and cell. Do not edit: edit the SOURCE (example_small text) or the SPEC and re-run. *)
(* [comment removed for export]






 *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
(* tablify: table AddrU.v md5                                 , map                *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import U_u32. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import H_u16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition DSL_BUF_MAX : Z := 65536.

Definition cap_clamp (cap : Z) : Z := if DSL_BUF_MAX <? cap then DSL_BUF_MAX else cap.
Definition bounded_val (v : vmc) (payload : list byte) (cap : Z) : Z := (u16_val v payload) mod (cap_clamp cap + 1).

Lemma bounded_val_range : forall v payload cap, 0 <= cap -> mv_pc v <= mv_frame_end v ->
  0 <= bounded_val v payload cap <= cap_clamp cap /\ cap_clamp cap <= cap /\ cap_clamp cap <= DSL_BUF_MAX.
Proof.
  intros v payload cap Hc LE. unfold bounded_val, cap_clamp, DSL_BUF_MAX.
  pose proof (u16_bounds (mv_frame_end v) payload (mv_pc v) LE) as [R _]. unfold u16_val.
  destruct (Z.ltb_spec 65536 cap).
  - pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (65536 + 1) ltac:(lia)). lia.
  - pose proof (Z.mod_pos_bound (fst (u16_fun (mv_frame_end v) payload (mv_pc v))) (cap + 1) ltac:(lia)). lia.
Qed.

(** [remuw] on small non-negative operands is the plain remainder *)
Lemma v_remuw_small : forall x y, 0 <= x < 2^31 -> 0 < y < 2^31 -> v_remuw (Z_to_bv 64 x) (Z_to_bv 64 y) = Z_to_bv 64 (x mod y).
Proof.
  intros x y Hx Hy. unfold v_remuw. rewrite !Z_to_bv_unsigned. unfold bv_wrap, bv_modulus.
  change (2 ^ Z.of_N 32) with (2^32). change (2 ^ Z.of_N 64) with (2^64).
  rewrite !(Z.mod_small y) by lia. rewrite !(Z.mod_small x) by lia.
  replace (y =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  pose proof (Z.mod_pos_bound x y ltac:(lia)). rewrite swrap32_id by lia. reflexivity.
Qed.
(*            hu1: the dsl_bounded function walk is gone: in the r2 UBSan pin dsl_bounded is inlined into target_run. *)
