(*                         for        (claim              ,            ,    ,    ):                            = the UBSan twin of
         's D17b/DP/Tr2/Sp/P_u16_u64.v (md5              =              up to comments), its MODEL part only.
   r2 UBSan changes:
   - CUT: P_dsl_u16_post / P_dsl_u16_spec / P_dsl_u64_post / P_dsl_u64_spec (the dsl_u16 and dsl_vop_u64 function walks):
     in the r2 UBSan pin dsl_u16 and dsl_vop_u64 are inlined in target_run (no function to walk).
   - NOT RESTATED (     no second copy of an 11-15 definition): obyte, obyte_range (                ), u16_fun,
     u16_bounds (D17b/DU/Sp/H_u16), and the operand model u8_* (D17b/DU/Sp/U_u8) are the built 11-15 UBSan modules,
     same bodies as the DP file's restatement; this file Exports them, so importers see the DP file's names.
     (H_u16.u16_bounds states [< 2^16] where the DP text has [< 65536]: the same number.)
   - Defined here (no UBSan 11-15 twin): u64_fun, u64_bounds, opnd_pre, opnd_pre_pc, zext32_shl_shr, the Ltac vfold;
     their text is the DP file's, over the DU Tr2 frame (VSIZE, vmc, set_pc from VmCells). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import PSpFrame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Export U_u8 U_u32 H_u16.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition u64_fun (fe : Z) (payload : list byte) (pc0 : Z) : Z * Z :=
  let '(a, pc1) := u16_fun fe payload pc0 in
  let '(b, pc2) := u16_fun fe payload pc1 in
  let '(c, pc3) := u16_fun fe payload pc2 in
  let '(d, pc4) := u16_fun fe payload pc3 in
  (a + 65536 * b + 4294967296 * c + 281474976710656 * d, pc4).

Lemma u64_bounds : forall fe payload pc0, pc0 <= fe ->
  0 <= fst (u64_fun fe payload pc0) < 2^64 /\ pc0 <= snd (u64_fun fe payload pc0) <= fe.
Proof.
  intros fe payload pc0 H0. unfold u64_fun.
  pose proof (u16_bounds fe payload pc0 H0) as [R1 P1]. destruct (u16_fun fe payload pc0) as [a pc1]; cbn [fst snd] in R1, P1.
  pose proof (u16_bounds fe payload pc1 ltac:(lia)) as [R2 P2]. destruct (u16_fun fe payload pc1) as [b pc2]; cbn [fst snd] in R2, P2.
  pose proof (u16_bounds fe payload pc2 ltac:(lia)) as [R3 P3]. destruct (u16_fun fe payload pc2) as [c pc3]; cbn [fst snd] in R3, P3.
  pose proof (u16_bounds fe payload pc3 ltac:(lia)) as [R4 P4]. destruct (u16_fun fe payload pc3) as [d pc4]; cbn [fst snd] in R4, P4.
  cbn [fst snd]. lia.
Qed.

(** what a caller needs about V and the payload for an operand read (the DP file's text) *)
Definition opnd_pre (vA : Z) (v : vmc) (payload : list byte) : Prop :=
  vmc_wf v /\ 0 <= vA /\ vA + VSIZE <= 2^64
  /\ Z.of_nat (length payload) = mv_prog_len v /\ mv_pc v <= mv_frame_end v /\ mv_frame_end v <= mv_prog_len v
  /\ 0 <= mv_prog v /\ (mv_prog v + mv_prog_len v <= vA \/ vA + VSIZE <= mv_prog v).

Lemma opnd_pre_pc : forall vA v payload pc', opnd_pre vA v payload -> mv_pc v <= pc' <= mv_frame_end v -> opnd_pre vA (set_pc v pc') payload.
Proof.
  intros vA v payload pc' (WF & VP & VB & PL & LE & FE & PP & SEP) R. pose proof (wf_pc v WF) as R1. pose proof (wf_frame_end v WF) as R2.
  unfold zu64 in R1, R2.
  split; [| cbn; repeat split; try assumption; lia]. destruct WF; split; cbn; try assumption. unfold zu64. lia.
Qed.

Lemma zext32_shl_shr : forall v, 0 <= v < 2^32 -> Z.shiftr (Z.shiftl v 32 mod 18446744073709551616) 32 = v.
Proof.
  intros v H. rewrite (shl_mod64_small v 32) by lia. rewrite Z.shiftr_div_pow2 by lia. rewrite Z.div_mul by lia. reflexivity.
Qed.

(** re-fold the open V chunk [V] (an explicit rw_cells after [vat_open] and some steps) as [VAT segs m vA v0] at the current memory *)
Ltac vfold vA v0 V := lazymatch goal with |- evt _ _ (MS _ _ _ _ _ ?mx _) =>
  let V1 := fresh "V" in assert (V1 : VAT psegs mx vA v0) by (vat_close; exact V); clear V; rename V1 into V end.
