(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateLz DeflateParams.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdResetRawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdReset2RawU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require MemRel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require CellBridge.
Import ListNotations.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Lemma bytes_eq_unsigned : forall l1 l2 : list byte, map (@bv_unsigned 8) l1 = map (@bv_unsigned 8) l2 -> l1 = l2.
Proof.
  induction l1 as [|a l1 IH]; intros [|b l2] H; cbn in H; try discriminate; [reflexivity|].
  injection H as Hab Hl. f_equal; [apply bv_eq; exact Hab | apply IH; exact Hl].
Qed.

Lemma land_pos64 : forall w, 0 <= w < 2^64 -> Z.land w 18446744073709551615 = w.
Proof. intros w Hw. change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. apply Z.mod_small. lia. Qed.

Lemma zx32_smallP : forall v, 0 <= v < 2^32 -> zx32 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx32. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma zx16_smallP : forall v, 0 <= v < 2^16 -> zx16 (Z_to_bv 64 v) = Z_to_bv 64 v.
Proof. intros v Hv. unfold zx16. rewrite (unsigned_lit v) by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Lemma ten_cases : forall l, 0 <= l <= 9 ->
  l = 0 \/ l = 1 \/ l = 2 \/ l = 3 \/ l = 4 \/ l = 5 \/ l = 6 \/ l = 7 \/ l = 8 \/ l = 9.
Proof. intros l H. lia. Qed.

Lemma cfg_row_range : forall l, 0 <= l <= 9 ->
  0 <= cfg_good l < 2^16 /\ 0 <= cfg_lazy l < 2^16 /\ 0 <= cfg_nice l < 2^16 /\ 0 <= cfg_chain l < 2^16.
Proof.
  intros l Hl. destruct (ten_cases l Hl) as [->|[->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]];
    vm_compute; repeat split; discriminate.
Qed.

Definition slid (ws v : Z) : Z := if ws <=? v then v - ws else 0.

Lemma slid_range : forall ws v, 1 <= ws -> 0 <= v < 2^16 -> 0 <= slid ws v < 2^16.
Proof. intros ws v Hw Hv. unfold slid. destruct (Z.leb_spec ws v); lia. Qed.

Lemma swrap_small32 : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (Z.div 4294967296 2) with 2147483648.
  Z.div_mod_to_equations. lia.
Qed.

Lemma slide_word : forall v ws, 0 <= v < 2^16 -> 1 <= ws <= 2^15 ->
  Z.land (Z.land (Z.b2z (v <? Z.land (bv_swrap 32 (v - ws)) 18446744073709551615) + -1) 18446744073709551615)
    (Z.land (bv_swrap 32 (v - ws)) 18446744073709551615) = slid ws v.
Proof.
  intros v ws Hv Hw. rewrite swrap_small32 by lia. unfold slid.
  destruct (Z.leb_spec ws v).
  - rewrite (land_pos64 (v - ws)) by lia. replace (v <? v - ws) with false by (symmetry; apply Z.ltb_ge; lia).
    cbn [Z.b2z]. change (Z.land (0 + -1) 18446744073709551615) with 18446744073709551615.
    rewrite Z.land_comm. apply land_pos64. lia.
  - rewrite (land_neg64 (v - ws)) by lia. replace (v <? v - ws + 2^64) with true by (symmetry; apply Z.ltb_lt; lia).
    reflexivity.
Qed.
