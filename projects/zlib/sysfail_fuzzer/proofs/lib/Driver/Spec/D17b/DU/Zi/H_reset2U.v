(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
Import ListNotations.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

Definition ir2_wb (wb : Z) : bool * Z * Z :=
  if wb <? 0 then (wb <? -15, 0, - wb)
  else (false, Z.shiftr wb 4 + 5, if wb <? 48 then Z.land wb 15 else wb).

Definition ir2_ok (wb : Z) : Prop :=
  let '(bad, _, w) := ir2_wb wb in bad = false /\ (w = 0 \/ 8 <= w <= 15).

Lemma mode_off : forall x, 16180 - 2^31 <= x < 16180 + 2^31 -> bv_swrap 32 (x + 18446744073709535436) = x - 16180.
Proof.
  intros x Hx. replace (x + 18446744073709535436) with ((x - 16180) + 4294967296 * 4294967296) by lia.
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (x - 16180 + 4294967296 * 4294967296 + 2147483648) with ((x - 16180 + 2147483648) + 4294967296 * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

Lemma srl4_small : forall wb, 0 <= wb < 2^31 -> bv_swrap 32 (Z.shiftr (bv_wrap 32 wb) 4) = Z.shiftr wb 4.
Proof.
  intros wb H. unfold bv_wrap, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296. rewrite Z.mod_small by lia.
  assert (R : 0 <= Z.shiftr wb 4 < 2^27).
  { rewrite Z.shiftr_div_pow2 by lia. split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]. }
  unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus. change (2 ^ Z.of_N 32) with 4294967296.
  change (4294967296 / 2) with 2147483648. rewrite Z.mod_small by lia. lia.
Qed.

Lemma negw_small : forall wb, -15 <= wb < 0 -> bv_swrap 32 (0 - wb mod 18446744073709551616) = - wb.
Proof.
  intros wb H.
  assert (E : wb mod 18446744073709551616 = wb + 18446744073709551616).
  { rewrite <- (Z_mod_plus_full wb 1). rewrite Z.mod_small by lia. lia. }
  rewrite E. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  replace (0 - (wb + 18446744073709551616) + 2147483648) with ((- wb + 2147483648) + (-4294967296) * 4294967296) by lia.
  rewrite Z_mod_plus_full. rewrite Z.mod_small by lia. lia.
Qed.

Lemma zx32_small : forall e, 0 <= e < 2^32 -> zx32 (Z_to_bv 64 e) = Z_to_bv 64 e.
Proof. intros e He. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.

Section Ir2U.

  Variables (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z).

  Definition ir2_frees (W w wbits : Z) : Prop := W <> 0 /\ wbits <> w.

  Definition ir_frees (W rb wbits : Z) : Prop := wbits <> rb /\ W <> 0.

  Definition ir_body_W : list (Z * Z) :=
    [(S + 8, S + 20); (S + 24, S + 36); (S + 48, S + 64); (S + 72, S + 84); (S + 96, S + 108); (S + 120, S + 136);
     (S + 160, S + 168); (S + 7160, S + 7168);
     (pv + 16, pv + 24); (pv + 40, pv + 56); (pv + 88, pv + 92); (pv + 96, pv + 104)].

End Ir2U.
