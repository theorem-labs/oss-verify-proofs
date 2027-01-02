(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr SysStep.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState Deflate.
Import ListNotations.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdInitRawU0.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdInitRawU1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DU.Zd Require Import ZdInitRawU2.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Startup_kit.

Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Open Scope Z_scope.

Lemma zx32_lbs : forall ml, 1 <= ml <= 9 -> zx32 (Z_to_bv 64 (1 ≪ (ml + 6))) = Z_to_bv 64 (Z.shiftl 1 (ml + 6)).
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma pbs_val : forall ml, 1 <= ml <= 9 -> bv_unsigned (zx32 (Z_to_bv 64 (1 ≪ (ml + 6)))) ≪ 2 = Z.shiftl 1 (ml + 6) * 4.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; reflexivity.
Qed.

Lemma lbs_range : forall ml, 1 <= ml <= 9 -> 128 <= Z.shiftl 1 (ml + 6) <= 2^15.
Proof.
  intros ml H. assert (C : ml = 1 \/ ml = 2 \/ ml = 3 \/ ml = 4 \/ ml = 5 \/ ml = 6 \/ ml = 7 \/ ml = 8 \/ ml = 9) by lia.
  destruct C as [->|[->|[->|[->|[->|[->|[->|[->| ->]]]]]]]]; cbv; split; discriminate.
Qed.

Lemma symend_val : forall x, Z.shiftl x 1 + x + -3 = (x - 1) * 3.
Proof. intros x. rewrite Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2. lia. Qed.
