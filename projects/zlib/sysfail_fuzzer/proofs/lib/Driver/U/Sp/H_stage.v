(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require Import DslBytes DslState.    
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require Import DUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require Import USpVm H_u16 H_take.
Import ListNotations.
Open Scope Z_scope.

Lemma bytes_at_firstn : forall m A bs n, bytes_at psegsUS m A bs -> bytes_at psegsUS m A (firstn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [H _]. exact H.
Qed.

Lemma bytes_at_skipn : forall m A bs n, bytes_at psegsUS m A bs -> bytes_at psegsUS m (A + Z.of_nat (Nat.min n (length bs))) (skipn n bs).
Proof.
  intros m A bs n H. rewrite <- (firstn_skipn n bs) in H. apply (proj1 (bytes_at_app _ _ _ _ _)) in H. destruct H as [_ H].
  rewrite length_firstn in H. exact H.
Qed.

 
Definition take_src (vc : vmc) (payload : list BvBase.byte) (cap : Z) : list BvBase.byte * vmc :=
  (firstn (Z.to_nat (take_w vc payload cap)) (skipn (Z.to_nat (u16_pc vc payload)) payload), take_vmc vc payload cap).
