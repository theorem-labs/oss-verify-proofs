(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require DUSImg ArmStmtSU.
Open Scope Z_scope.

 
Definition GZ_STR_OUT_RO (str_out : Z -> Z -> Prop) : Prop :=
  forall a n : Z, 0 <= n ->
    (forall x, a <= x < a + n ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.ro_addr DUSImg.psegsUS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)
       = true) ->
    str_out a n.

 
Lemma gz_str_out_ro_U : forall F LA, GZ_STR_OUT_RO (ArmStmtSU.str_outSU F LA).
Proof.
  intros F LA a n Hn H. unfold ArmStmtSU.str_outSU. split; [exact Hn|].
  intros x Hx. right; right; right. exact (H x Hx).
Qed.
