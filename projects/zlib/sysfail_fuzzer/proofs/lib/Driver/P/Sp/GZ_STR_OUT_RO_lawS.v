(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg ArmStmtS.
Open Scope Z_scope.

 
Definition GZ_STR_OUT_RO (str_out : Z -> Z -> Prop) : Prop :=
  forall a n : Z, 0 <= n ->
    (forall x, a <= x < a + n ->
       OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.ro_addr DPSImg.psegsS (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.Mem.wa x)
       = true) ->
    str_out a n.

 
Lemma gz_str_out_ro_P : forall F LA, GZ_STR_OUT_RO (ArmStmtS.str_out F LA).
Proof.
  intros F LA a n Hn H. unfold ArmStmtS.str_out. split; [exact Hn|].
  intros x Hx. right; right; right. exact (H x Hx).
Qed.
