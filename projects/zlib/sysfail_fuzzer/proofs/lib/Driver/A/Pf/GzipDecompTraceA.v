(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS ArmStmtSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
Import ListNotations. Local Open Scope Z_scope.

Lemma listed L : ArmStmtSA.atraces_okA L ->
  In [ABase.AMALLOC_PC; AddrAS.f_updatewindow+0xd8; AddrAS.f_gz_decomp+232] (ABase.al_U L).
Proof.
  intro rows;apply (ArmStmtSA.atraces_inA L _ rows).
  unfold ArmStmtSA.ATRACES_A;repeat first [left;reflexivity|right].
Qed.



Lemma window L m (sp : word) p :
  ArmStmtSA.atraces_okA L -> 0 <= p <= bv_unsigned sp ->
  exists tail, ABase.uchain m (ABase.al_top L) ABase.AMALLOC_PC (bv_unsigned sp)
                 (bv_unsigned (Z_to_bv 64 p)) (ABase.UDEPTH-1) tail /\
    In ([ABase.AMALLOC_PC; AddrAS.f_updatewindow+0xd8;
         bv_unsigned (Z_to_bv 64 (AddrAS.f_gz_decomp+232))] ++ tail) (ABase.al_U L).
Proof.
  intros rows bounds.
  pose proof (bv_unsigned_in_range 64 sp) as sp_range.
  change (0 <= bv_unsigned sp < 2^64) in sp_range.
  replace (bv_unsigned (Z_to_bv 64 p)) with p by (symmetry; apply wa_unsigned; lia).
  exists []. split.
  - apply ABase.uc_stop. lia.
  - rewrite app_nil_r. exact (listed L rows).
Qed.
