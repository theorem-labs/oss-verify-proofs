(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
Import ListNotations. Local Open Scope Z_scope.
Lemma listed L : ArmStmtSAU.atraces_okA L ->
  In [ABase.AMALLOC_PC; AddrAUS.f_updatewindow+0xf4] (ABase.al_U L).
Proof.
  intro rows;apply (ArmStmtSAU.atraces_inA L _ rows).
  unfold ArmStmtSAU.ATRACES_A;repeat first [left;reflexivity|right].
Qed.
