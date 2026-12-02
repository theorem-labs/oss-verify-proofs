(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require KitFacts.    
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require LR_FD_RANGE_lawS.
Open Scope Z_scope.

Theorem lr_fd_range_ok : forall srep_def srep_inf trep tfp,
  LR_FD_RANGE_lawS.LR_FD_RANGE_lawS (LibRepP.librepP srep_def srep_inf trep tfp).
Proof.
  intros srep_def srep_inf trep tfp m d ps LA LBL i fd (HA & LX) Hf.
  pose proof (LibRepP.lux_h16 LX) as H16.
  rewrite KitFacts.nthN_nth in Hf.
  destruct (Nat.lt_ge_cases (N.to_nat i) 16) as [Hi | Hi].
  - pose proof (LibRepP.lux_slot_rep LX (N.to_nat i) Hi) as (_ & _ & R).
    rewrite Hf in R. exact (proj2 (proj2 R)).
  - rewrite nth_overflow in Hf by lia. discriminate Hf.
Qed.
