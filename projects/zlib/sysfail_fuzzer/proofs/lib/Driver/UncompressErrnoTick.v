(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zc Require ZcLogU2D.

Local Open Scope Z_scope.

Lemma initialize errno tick schedule config :
  ZcLogU2D.u2cell errno tick schedule config (tick + 1) = errno.
Proof.
  unfold ZcLogU2D.u2cell. rewrite (proj2 (Z.eqb_neq (tick + 1) (tick + 2)) ltac:(lia)). reflexivity.
Qed.

Lemma decode errno tick schedule config before after :
  tick + 1 <= before -> before <= after <= tick + 2 ->
  (if after =? before then ZcLogU2D.u2cell errno tick schedule config before
   else if DslState.aef_bit schedule (DslState.sched_ext config) before then Z_to_bv 64 12
   else ZcLogU2D.u2cell errno tick schedule config before) =
  ZcLogU2D.u2cell errno tick schedule config after.
Proof.
  intros lower bounds. destruct (Z.eqb_spec after before) as [->|distinct]; [reflexivity|].
  assert (before = tick + 1) by lia. assert (after = tick + 2) by lia. subst before after.
  rewrite initialize. unfold ZcLogU2D.u2cell. rewrite Z.eqb_refl. reflexivity.
Qed.
