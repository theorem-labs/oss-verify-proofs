(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import DeflateResetContextA SA_A04_walk.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require DeflateParamsBodyA DeflateParamsScopeA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ArmStmtSA.
Module Memory := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp.A_minvA.
Import ListNotations.
Local Open Scope Z_scope.

Lemma output_pointer {rc : runConstT} resv F FB R d s m c sv hw p q :
  DeflateParamsBodyA.ctx04 resv F FB sv ->
  DeflateParamsScopeA.frame F FB R d s m c sv hw p q ->
  exists so : Z, 0 <= so < 2^64 /\ mem_inv psegsAS m /\ rw_cells psegsAS m SA4_SCOUT [C8 (wz so)]
    /\ rng R SA4_SCOUT 8 /\ (so = 0 <-> zt_out_ok (d_t d) = false).
Proof.
  intros _ (fp & inv & _).
  destruct (proj1 (Memory.MemInvAc_iff LR HP AI _ _ _ _ _ _ ) inv) as (la & lb & err & model).
  pose proof model as (_ & _ & _ & _ & scratch & heap & _).
  destruct scratch as (_ & enabled & _ & _ & base & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4
                        & input & output & dictionary & layout & _ & cell & _).
  assert (member : In (p2, a2, 16400) (ac_lb (arm_ctxA F FB) ++ la ++ lb)).
  { apply in_or_app; right. apply in_or_app; left. rewrite layout. apply in_or_app; right. cbn. auto. }
  destruct (Memory.blkA_range AI _ _ _ (arm_ctxA F FB) la lb m _ heap member) as [alloc _].
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.ABase.ablk_lin _ _ alloc) as (_ & lo & _ & hi).
  cbn in lo, hi.
  exists (a2 + 16). split; [lia |]. split; [exact (B.minvc_meminv13 LR HP AI _ _ _ _ _ _ inv) |].
  split; [exact cell |]. split.
  - pose proof fp as (_ & _ & image & _).
    eapply OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA.ExecF.rng_sub; [exact image | |];
      vm_compute; easy.
  - rewrite enabled. split; [lia |discriminate].
Qed.
