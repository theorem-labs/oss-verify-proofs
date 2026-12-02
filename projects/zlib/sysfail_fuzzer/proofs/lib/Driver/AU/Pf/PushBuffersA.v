(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DeflateResetContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require A_minvA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ArmStmtSAU.
Import ListNotations. Local Open Scope Z_scope.

Lemma buffers {rc : runConstT} {librep} F FB R d s m c :
  MemInvAc librep HP AI (arm_ctxA F FB) R d s m c ->
  zt_in_ok (d_t d) = true /\ zt_out_ok (d_t d) = true /\
  exists sin sout, 0 < sin < 2^64 /\ 0 < sout < 2^64 /\
    rw_cells psegsAUS m AddrAUS.d_sc_in [C8 (wz sin)] /\
    rw_cells psegsAUS m AddrAUS.d_sc_out [C8 (wz sout)].
Proof.
  intros (la & lb & err & _ & _ & _ & _ & scratch & heap & _).
  destruct scratch as (inp & out & _ & _ & la0 & p1 & p2 & p3 & p4 & a1 & a2 & a3 & a4 &
                       j1 & j2 & j3 & layout & in_cell & out_cell & _).
  assert (blocks : forall p a n, In (p,a,n) [(p2,a2,16400);(p1,a1,8208)] ->
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk a (a+n)).
  { intros p a n member. assert (inside : In (p,a,n) (ac_lb (arm_ctxA F FB) ++ la ++ lb)).
    { apply in_or_app; right. apply in_or_app; left. rewrite layout. apply in_or_app; right.
      cbn in member |- *. tauto. }
    exact (proj1 (A_minvA.blkA_range AI _ _ _ (arm_ctxA F FB) la lb _ (p,a,n) heap inside)). }
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ (blocks p1 a1 8208 ltac:(cbn;tauto))) as (_ & il & _ & ih).
  pose proof (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW.ABase.ablk_lin _ _ (blocks p2 a2 16400 ltac:(cbn;tauto))) as (_ & ol & _ & oh).
  split; [exact inp|]. split; [exact out|]. exists (a1+16), (a2+16).
  split; [lia|]. split; [lia|]. exact (conj in_cell out_cell).
Qed.
