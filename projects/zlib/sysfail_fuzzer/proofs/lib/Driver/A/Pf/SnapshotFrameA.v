(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require ASpKitFSA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Stdio_pure.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache.

Section Geometry.
Context {rc : runConstT}.
Lemma frame F K SPE RNG d st m c k s sv :
  spctx_okSA F K SPE -> fpA F RNG -> MemInvAc LR HP AI F RNG d st m c ->
  sprivSA F SPE k s sv m ->
  VAT psegsAS m (V_A F) c /\ vmc_wf c /\ vm_rel HP (ac_pay F) (ac_cfg F) d c /\
  mem_inv psegsAS m /\ stk psegsAS m (ac_lo F) (ac_sp F) /\
  V_A F + VSIZE <= ac_lo F /\ ac_lo F + 4096 <= ac_sp F-16 /\
  rng RNG (V_A F) VSIZE /\ (forall off n, -16<=off -> off+n<=408 -> 0<=n -> rng RNG (ac_sp F+off) n) /\
  rw_cells psegsAS m (ac_sp F+344) [C8 (wz SA_FNV_PRIME)] /\
  exists h l t pad, rw_cells psegsAS m (ac_sp F+SA_TR_SER) [C8 h;C8 l;C4 t;CB 4 pad].
Proof.
  intros SP FP MC ((X & sh & sn & q & pad & C) & _). apply MemInvAc_iff in MC. destruct MC as (la & lbl & er & MO).
  close_ctxSA F K SPE SP.
  pose proof (minv_wfcA LR HP AI _ _ _ _ _ c la lbl er AOK MO) as CWF.
  pose proof MO as (V & REL & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & MI & ST & _).
  pose proof FP as (STACK & _ & _ & _ & _ & VR & _).
  pose proof (ASpKitFSA.al_top_speSA F K SPE SP) as TOPS.
  split;[exact V|]. split;[exact CWF|]. split;[exact REL|]. split;[exact MI|]. split;[exact ST|].
  split;[exact VLO|]. split;[unfold ARM_STACK_A in ALS;lia|]. split;[exact VR|].
  split; [intros off n low high size; eapply rng_sub; [exact STACK|unfold ARM_STACK_A in ALS;lia|destruct CS;lia]|].
  split;[exact (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 43 C))|].
  exists sh,sn,q,pad. exact (rw_cells_skipSA _ _ _ 48 C).
Qed.
End Geometry.
