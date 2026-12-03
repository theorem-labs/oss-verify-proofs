(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require Import DriverAstrResetContextAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require MutateAllocationAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require SpillFrameAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import ABytes.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require FreeFrameBand.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver Require MutateModel.
Import ListNotations. Local Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).
Section Return.
Context {rc:runConstT}.
Definition locals F FB sv m bit mode n :=
  (exists lo mid,dframeA F FB lo mid sv m) /\
  rw_cells psegsAUS m (ac_s1 F+64) [C8 (wz (MutateModel.kind bit))] /\
  rw_cells psegsAUS m (ac_s1 F+72) [C8 (wz (Z.b2z bit))] /\
  rw_cells psegsAUS m (ac_s1 F+80) [C8 (wz (Z.of_N mode))] /\
  rw_cells psegsAUS m (ac_s1 F+88) [C8 (wz (V_A F))] /\
  rw_cells psegsAUS m (ac_s1 F+112) [C8 (wz n)].
Lemma initial F FB sv m bit mode pv n len mask :
  MutateAllocationAU.Frame.frame F FB sv m (wz n) ->
  MutateAllocationAU.saved F m bit mode pv n len mask -> locals F FB sv m bit mode n.
Proof.
  intros frame (_ & pair & modecell & vm).
  destruct (proj1 (rw_cells_app _ _ _ [C8 (wz (MutateModel.kind bit))] [C8 (wz (Z.b2z bit))]) pair) as (kind & flag).
  change (rw_cells psegsAUS m (ac_s1 F+64+8) [C8 (wz (Z.b2z bit))]) in flag.
  replace (ac_s1 F+64+8) with (ac_s1 F+72) in flag by lia.
  split;[exact (MutateAllocationAU.Frame.pack F FB sv m (wz n) frame)|].
  destruct frame as (_ & _ & _ & size & _). exact (conj kind (conj flag (conj modecell (conj vm size)))).
Qed.

Lemma preserve F FB sv m mx bit mode n W :
  actx_okA F -> ac_sp F=ac_s1 F+SAU_DS_FRAME -> locals F FB sv m bit mode n ->
  munch W m mx -> wmono psegsAUS m mx -> stk psegsAUS mx (ac_lo F) (ac_sp F) ->
  (forall a z,ac_s1 F+48<=a -> disjoint_from W a z) -> locals F FB sv mx bit mode n.
Proof.
  intros (_ & low & depth & _) top ((lo & mid & frame) & kind & flag & modecell & vm & size) writes mono stack apart.
  unfold ARM_STACK_A in depth. unfold SAU_DS_FRAME in top.
  destruct (FreeFrameBand.stack_bytes psegsAUS mx _ _ (ac_s1 F) 96 stack ltac:(lia) ltac:(lia)) as (lo' & fresh).
  split.
  - exists lo',mid. eapply SpillFrameAU.dframeA_respillSA;[exact frame|exact writes|apply apart;lia|exact fresh].
  - assert (keep:forall a cells,ac_s1 F+48<=a -> rw_cells psegsAUS m a cells -> rw_cells psegsAUS mx a cells).
    { intros a cells above data. eapply rw_cells_transport;[exact data|exact writes|exact mono|now apply apart]. }
    do 4 (split;[apply keep;first [lia|assumption]|]). apply keep;first [lia|assumption].
Qed.
End Return.
