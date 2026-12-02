(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require Import SnapshotContextA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_ser_callS SnapshotPrivateA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require Import ArmFrameKitSA.
Import ListNotations.
Local Open Scope Z_scope.
Section Frame.
Context {rc:runConstT}.
Lemma saved F K SPE m m' ofs cells : spctx_okSA F K SPE -> presFA AI F (SA_ser_callS.winSerSA F) m m' ->
  0<=ofs -> ofs+Z.of_nat (cells_size cells)<=384 ->
  rw_cells psegsAS m (ac_sp F+ofs) cells -> rw_cells psegsAS m' (ac_sp F+ofs) cells.
Proof.
  intros SP PR A B H. close_ctxSA F K SPE SP. eapply rw_cells_eqon;[exact H|]. intros a RA. unfold ATOP_MIN in AL. unfold ARM_STACK_A in ALS.
  apply PR;[destruct CS;lia|left;split;[destruct CS;lia|]].
  unfold SA_ser_callS.winSerSA,winVA,SA_TR_SER,SA_V_SIZE in *;unfold ARM_STACK_A in ALS;lia.
Qed.
Lemma saved_slots F SPE k slots sv m : sprivSA F SPE k slots sv m ->
  exists v8 v16 v24 v32 v56, rw_cells psegsAS m (ac_sp F+8) [C8 v8;C8 v16] /\
    rw_cells psegsAS m (ac_sp F+24) [C8 v24;C8 v32] /\ rw_cells psegsAS m (ac_sp F+56) [C8 v56].
Proof.
  intros ((X & sh & sn & q & pad & C) & _). exists (sx_8 X),(sx_16 X),(sx_24 X),(sx_32 X),(sx_56 X).
  split;[exact (rw_cells_takeSA _ _ _ 2 (rw_cells_skipSA _ _ _ 1 C))|].
  split;[exact (rw_cells_takeSA _ _ _ 2 (rw_cells_skipSA _ _ _ 3 C))|exact (rw_cells_takeSA _ _ _ 1 (rw_cells_skipSA _ _ _ 7 C))].
Qed.
End Frame.
