(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From LinuxProcessSemantics.Riscv Require Import Prelude.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg SAUSpFrame ArmStmtSAU SAUSpInv.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require Import ASpKitBSAU.
Import ListNotations.
Open Scope Z_scope.

Lemma VOP_format_cellsSAU {rc : runConstT} : forall F K SPE s sv m,
  sprivSAU F SPE s sv m -> slots_invSAU F K s ->
  rw_cells psegsAUS m (ac_sp F + 80) [C8 (Z_to_bv 64 SAU_FMT_SNAP)] /\
  rw_cells psegsAUS m (ac_sp F + 88) [C8 (Z_to_bv 64 SAU_FMT_ALLOCS)] /\
  rw_cells psegsAUS m (ac_sp F + 208) [C8 (Z_to_bv 64 SAU_FMT_SHORT)].
Proof.
  intros F K SPE s sv m (_ & slots & _) [ctx _].
  destruct ctx as (_ & _ & _ & _ & _ & _ & snap & allocs & _ & _ & _ & _ & _ & _ & _ & short & _).
  unfold SAU_SLOT_OFF in slots. split; [| split].
  - pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 7 slots)) as W.
    change (rw_cells psegsAUS m (ac_sp F + 24 + 56) [C8 (Z_to_bv 64 (ta_fmt_snap s))]) in W.
    replace (ac_sp F + 80) with (ac_sp F + 24 + 56) by lia. rewrite <- snap. exact W.
  - pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 8 slots)) as W.
    change (rw_cells psegsAUS m (ac_sp F + 24 + 64) [C8 (Z_to_bv 64 (ta_fmt_allocs s))]) in W.
    replace (ac_sp F + 88) with (ac_sp F + 24 + 64) by lia. rewrite <- allocs. exact W.
  - pose proof (rw_cells_takeSAU _ _ _ 1 (rw_cells_skipSAU _ _ _ 23 slots)) as W.
    change (rw_cells psegsAUS m (ac_sp F + 24 + 184) [C8 (Z_to_bv 64 (ta_fmt_short s))]) in W.
    replace (ac_sp F + 208) with (ac_sp F + 24 + 184) by lia. rewrite <- short. exact W.
Qed.
