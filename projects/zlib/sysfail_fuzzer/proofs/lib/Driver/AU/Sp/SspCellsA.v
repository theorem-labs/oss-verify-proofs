(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec MState Mem Cells Step InitMem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require Import RunDraw.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg StdioFilesA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require Import AImg ABase ABytes ACanary AHeapP ARepExt.
Import ListNotations.
Open Scope Z_scope.

Section SSPA. Context {rc : runConstT}.

 
Lemma got_ssp_cellA : forall m : word -> option byte,
  (forall i, ARELRO_LO <= i < ARELRO_HI -> m (wa i) = None) ->
  rw_cells asegs m got_ssp [C8 (Z_to_bv 64 ssp_guard)].
Proof.
  intros m RL. unfold got_ssp, ssp_guard.
  assert (RL8 : forall i, 0 <= i < 8 -> m (wa (AddrAUS.a___init_ssp_1 + i)) = None).
  { intros i Hi. apply RL. unfold ARELRO_LO, ARELRO_HI. lia. }
  assert (RB : rw_bytes_b asegs AddrAUS.a___init_ssp_1 (le8 (Z_to_bv 64 AddrAUS.d___stack_chk_guard)) = true)
    by (vm_compute; reflexivity).
  split; [split|].
  - cbn. repeat constructor.
  - cbn [cells_bytes cbytes]. rewrite app_nil_r. unfold bytes_at. rewrite length_le8. split; [lia|]. split; [lia|].
    intros i Hi. unfold mrd. rewrite (RL8 (Z.of_nat i)) by lia.
    do 8 (destruct i as [|i]; [vm_compute; f_equal; apply bv_eq; reflexivity|]). lia.
  - cbn [cells_size csize]. unfold wr_at. split; [lia|]. split; [lia|].
    intros i Hi. replace i with (Z.of_nat (Z.to_nat i)) by lia.
    exact (proj2 (rw_bytes_b_any _ _ m RB ltac:(lia) ltac:(rewrite length_le8; lia) (Z.to_nat i)
                    ltac:(rewrite length_le8; lia))).
Qed.

 
Lemma ssp_cellsA : forall H L RNG st LB m, AHEAP_P H L RNG st LB m -> exists canary, ssp_cells m canary.
Proof.
  intros H L RNG st LB m HP.
  destruct (premap_canary_any m) as [cb CB].
  destruct (c8_of_CB m _ cb CB) as [w [CW _]].
  exists w. unfold ssp_cells. change psegsAUS with asegs.
  split; [exact (got_ssp_cellA m (AHEAP_P_relro H L RNG st LB m HP)) | exact CW].
Qed.

End SSPA.
