(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzCallA GzCallInstSA.

#[local] Abbreviation gzc_rt_cellsA := GzCallInstSA.gzc_rt_cellsA.

Section GzCallInstRtSA.
  Context {rc : runConstT}.

   
  Lemma gzc_rt_cells_lawA : GzCallA.GZA_RT_CELLS gzc_rt_cellsA.
  Proof. unfold GzCallA.GZA_RT_CELLS. intros m H. exact (proj1 H). Qed.
End GzCallInstRtSA.
