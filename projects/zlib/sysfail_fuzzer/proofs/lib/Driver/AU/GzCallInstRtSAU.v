(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU.

#[local] Abbreviation gzc_rt_cellsA := OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.RtCellsA.rt_cellsA.

Section GzCallInstRtSAU.
  Context {rc : runConstT}.

   
  Lemma gzc_rt_cells_lawA : GzCallAU.GZA_RT_CELLS gzc_rt_cellsA.
  Proof. unfold GzCallAU.GZA_RT_CELLS. intros m H. exact H. Qed.
End GzCallInstRtSAU.
