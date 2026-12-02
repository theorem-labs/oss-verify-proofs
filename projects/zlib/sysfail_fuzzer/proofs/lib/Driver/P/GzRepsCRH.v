(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg GzStateP GzRepsC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS GzReadM.

Lemma GZRH_inst : forall m L p g,
  GzStateP.gz_handle_inv DPSImg.psegsS GzRepsC.gz_defrepC GzRepsC.gz_infrepC GzRepsC.gz_rhinvC GzRepsC.gz_whinvC m L p g ->
  GzStateS.gz_mode g = GzStateS.GZ_READ -> GzReadM.gz_rhinv g.
Proof. intros m L p g (_ & RH & _) RD. exact (proj1 (RH RD)). Qed.
