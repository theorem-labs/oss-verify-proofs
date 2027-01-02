(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateEnd Require ReleaseDeflateCombined.
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require GzipInitLayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require ZcHkStmtA ZcHkStmtAE
  CompressClientHeapAU CompressEndStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdInitTopZcA2.

Section Initialization.
  Context {rc : runConstT}.
  Variable resv : list (Z * Z).

  Theorem initialize entry : ZcHkStmtAE.deflateInit2_zcA_e (CompressClientHeapAU.allocator entry) resv.
  Proof.
    apply ZdInitTopZcA2.deflateInit2_zcA_e_ok.
    - apply CompressClientHeapAU.free_stdout.
    - exact GzipInitLayoutA.errno.
    - exact GzipInitLayoutA.tables.
    - intros L R st blocks m c b n [heap shadow] listed.
      exact (GzipInitLayoutA.fake L R st blocks m c b n heap listed).
  Qed.

  Theorem release entry : CompressEndStmtA.deflateEnd_hkA
    (CompressClientHeapAU.allocator entry) resv ZcHkStmtA.HKA_ZC ZHooksD.req_zc.
  Proof.
    apply ReleaseDeflateCombined.finish.
    - apply CompressClientHeapAU.free_stdout.
    - exact GzipInitLayoutA.errno.
  Qed.
End Initialization.
