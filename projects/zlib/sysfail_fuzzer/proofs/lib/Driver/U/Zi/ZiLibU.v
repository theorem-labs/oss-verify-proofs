(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp Require ZiStmtDU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiInit2U ZiApiU ZiGetDictU ZiMarkU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RF_malloc_spec RF_free_spec.

Section ZiLibU.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.

  Theorem zi_libDU_ok :
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Sp.ZiStmtDU.zi_libDU
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiRepU.srep_inf.
  Proof.
    constructor;
      [ exact (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiInit2U.init2_U_ok
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_malloc_spec.rmalloc_spec
                 OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RF_free_spec.rfree_spec_proof)
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiApiU.prime_U
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiGetDictU.getdict_U
      | exact OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi.ZiMarkU.mark_U ].
  Qed.
End ZiLibU.
