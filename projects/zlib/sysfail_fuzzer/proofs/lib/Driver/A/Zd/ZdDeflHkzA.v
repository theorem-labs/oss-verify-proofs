(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require GzRepsCA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdDeflW4A ZdDeflNiA.

Section ZdDeflHkzA.
  Context {rc : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib.RunConst.runConstT}.
  Variable AI : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW.AMalloc_iface.AMallocIface.

   
  Definition HKZ_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflW4A.deflate_hkA1 AI
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.HKA_ZC.

   
  Definition HNZ_stmtA : Prop :=
    OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd.ZdDeflNiA.deflate_hkNiA AI (fun _ _ _ _ => True)
      OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.GzRepsCA.HKA_ZC.
End ZdDeflHkzA.
