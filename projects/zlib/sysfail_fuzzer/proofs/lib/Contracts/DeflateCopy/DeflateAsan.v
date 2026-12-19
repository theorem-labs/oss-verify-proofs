(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require Spec Model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zd Require ZdRepA A_dcMidC A_dcTopC A_dcInstC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Sp Require LibRepA A12_keepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require AsanCalleeR6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Zd Require ZdDeqCopy14U ZdRdiCopy14U.

Section Link.
Context {rc : runConstT}.
Variable AI : A.AsanW.AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).

Definition image := Copy.Asan.image AI reserved A.Zd.ZdRepA.srep_defA A.Sp.LibRepA.def_blksA A.Sp.A12_keepA.keep_def12A
  5 AddrAS.f_deflateCopy A.Zd.A_dcMidC.DC_STACK_C A.Zd.A_dcTopC.TRS_DC.

Theorem verified : DeflateCopy.Spec.contract image.
Proof.
  exact (Copy.Asan.lift _ _ _ _ _ Api14.deflateCopy14_m _ _ _ _
    (A.Zd.A_dcInstC.deflateCopy_AI A.D6A.AsanCalleeR6a.asan_memcpy_run6aR_ok
      ZdDeqCopy14U.deqs_flip_dcpy14 ZdRdiCopy14U.rdi_dcpy14 ZdDeqCopy14U.ph_of_deqs_flip AI reserved)).
Qed.

Definition provider : DeflateCopy.Model.implementation :=
  Total.link DeflateCopy.Spec.model image verified
    (Copy.Asan.semantics AI reserved A.Zd.ZdRepA.srep_defA A.Sp.LibRepA.def_blksA A.Sp.A12_keepA.keep_def12A
      5 AddrAS.f_deflateCopy A.Zd.A_dcMidC.DC_STACK_C A.Zd.A_dcTopC.TRS_DC).

Definition copy := Copy.Asan.lower AI reserved A.Zd.ZdRepA.srep_defA A.Sp.LibRepA.def_blksA A.Sp.A12_keepA.keep_def12A
  Api14.deflateCopy14_m 5 AddrAS.f_deflateCopy A.Zd.A_dcMidC.DC_STACK_C A.Zd.A_dcTopC.TRS_DC
  (Total.verified provider).
End Link.
