(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Api14.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Total.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Copy Require Combined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateCopy Require Spec Model.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA A_dcMidC A_dcTopC A_dcInstC.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA A12_keepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).

Definition image := Copy.Combined.image AI reserved ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A
  5 AddrAUS.f_deflateCopy A_dcMidC.DC_STACK_C A_dcTopC.TRS_DC.

Theorem verified : DeflateCopy.Spec.contract image.
Proof.
  exact (Copy.Combined.lift _ _ _ _ _ Api14.deflateCopy14_m _ _ _ _
    (A_dcInstC.deflateCopy_AI_closed AI reserved)).
Qed.

Definition provider : DeflateCopy.Model.implementation :=
  Total.link DeflateCopy.Spec.model image verified
    (Copy.Combined.semantics AI reserved ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A
      5 AddrAUS.f_deflateCopy A_dcMidC.DC_STACK_C A_dcTopC.TRS_DC).

Definition copy := Copy.Combined.lower AI reserved ZdRepA.srep_defA LibRepA.def_blksA A12_keepA.keep_def12A
  Api14.deflateCopy14_m 5 AddrAUS.f_deflateCopy A_dcMidC.DC_STACK_C A_dcTopC.TRS_DC
  (Total.verified provider).
End Link.
