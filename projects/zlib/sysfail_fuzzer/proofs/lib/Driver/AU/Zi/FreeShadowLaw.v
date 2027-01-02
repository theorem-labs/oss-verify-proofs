(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require AFreeIshzSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface AInstanceFSAU AInstanceIshzSAU.
Class FreeShadowLaw {rc : RunConst.runConstT} (AI : AMalloc_iface.AMallocIface) : Prop :=
  free_shadow : AFreeIshzSAU.AFREE_ISHZ AI.
#[export] Instance free_shadow_driver {rc : RunConst.runConstT} : FreeShadowLaw AInstanceFSAU.AI_SA :=
  AInstanceIshzSAU.AI_SA_free_ishz.
