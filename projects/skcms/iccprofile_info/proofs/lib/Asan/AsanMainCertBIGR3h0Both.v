(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-11: the stack floor is -6144513, was -8388608, as LPS 727298f3's stack window allows, and the certificates are stated once per CONFIG_RSEQ layout (modules R1 and R0), against hand-off, join and loop states that MainRegen's collector computes in the build from the computed start-up hand-off state, in place of the recorded hole states, and the XJT leaves are checked from this file's own computed hand-off states. *)
(* [comment removed for export] *)
(* Modified by Theorem Labs, 2026-12: the plans and the two modules are moved to AsanMainCertBIGR3h0Both_plans.v, AsanMainCertBIGR3h0Both_R1.v and AsanMainCertBIGR3h0Both_R0.v. *)
From OSSVerify.Proofs.skcms.iccprofile_info.lib.Asan Require Export AsanMainCertBIGR3h0Both_plans.
From OSSVerify.Proofs.skcms.iccprofile_info.lib.Asan Require AsanMainCertBIGR3h0Both_R1 AsanMainCertBIGR3h0Both_R0.
Module R1 := AsanMainCertBIGR3h0Both_R1.R1.
Module R0 := AsanMainCertBIGR3h0Both_R0.R0.
