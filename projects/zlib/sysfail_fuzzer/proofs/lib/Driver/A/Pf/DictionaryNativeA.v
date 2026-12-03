(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require CoreCallsA.
#[export] Abbreviation note := CoreCallsA.note_call.
#[export] Abbreviation report := CoreCallsA.report_call.
Ltac format fp inv := vm_compute;reflexivity.
