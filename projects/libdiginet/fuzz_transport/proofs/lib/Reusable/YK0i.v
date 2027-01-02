(* Copyright 2026 Theorem Labs *)
(* SPDX-License-Identifier: MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/YK0i.v, with its module paths changed. *)
(* Modified by Theorem Labs, 2026-10: ported from libreac/fuzz_decode proofs/libreac/fuzz_decode/lib/Reusable/YK0i.v for libdiginet/fuzz_transport; no image value changed; module path OSSVerify.Proofs.libdiginet.fuzz_transport.lib. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the CatSim and MmapSim lemmas ported by name; the LPS 08b1429 lemmas the ported blocks use; the StepFast load lemmas over the vvar branch and the LPS 08b1429 Inductives; the re-run PropExec port; the duplicate model lemmas dropped and the new ones ordered before their first use; the model declarations the ported copies use; wfirst_ok over segs as a parameter; the model's own change in the StepFast lemmas and Inductives; CatSim's WithSegs members back in the section; the CatSim WithSegs regroup; CatSim's pre-section lemmas hoisted out of the section); internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Common.Reusable Require Export YK0i.
