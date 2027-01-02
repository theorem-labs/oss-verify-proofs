(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFl4.v, with its module paths changed and its addresses moved to libreac/fuzz_knock's ASan build; AB1v's tfibsegs is A/AWalkFw0.v's. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/A/AFl4.v (donor image sha256 61768cf4739b), with its module paths changed and its addresses moved to reac-pw/fuzz_qdisc's ASan build. *)
(* Modified by Theorem Labs, 2026-12: the walk is replaced by the instance of AX/UnwP.v's unw_ok at this build's image record I_A (A/AImg.v), whose certificate unw_cert (AX/UnwW.v) is evaluated here once; the statement of tfib_unwind_ok is unchanged. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YM05.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.A Require Import AFl0 AImg.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AX Require Import UnwW UnwP.
Lemma unw_cert_A : unw_cert I_A = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Section e. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Theorem tfib_unwind_ok : tfib_unwind_spec.
Proof. exact (unw_ok I_A I_A_ok (unw_cert_sound I_A unw_cert_A)). Qed.
End e.
