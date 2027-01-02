(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AFl4.v, with its module paths changed and its addresses moved to libreac/fuzz_knock's ASan build; AB1v's tfibsegs is A/AWalkFw0.v's. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_knock/lib/A/AFl4.v (donor image sha256 61768cf4739b), with its module paths changed and its addresses moved to reac-pw/fuzz_qdisc's ASan build. *)
(* Modified by Theorem Labs, 2026-10: derived from lib/A/AFl4.v of this library by derive_y.py: module names A.Axyz -> AU.Yxyz, addresses moved from reac-pw/fuzz_qdisc's asan image to its asan-ubsan image. The Modified-by lines above describe how lib/A/AFl4.v was made and quote that file's asan-image values; the code below carries the asan-ubsan values. *)
(* Modified by Theorem Labs, 2026-12: no longer derived by derive_y.py: the walk is replaced by the instance of AX/UnwP.v's unw_ok at this build's image record I_AU (AU/YImg.v), whose certificate unw_cert (AX/UnwW.v) is evaluated here once; the statement of tfib_unwind_ok is unchanged. *)
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require YZ00.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.Reusable Require Import YK11 YM05.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AU Require Import YFl0 YImg.
From OSSVerify.Proofs.reac_pw.fuzz_qdisc.lib.AX Require Import UnwW UnwP.
Lemma unw_cert_AU : unw_cert I_AU = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Section e. Context {fx : YK11.FPState} {rc : YM05.RunCeil}.
Theorem tfib_unwind_ok : tfib_unwind_spec.
Proof. exact (unw_ok I_AU I_AU_ok (unw_cert_sound I_AU unw_cert_AU)). Qed.
End e.
