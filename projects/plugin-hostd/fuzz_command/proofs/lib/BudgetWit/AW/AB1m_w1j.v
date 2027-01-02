(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: regenerated for libreac/fuzz_pcap's asan image by mkfiles.py (sha256 8e6d8a8535c7; internal record) (the image module, the fuel constants and the certificate statement); module paths changed, ...Proofs.cgif.cgif_file_fuzzer.lib.A -> ...Proofs.libreac.fuzz_pcap.lib.A and ...Proofs.cgif.cgif_file_fuzzer.lib -> ...Proofs.libreac.fuzz_pcap.lib.Reusable *)
(* Modified by Theorem Labs, 2026-10-29: `startup_shape` is NOT the donor's; it is this unit's own, taken from the asan certificate run AB1m.v (sha256 4d6fc40da809; internal record) (pass 2 on a build machine, log cert.log (sha256 bc8eb9989917; internal record): Cert.vo rc 0, `check ... = COk` with exactly this shape, 592.1 s of vm_compute, over the AB01 of the same run -- all 50 hand-off states walked, none filled).  The ten holes the case split uses are 0, 1, 8, 9, 16, 17, 24, 25, 32, 36. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3, with libreac/fuzz_boxreg's port of its copy of this file (changed startup_shape, startup_cert). *)
(* Modified by Theorem Labs, 2026-10-29: this file ENDS after `startup_cert`.  The donor's proof half (AB1m.v:37-62: `#[local] Instance tfibcert_fx`, `Section a` and `Theorem tfib_startup_closed`) is cut out, per the split ruling: it belongs to a Theorem Labs lane's lib/A/AB1mClosed.v, on a working branch, and keeping it here would prove one theorem in two files.  The Require / Import list above is left exactly as the generator wrote it -- an import that only the cut half needed is harmless, and AB1mClosed may need the same modules. *)
(* Modified by Theorem Labs, 2026-11: relocated from projects/libreac/fuzz_pcap/proofs/lib/A/AB1m.v (theorem-labs/oss-verify-proofs commit 4da4174b) to another project's asan build: module paths; this file holds the donor's `startup_cert` at CONFIG_RSEQ flag true (rseq_z true = 1), the other flag is in A/AB1m0.v, so the build checks the two side by side; the check is the donor's. *)
(* Modified by Theorem Labs, 2026-11: relocated from another project's lib/A/AB1m1.v to the same project's asan-ubsan build by a script outside the tree: addresses through lib/B/SymB.v (each the instruction or object paired with the asan build's), module paths of lib/B, the AsanUbsan image; then the certificate split by arm for the asan-ubsan twin, so that the build checks the arms of the first case split on separate cores (B/AB1mX.v): the marked plan and the arms' check in AB1mP1.v, each arm's certificate in AB1m1_<i>.v, put together in AB1m1.v under the statement this file had. *)
(* Modified by Theorem Labs, 2026-12: copied from another project's file (SHA-256 on last line) for this harness's asan build's budget witness, with its module paths and imports changed; the arms' certificates are premises of the lemma, so that this file compiles beside them. *)
(* The start-up certificate at CONFIG_RSEQ flag true, from the certificates of the three arms of its first case split. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.plugin_hostd.fuzz_command.images Require Import Asan.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YK11 YK15 YK00 YK04 YK0c YK0e YK0f YK09 YK0a.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import YK18_w YK05_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.Reusable Require Import YA01.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import YA0c_w YA0e_w YA0d_w YA0f_w YA02_w YA00_w YA0h_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.A Require Import AB12.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import AB1h_w AB1k_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import YB1j_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import AB1p_w AB1l_w AB05_w AB01r_w.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import AB1m_wd.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import YB1mX_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import AB1m_wP1.
Lemma startup_cert_1_of_arms :
X_1 (YB1mX_w.MARK0 + 0) (FA_1 0) None (CSA_1 0) = COk (SHA_1 0) ->
X_1 (YB1mX_w.MARK0 + 1) (FA_1 1) None (CSA_1 1) = COk (SHA_1 1) ->
X_1 (YB1mX_w.MARK0 + 2) (FA_1 2) None (CSA_1 2) = COk (SHA_1 2) ->
check TSEGS IT0 TFIB NX0G YA02_w.LIMIT (rseq_z true) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z true)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z true) TFIB) (startup_plan_tfib_r (rseq_z true))
= COk startup_shape.
Proof.
intros HA0 HA1 HA2.
(* [checkX] on the marked plan, with [X_1] at the markers (BudgetWit/AW/YB1mX_w.v checkX_sound) *)
apply (YB1mX_w.check_of_checkX TSEGS IT0 TFIB NX0G YA02_w.LIMIT (rseq_z true) (XNG TSEGS tfib_XN1) XE0 XB0
  (HS_tfib_r (rseq_z true)) hole_le_tfib KC0 BFUEL MK_1 X_1 X_1_ok FUEL None _ PM_1 _ _ PM_1_ok).
(* the run up to the case split and the band arms, computed with the arms' check abstract; the arms'
   certificates, with their states and fuel computed, are then the values at the markers *)
revert HA0 HA1 HA2.
generalize X_1. intros X H0 H1 H2.
vm_compute in H0. vm_compute in H1. vm_compute in H2.
vm_compute.
rewrite H0, H1, H2.
vm_compute. reflexivity.
Qed.
(* SHA-256 of the other project's file named above: 32094027143441306fc4071e0cc9dc386f1462aa3e9eefce38ac8405119d1ed6 *)
