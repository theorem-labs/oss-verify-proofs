(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: regenerated for libreac/fuzz_pcap's asan image by mkfiles.py (sha256 8e6d8a8535c7; internal record) (the image module, the fuel constants and the certificate statement); module paths changed, ...Proofs.cgif.cgif_file_fuzzer.lib.A -> ...Proofs.libreac.fuzz_pcap.lib.A and ...Proofs.cgif.cgif_file_fuzzer.lib -> ...Proofs.libreac.fuzz_pcap.lib.Reusable *)
(* Modified by Theorem Labs, 2026-10-29: `startup_shape` is NOT the donor's; it is this unit's own, taken from the asan certificate run AB1m.v (sha256 4d6fc40da809; internal record) (pass 2 on a build machine, log cert.log (sha256 bc8eb9989917; internal record): Cert.vo rc 0, `check ... = COk` with exactly this shape, 592.1 s of vm_compute, over the AB01 of the same run -- all 50 hand-off states walked, none filled).  The ten holes the case split uses are 0, 1, 8, 9, 16, 17, 24, 25, 32, 36. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3, with libreac/fuzz_boxreg's port of its copy of this file (changed startup_shape, startup_cert). *)
(* Modified by Theorem Labs, 2026-10-29: this file ENDS after `startup_cert`.  The donor's proof half (AB1m.v:37-62: `#[local] Instance tfibcert_fx`, `Section a` and `Theorem tfib_startup_closed`) is cut out, per the split ruling: it belongs to a Theorem Labs lane's lib/A/AB1mClosed.v, on a working branch, and keeping it here would prove one theorem in two files.  The Require / Import list above is left exactly as the generator wrote it -- an import that only the cut half needed is harmless, and AB1mClosed may need the same modules. *)
(* Modified by Theorem Labs, 2026-11: relocated from projects/libreac/fuzz_pcap/proofs/lib/A/AB1m.v (theorem-labs/oss-verify-proofs commit 4da4174b) to another project's asan build: module paths; this file holds the donor's `startup_cert` at CONFIG_RSEQ flag false (rseq_z false = 0), the other flag is in A/AB1m1.v, so the build checks the two side by side; the check is the donor's. *)
(* Modified by Theorem Labs, 2026-11: relocated from another project's lib/A/AB1m0.v to the same project's asan-ubsan build by a script outside the tree: addresses through lib/B/SymB.v (each the instruction or object paired with the asan build's), module paths of lib/B, the AsanUbsan image; then the certificate split by arm for the asan-ubsan twin, so that the build checks the arms of the first case split on separate cores (B/AB1mX.v): the marked plan and the arms' check here, each arm's certificate in AB1m0_<i>.v, put together in AB1m0.v under the statement lib/A/AB1m0.v has. *)
(* Modified by Theorem Labs, 2026-12: copied from another project's file (SHA-256 at file's end) for this harness's asan build's budget witness, with its module paths and imports changed. *)
(* The start-up plan at CONFIG_RSEQ flag false with the arms of its continuation's first case split replaced by
   markers, the arms' check, and each arm's fuel, state and shape. *)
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
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import PlanRegen_w.
From OSSVerify.Proofs.plugin_hostd.fuzz_command.lib.BudgetWit.AW Require Import YB1mX_w.
(* marker [YB1mX_w.MARK0 + i] stands for arm i of BudgetWit/AW/AB01r0_ws.v *)
Definition MK_0 (h : nat) : option plan :=
if Nat.leb YB1mX_w.MARK0 h then match nth_error ARMS_0 (h - YB1mX_w.MARK0) with Some ap => Some (snd ap) | None => None end else None.
Definition PM_0 : plan := YB1mX_w.mark_plan SPM_0 (startup_plan_tfib_r (rseq_z false)).
Lemma PM_0_ok : YB1mX_w.psubst MK_0 PM_0 = startup_plan_tfib_r (rseq_z false).
Proof. vm_cast_no_check (@eq_refl plan (startup_plan_tfib_r (rseq_z false))). Qed.
(* the certificate's own check of the arm a marker stands for *)
Definition X_0 (h f : nat) (lc : option loopctx) (cs : acs) : cres :=
match MK_0 h with
| Some q => check TSEGS IT0 TFIB NX0G YA02_w.LIMIT (rseq_z false) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z false)) hole_le_tfib KC0 BFUEL f lc cs q
| None => CErr 0 PContra cs
end.
Lemma X_0_ok : forall h q f lc cs s, MK_0 h = Some q -> X_0 h f lc cs = COk s ->
check TSEGS IT0 TFIB NX0G YA02_w.LIMIT (rseq_z false) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z false)) hole_le_tfib KC0 BFUEL f lc cs q = COk s.
Proof. intros h q f lc cs s E. unfold X_0. rewrite E. exact (fun H => H). Qed.
(* arm i: the fuel [check] has left at its marker, the state the run gives it (BudgetWit/AW/AB01r0_ws.v), and its part of
   [startup_shape] *)
Definition FA_0 (i : nat) : nat := (FUEL - match YB1mX_w.pdepth (YB1mX_w.MARK0 + i) PM_0 with Some d => d | None => O end)%nat.
Definition CSA_0 (i : nat) : acs := fst (nth i ARMS_0 (JS_STOP, PContra)).
Definition SHA_0 (i : nat) : shape := YB1mX_w.sproj (nth i SPATH_0 []) startup_shape.
(* SHA-256 of the other project's file named above: 8a4d80a545fbfc2f5454a350f72bdb9b3dcf8155dbafc28628350a3decc64a70 *)
