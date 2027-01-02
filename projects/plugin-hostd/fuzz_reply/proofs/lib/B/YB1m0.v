(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-10: plugin-hostd/fuzz_reply's asan-ubsan image; module paths changed. The certificate's data (lib/B/YB01, YB03, YB05's whole-text itab ranges and its 24-pair tail, YB12) is fuzz_reply's own, collected by the start-up collector; the donor's checker computes the same startup_shape on it (MEASURED: ZStartColRB/CertLemmaB.vo, rc=0, 850 s, replyB/certlemma.log (sha256 be152879e61a; internal record)) *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the revision's launch (CONFIG_RSEQ-sized auxv, execfn, group id, launch premises); the input-owned, top-anchored launch stack; the start-up certificate per CONFIG_RSEQ flag with states computed in the build). *)
(* Modified by Theorem Labs, 2026-12: made from this harness's lib/B/YB1m.v: its startup_cert at CONFIG_RSEQ flag 0 (rseq_z false), by the same check. *)
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.plugin_hostd.fuzz_reply.images Require Import AsanUbsan.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YK11 YK15 YK18 YK00 YK04 YK05 YK0c YK0e YK0f YK09 YK0a.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import
YA01 YA0c YA0e YA0d YA0f YA02 YA00 YA0h.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YB12 YB1h YB1k.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.Reusable Require Import YB1j.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YB1p YB1l YB05 YB01r.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
From OSSVerify.Proofs.plugin_hostd.fuzz_reply.lib.B Require Import YB1md.
Lemma startup_cert_0 :
check TSEGS IT0 TFIB NX0G YA02.LIMIT (rseq_z false) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z false)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z false) TFIB) (startup_plan_tfib_r (rseq_z false))
= COk startup_shape.
Proof. vm_cast_no_check (@eq_refl cres (COk startup_shape)). Qed.
