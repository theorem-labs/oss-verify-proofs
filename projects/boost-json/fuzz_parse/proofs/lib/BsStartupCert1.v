(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3: lemmas added for the revision. *)
(* Modified by Theorem Labs, 2026-12: the shape and the certificate for each CONFIG_RSEQ value stand in BsStartupCert1_r0.v and BsStartupCert1_r1.v; this file binds their names and joins the two values. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.Proofs.boost_json.fuzz_parse.lib Require Import AxSymExec3 AsanPlanCore AsanPlan AsHSTab
  BsStartupPlan BothImages BothPlanImages BsStartup AsanPlanF AsPlanRegen BsStartupHS1.
Import ListNotations. Import AX2. Import AP.
Open Scope Z_scope.
Unset Lia Cache.
From OSSVerify.Proofs.boost_json.fuzz_parse.lib Require BsStartupCert1_r0 BsStartupCert1_r1.

Notation startup_shape_r0 := BsStartupCert1_r0.startup_shape_r0.
Notation startup_shape_holes_r0 := BsStartupCert1_r0.startup_shape_holes_r0.
Notation startup_cert_r0 := BsStartupCert1_r0.startup_cert_r0.
Notation startup_shape_r1 := BsStartupCert1_r1.startup_shape_r1.
Notation startup_shape_holes_r1 := BsStartupCert1_r1.startup_shape_holes_r1.
Notation startup_cert_r1 := BsStartupCert1_r1.startup_cert_r1.

From Ltac2 Require Import Ltac2 Constr Std Control.

Definition startup_shape_k (b : bool) : shape := if b then startup_shape_r1 else startup_shape_r0.
Lemma startup_shape_holes_k : forall b, holes_only (startup_shape_k b) = true.
Proof. intros b. ltac1:(destruct b; [exact startup_shape_holes_r1 | exact startup_shape_holes_r0]). Qed.
Lemma startup_cert_k : forall k : LinuxProcessSemantics.LinuxProcessSem.State.KernelBuild,
  check ASEGS (mk_itab_ranges ASEGS startup_plan_xranges) BOTH_H NX0 AsanInit.LIMIT XN0 XE0 XB0 (HS1_asan_k (LinuxProcessSemantics.LinuxProcessSem.State.kb_rseq k))
    CERT_KC0 CERT_BFUEL CERT_FUEL None (hinit (rseq_z (LinuxProcessSemantics.LinuxProcessSem.State.kb_rseq k))) startup_plan_k
    = COk (startup_shape_k (LinuxProcessSemantics.LinuxProcessSem.State.kb_rseq k)).
Proof. intros k. ltac1:(destruct (LinuxProcessSemantics.LinuxProcessSem.State.kb_rseq k); [exact startup_cert_r1 | exact startup_cert_r0]). Qed.
