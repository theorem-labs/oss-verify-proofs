(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10-29: re-emitted at the release's two-image path lib/ReusableB/YB1m.v with the same content as before, only its Require paths mapped to the release layout (lib.B.A* -> lib.ReusableB.Y*, image-specific Reusable modules -> lib.ReusableB). *)
(* Read from: fuzz_identity.asan-ubsan (libreac/fuzz_identity asan-ubsan) sha256 baf1a4d065e02f55521d39f05d8c8d9ed763a0ef798c70cc3eabe5816ffb3f66; unstripped twin sha256 43b44d50be8a5e68f626662181c9cc17c0e0fef138e55f3c8bab371987a9c064 *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (changed startup_shape, startup_cert, HOLES_sound, tfib_startup_closed; added kb, INP, RZ, Hmb, Hvl). *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2026-12: cut from lib/ReusableB/YB1m.v: its startup_cert at CONFIG_RSEQ flag 0 (rseq_z false), by the same check. *)
From OSSVerify.Proofs.libreac.fuzz_identity.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.EquivalenceDefinition Require Import Equivalence.
From LinuxProcessSemantics.LinuxProcessSem Require Import
BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.libreac.fuzz_identity.images Require Import AsanUbsan.
From OSSVerify.Proofs.libreac.fuzz_identity.lib.Reusable Require Import YK11 YK15 YK18 YK00 YK04 YK05 YK0c YK0e YK0f YK0a. From OSSVerify.Proofs.libreac.fuzz_identity.lib Require Import Reusable.YK09.
From OSSVerify.Proofs.libreac.fuzz_identity.lib.ReusableB Require Import YA01 YA0c YA0e YA0d YA0f YA02 YA00 YA0h.
From OSSVerify.Proofs.libreac.fuzz_identity.lib.ReusableB Require Import YB12 YB1h YB1k.
From OSSVerify.Proofs.libreac.fuzz_identity.lib.ReusableB Require Import YB1j.
From OSSVerify.Proofs.libreac.fuzz_identity.lib.ReusableB Require Import YB1p YB1l YB05 YB01r.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Import ListNotations.
Import AX2. Import AX2S. Import APG. Import APSG. Import APSXG.
Open Scope Z_scope.
From OSSVerify.Proofs.libreac.fuzz_identity.lib.ReusableB Require Import YB1md.
Lemma startup_cert_0 :
check TSEGS IT0 TFIB NX0G YA02.LIMIT (rseq_z false) (XNG TSEGS tfib_XN1) XE0 XB0 (HS_tfib_r (rseq_z false)) hole_le_tfib KC0 BFUEL FUEL None
(init_acs_of_g (rseq_z false) TFIB) (startup_plan_tfib_r (rseq_z false))
= COk startup_shape.
Proof. vm_cast_no_check (@eq_refl cres (COk startup_shape)). Qed.
