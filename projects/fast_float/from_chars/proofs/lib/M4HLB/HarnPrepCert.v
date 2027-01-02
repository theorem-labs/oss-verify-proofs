(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.fast_float.from_chars.lib.Common Require Import FxLin FxCore FxFacts FxPlan.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXC Require Import FxChDen FxChain FxChMain.
From OSSVerify.Proofs.fast_float.from_chars.lib Require Import AAC.AcAst AACB.AcSubst.
From OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB Require Import HarnChain HarnEnt HarnMain HarnCertLib HPFP.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Definition PREP_FINS : list (sst * smodel * ast) := [(HPFP_S, HPFP_M, HPFP_A)].
Definition prep_res : option (list (sst * smodel * ast)) := PCHK [] HARN_PREP ENT_S ENT_M ENT_A.
(* [comment removed for export] *)
Lemma prep_cert : PCHK [] HARN_PREP ENT_S ENT_M ENT_A = Some PREP_FINS.
Proof. vm_cast_no_check (eq_refl (Some PREP_FINS)). Qed.
(* [comment removed for export] *)
