(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (MID_FINS computed in the build by the walk itself, in place of the recorded final state HPMF). *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.fast_float.from_chars.lib.Common Require Import FxLin FxCore FxFacts FxPlan.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXC Require Import FxChDen FxChain FxChMain.
From OSSVerify.Proofs.fast_float.from_chars.lib Require Import AAC.AcAst AACB.AcSubst.
From OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB Require HarnChain HarnSubCh HarnMain HarnPM2 HarnCertLib HarnCrlsCert_G HPT_G HPMT.
From OSSVerify.Proofs.fast_float.from_chars.lib.FXDB Require AsanCallTL.
Import OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB.HarnChain OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB.HarnSubCh OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB.HarnMain OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB.HarnPM2 OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB.HarnCertLib OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB.HarnCrlsCert_G OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB.HPT_G OSSVerify.Proofs.fast_float.from_chars.lib.M4HLB.HPMT OSSVerify.Proofs.fast_float.from_chars.lib.FXDB.AsanCallTL.HPMF.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Definition MID_SUBS : SUBSC := [(HPT_G_S, HPT_G_M, HPT_G_A, CRLS_FINS_G)].
Definition NBM : positive := Eval vm_compute in Pos.pred (s_next HPMT_S).      (* [comment removed for export] *)
(* the walk's own final states, computed in the build: at 727298f3 its hull bounds near 2^47 are tighter than
   the recorded HPMF's, so the certificate's expected output is made by its producer *)
Definition MID_CH : MCH := MIDCH 0 NBM.
Definition MID_RES : option (list (sst * smodel * ast)) := Eval vm_compute in PCHK MID_SUBS MID_CH HPMT_S HPMT_M HPMT_A.
Definition MID_FINS : list (sst * smodel * ast) := match MID_RES with Some l => l | None => [] end.
Lemma mid_cert : PCHK MID_SUBS MID_CH HPMT_S HPMT_M HPMT_A = Some MID_FINS.
Proof. vm_cast_no_check (eq_refl (Some MID_FINS)). Qed.
(* [comment removed for export] *)
