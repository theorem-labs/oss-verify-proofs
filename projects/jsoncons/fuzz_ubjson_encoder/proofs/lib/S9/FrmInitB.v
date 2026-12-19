(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* [comment removed for export] *)
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require BvWfKernel.

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType StackLayout Fs State Monad Specs Run.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Import S8.PropExec S8.CatExec S8.CatSim S8.FPSteps S8.ShapeAlg S8.SpinAlg S8.FrmKeep S8.FrmKeepC S9.FrmKeepCEb0.
From OSSVerify.Proofs.jsoncons.fuzz_ubjson_encoder.lib Require Export S8.FrmInit.
From OSSVerify.jsoncons.fuzz_ubjson_encoder.images Require AsanUbsan.
Import ListNotations.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

Lemma frm_safe_Mb0 : frm_safe AsanUbsan.M.loaded_segments.
Proof. split; [exact FRMCB0.no_wx| exact FRMCB0.fetch_safe]. Qed.
