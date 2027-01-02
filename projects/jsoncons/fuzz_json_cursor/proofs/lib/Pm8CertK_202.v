(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the rseq-dependent auxv): changed cert_202, shape_202; planK_202 moved to Pm8PlanK.v. *)
(* Modified by Theorem Labs, 2026-12: cert_202 joins lib/Pm8CertK_202_0.v and lib/Pm8CertK_202_1.v, which each check one CONFIG_RSEQ flag; the bodies of shape_202 come from lib/Pm8TabK_0.v and lib/Pm8TabK_1.v. *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_json_cursor.images Require Import Asan.
From OSSVerify.Proofs.jsoncons.fuzz_json_cursor.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanPlanFastK AsanNodesExtraDefsK AsanInitK Pm8DefsK Pm8ResK Pm8PlanK Pm8HSK_201 Pm8HSK_202 Pm8HSK_0 Pm8HSK_1 Pm8MainTableK Pm8CertK_202_0 Pm8CertK_202_1.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* STATEMENT CHANGED, old beside new: certified once PER CONFIG_RSEQ FLAG.
     OLD  cert_202 : check ... LIMIT XN0 ... HS_202 planK_202 = COk shape_202
     NEW  cert_202 : forall b, check ... LIMIT (rseq_z b) XN0 ... (HS_202 b) planK_202 = COk (shape_202 b)
   The plan text moved to Pm8PlanK (fresh indices +4); [shape_202 b] is the shape
   the checker returns, computed per flag in Pm8TabK_0.v and Pm8TabK_1.v.  Pm8CertK_202_0.v and Pm8CertK_202_1.v
   each check one flag. *)
Definition shape_202 (b : bool) : shape :=
  if b then ltac:(let s := eval cbv delta [S202_t] in S202_t in exact s)
  else ltac:(let s := eval cbv delta [S202_f] in S202_f in exact s).
Lemma cert_202 : forall b,
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT (rseq_z b) XN0 XE0 XB0 (HS_as0 b) KC0 BFUEL FUEL None (HS_202 b) planK_202 = COk (shape_202 b).
Proof. intros [|]; [exact cert_202_1 | exact cert_202_0]. Qed.
