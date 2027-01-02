(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the rseq-dependent auxv): changed JS_as0_201, cert_201, shape_201; removed planK_201; taken in part from projects/jsoncons/fuzz_json_cursor/proofs/lib/Pm9CertK_201.v, lines 8, 13-28. *)
(* Modified by Theorem Labs, 2026-12: the bodies of shape_201 come from lib/Pm5TabK_0.v and lib/Pm5TabK_1.v. *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Bool.
From LinuxProcessSemantics.Riscv Require Import Instr.
From OSSVerify.jsoncons.fuzz_json_encoder.images Require Import AsanUbsan.
From OSSVerify.Proofs.jsoncons.fuzz_json_encoder.lib Require Import AxSymExec3K AsanPlanCoreK AsanPlanK AsanPlanFastK AsanNodesExtraDefsK AsanInitK Pm5DefsK Pm5ResK Pm5PlanK Pm5HSK_201 Pm5HSK_202.
Import ListNotations. Import AX2K. Import APCK. Import APK.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* STATEMENT CHANGED, old beside new: certified once PER CONFIG_RSEQ FLAG.
     OLD  cert_201 : check ... LIMIT XN0 ... HS_201 planK_201 = COk shape_201
     NEW  cert_201 : forall b, check ... LIMIT (rseq_z b) XN0 ... (HS_201 b) planK_201 = COk (shape_201 b)
   The plan text moved to Pm5PlanK (fresh indices +4); [shape_201 b] is the shape
   the checker returns, computed per flag in Pm5TabK_0.v and Pm5TabK_1.v.  The proof destructs [b] ABOVE the
   computation, so nothing is computed under an open binder. *)
Definition JS_as0_201 (b : bool) (h : nat) : option acs := if Nat.eqb h 202 then Some (HS_202 b) else None.
Definition shape_201 (b : bool) : shape :=
  if b then ltac:(let s := eval cbv delta [S201_t] in S201_t in exact s)
  else ltac:(let s := eval cbv delta [S201_f] in S201_f in exact s).
Lemma cert_201 : forall b,
  check ASEGS0 IT0 ASAN0 NX0 AsanInitK.LIMIT (rseq_z b) XN0 XE0 XB0 (JS_as0_201 b) KC0 BFUEL FUEL None (HS_201 b) planK_201 = COk (shape_201 b).
Proof.
  intros [|]; rewrite <- APKF.check_fast_eq.
  - vm_cast_no_check (@eq_refl cres (COk (shape_201 true))).
  - vm_cast_no_check (@eq_refl cres (COk (shape_201 false))).
Qed.
