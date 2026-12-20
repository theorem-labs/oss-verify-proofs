(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_irwStmt A_isyncA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require CursorCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Spec Model Combined.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).
Variable reset : A_irwStmt.inflateReset_stmtA_cur AI reserved.

Theorem verified : Spec.contract (Combined.image AI reserved).
Proof. exact (Combined.lift AI reserved (A_isyncA.isync_okA AI reserved
    (CursorCombined.reset AI reserved reset))). Qed.

Definition provider : Model.implementation :=
  Owned.link Spec.model (Sync.Spec.ports (Combined.image AI reserved)) verified (Combined.semantics AI reserved).

Definition sync := Combined.lower AI reserved (Owned.verified provider).
End Link.
