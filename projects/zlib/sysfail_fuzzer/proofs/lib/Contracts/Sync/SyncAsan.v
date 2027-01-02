(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Zi Require A_irwStmt A_isyncA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.InflateReset Require CursorAsan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Spec Model Asan.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require FrameFlagA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require FrameOccA FrameA.

Section Link.
Context {rc : runConstT}.
Variable AI : AMalloc_iface.AMallocIface.
Variable reserved : list (Z * Z).
Variable occupied : FrameOccA.stack_malloc_occ6a (AMalloc_iface.AHEAP AI) 0.
Variable release : FrameA.fake_release_a (AMalloc_iface.AHEAP AI).
Variable flags : FrameFlagA.fake_flag_a AI.
Variable reset : A_irwStmt.inflateReset_stmtA_cur AI reserved.

Theorem verified : Spec.contract (Asan.image AI reserved).
Proof. exact (Asan.lift AI reserved (A_isyncA.isync_okA AI reserved occupied release flags
    (CursorAsan.reset AI reserved reset))). Qed.

Definition provider : Model.implementation :=
  Owned.link Spec.model (Sync.Spec.ports (Asan.image AI reserved)) verified (Asan.semantics AI reserved).

Definition sync := Asan.lower AI reserved (Owned.verified provider).
End Link.
