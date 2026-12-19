(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Import Spec Cursors.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zi Require ZiRepU ZiSyncUE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Model Ubsan.

Section Link.
Context {rc : runConstT}.
Variable free : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.RMalloc_iface.rfree_stmt.

Theorem lift : ZiSyncUE.inflateSync_stmtU_eW ->
    contract (Sync.Ubsan.image ZiRepU.srep_inf).
Proof.
  intro H. apply Ports.lift.
  intros s (Pre & Brk & Rep & Q & W & Win & Bits & Bound & Live & Cur & Bytes & Values & Len & Apart & Range & End).
  eapply H; [exact Pre|exact Brk|exact Rep|exact Q|exact W|exact Win|exact Bits|exact Bound|exact Live|
             exact Cur|exact Bytes|exact Values|exact Len|exact Apart|exact Range|exact End].
Qed.

Theorem lower : contract (Sync.Ubsan.image ZiRepU.srep_inf) ->
    ZiSyncUE.inflateSync_stmtU_eW.
Proof.
  intro H. intros until ist. intros Pre Brk Rep Q W Win Bits Bound Live Cur Bytes Values Len Apart Range End.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Ports.lower (ports (Sync.Ubsan.image ZiRepU.srep_inf)) model H
      (Direct.pack d st LB LBL HA rs lo ab pv errv (locate (args ist z inb) inp no ao))
      (conj Pre (conj Brk (conj Rep (conj Q (conj W (conj Win (conj Bits (conj Bound (conj Live
      (conj Cur (conj Bytes (conj Values (conj Len (conj Apart (conj Range End))))))))))))))))).
Qed.
Theorem verified : Sync.Spec.contract (Sync.Ubsan.image ZiRepU.srep_inf).
Proof. exact (lift (ZiSyncUE.zi_sync_U_eW_ok free)). Qed.

Definition provider : Sync.Model.implementation :=
  Owned.link Sync.Spec.model (Sync.Spec.ports (Sync.Ubsan.image ZiRepU.srep_inf)) verified (Sync.Ubsan.semantics ZiRepU.srep_inf).

Definition sync := lower (Owned.verified provider).
End Link.
