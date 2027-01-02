(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Owned.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Hook Require Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Import Spec Cursors.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require ZiStmt2DPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require RMalloc_iface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Zi Require ZiRepP ZiSyncPE.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Sync Require Model Plain.

Section Link.
Context {rc : runConstT}.
Variable free : RMalloc_iface.rfree_stmt.

Theorem lift : ZiStmt2DPE.inflateSync_stmtP_e ZiRepP.srep_inf ->
    contract (Sync.Plain.image ZiRepP.srep_inf).
Proof.
  intro H. apply Ports.lift.
  intros s (Pre & Brk & Rep & Q & W & Win & Bits & Bound & Live & Cur & Bytes & Values & Len & Apart & Range).
  eapply H; [exact Pre|exact Brk|exact Rep|exact Q|exact W|exact Win|exact Bits|exact Bound|exact Live|
             exact Cur|exact Bytes|exact Values|exact Len|exact Apart|exact Range].
Qed.

Theorem lower : contract (Sync.Plain.image ZiRepP.srep_inf) ->
    ZiStmt2DPE.inflateSync_stmtP_e ZiRepP.srep_inf.
Proof.
  intro H. intros until ist. intros Pre Brk Rep Q W Win Bits Bound Live Cur Bytes Values Len Apart Range.
  Leaf.with_registers ltac:(fun rs tag k =>
    exact (Ports.lower (ports (Sync.Plain.image ZiRepP.srep_inf)) model H
      (Direct.pack d st LB LBL HA rs lo ab pv errv (locate (args ist z inb) inp no ao))
      (conj Pre (conj Brk (conj Rep (conj Q (conj W (conj Win (conj Bits (conj Bound (conj Live
      (conj Cur (conj Bytes (conj Values (conj Len (conj Apart Range)))))))))))))))).
Qed.

Theorem verified : Sync.Spec.contract (Sync.Plain.image ZiRepP.srep_inf).
Proof. exact (lift (ZiSyncPE.zi_sync_P_e_ok free)). Qed.

Definition provider : Sync.Model.implementation :=
  Owned.link Sync.Spec.model (Sync.Spec.ports (Sync.Plain.image ZiRepP.srep_inf)) verified (Sync.Plain.semantics ZiRepP.srep_inf).

Definition sync := lower (Owned.verified provider).
End Link.
