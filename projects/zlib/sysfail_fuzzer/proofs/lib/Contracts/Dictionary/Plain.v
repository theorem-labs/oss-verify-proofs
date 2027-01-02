(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Exec Frame FP Mem Cells Step MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Prelim Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg RMalloc_iface RMallocRep RMallocTree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZiStmtDP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Import Direct.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Dictionary Require Import Spec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import Plain.
Import ListNotations.
Open Scope Z_scope.

Section Dictionary.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> inflate_state -> Prop.

Definition image := Direct.image rep psegsS P_INFLATEGETDICTIONARY RERRNO RAUXV_CELL
  ZSTRM_SIZE' (pre rep) (fun s => fp_blks (owners s) (inf_blks (state s))) rauxv_ok.

Theorem lift : inflateGetDictionary_stmtP rep -> contract image.
Proof.
  intro H. apply Write.lift.
  intros i (V & Buf & Pos & Err & Aux & Lo & Len & Al & End & Sp & D & B & LL & Sep & Size).
  unfold execute, at_args. eapply H with (junk := old_bytes i) (jl := old_length i);
    [exact V|exact Buf|exact Pos|exact Err|exact Aux|exact Lo|exact Len|exact Al|exact End|exact Sp|exact D|exact B|exact LL|exact Sep|exact Size].
Qed.

Theorem lower : contract image -> inflateGetDictionary_stmtP rep.
Proof.
  intro H. intros until jl.
  intros V Buf Pos Err Aux Lo Len Al End Sp D B LL Sep Size.
  Leaf.with_registers ltac:(fun rs tag k =>
    refine (Write.lower _ _ H (issue (pack st LB L HA rs errv lo ab pv z ist) dict dlp junk jl) _)).
  exact (conj V (conj Buf (conj Pos (conj Err (conj Aux (conj Lo (conj Len
    (conj Al (conj End (conj Sp (conj D (conj B (conj LL (conj Sep Size)))))))))))))).
Qed.
End Dictionary.
