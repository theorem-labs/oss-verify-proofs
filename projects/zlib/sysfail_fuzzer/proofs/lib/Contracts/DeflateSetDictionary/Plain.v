(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Ports Borrow Resource Channel.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZdStmtDP ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflatePlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateSetDictionary Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Section Install.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.

Record entry := invoke {
  base : site; buffer : Z; dictionary : list Z
}.

Definition pre i :=
  let s := base i in let r := regs s in
  let dp := buffer i in let d := dictionary i in
  requires rep s (
    ATOP <= low s /\ (ptr s + 112 <= AddrPS.img_lo \/ AddrPS.img_hi <= ptr s) /\
    bv_unsigned (x2 r) <= 2^63 /\ ptr s + ZSTRM_SIZE <= 2^63 /\
    bytes_at psegsS (mem r) dp (Stdio.to_bytes d) /\ Forall (fun b => 0 <= b < 256) d /\
    zlength d < 2^32 /\ 0 < dp /\ dp + zlength d <= low s /\
    (forall a, dp - 1 <= a < dp + zlength d ->
      ~ fp_strm (ptr s) a /\ ~ fp_blks (owners s) (def_blks (state s)) a)).

Definition logical i := (state (base i), stream (base i), dictionary i).
Definition start i :=
  Backend.start2 backend P_DEFLATESETDICTIONARY (base i) (buffer i) (zlength (dictionary i)).
Definition abi := update rep base logical start pre.

Definition image : layout.
Proof.
  refine (Borrow.Build_layout values (Ports.operation abi model) (buffer)
    (fun s => Resource.direct (seg_rom psegsS)) _).
  intro s. Channel.resources pre s. unfold requires. cbn beta zeta.
  Borrow.extract psegsS (mem (regs (base s))) (buffer s) (dictionary s)
    True.
Defined.

Theorem lift : deflateSetDictionary_stmtP rep -> contract image.
Proof.
  intro H. apply Ports.lift. intros i V. change (pre i) in V.
  unfold deflateSetDictionary_stmtP in H. apply_premises H V.
Qed.

Theorem lower : contract image -> deflateSetDictionary_stmtP rep.
Proof.
  intro H. intros until ds.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Ports.lower (ports image) model H (invoke (pack L HA rs lo pv z ds) dp d) facts))).
Qed.
End Install.
