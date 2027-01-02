(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Resource Factor Channel Cells32.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.D17b.DslSpec Require Import LibRepP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require Import LibInvD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.Sp Require Import ZdStmt2DP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflatePlain.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals DictionaryOutput.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Section DeflateDictionary.
Context {rc : runConstT}.
Variable rep : heap -> (N -> option block) -> (Z -> option Z) -> Z -> zstrm -> deflate_state -> Prop.

Record entry := invoke {
  base : site; buffer : Z; length_ptr : Z; capacity : Z; old_bytes : list byte; old_length : word
}.

Definition pre i :=
  let s := base i in let r := regs s in
  let dp := buffer i in let lp := length_ptr i in let n := capacity i in
  requires rep s (
    rw_cells psegsS (mem r) dp [CB (Z.to_nat n) (old_bytes i)] /\ 32768 <= n < 2^32 /\ 0 < dp /\
    rw_cells psegsS (mem r) lp [C4 (old_length i)] /\ lp mod 4 = 0 /\
    (bv_unsigned (x2 r) <= dp \/ dp + n <= low s) /\ bv_unsigned (x2 r) <= lp /\
    (forall a, (dp <= a < dp + n \/ lp <= a < lp + 4) ->
      ~ fp_strm (ptr s) a /\ ~ fp_blks (owners s) (def_blks (state s)) a) /\
    (lp + 4 <= dp \/ dp + n <= lp) /\
    ds_strstart (state s) + ds_lookahead (state s) <= ds_high_water (state s)).

Definition outputs i :=
  [(buffer i, buffer i + capacity i); (length_ptr i, length_ptr i + 4)].
Definition writes i := let s := base i in outputs i ++ [(low s, bv_unsigned (x2 (regs s)))].

Definition post i (out : result) ms :=
  let s := base i in
  let r := regs s in let '(v, bytes) := out in
  zd_ret (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (outputs i)
    (mem r) v
    (fun m => rep m (owners s) (handles s) (ptr s) (stream s) (state s) /\
      DictionaryOutput.returned psegsS m (buffer i) (length_ptr i) (capacity i) (old_length i) v bytes) ms.

Definition start i :=
  Backend.start2 backend P_DEFLATEGETDICTIONARY (base i) (buffer i) (length_ptr i).

Definition abi : Operation.layout deflate_state result.
Proof.
  refine (Backend.bind backend base (fun i => state (base i)) start
    (fun i => Intervals.covered (writes i)) pre post _).
  intros i [v bytes] ms Post. unfold post, zd_ret in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind deflate_state result abi
    (fun i => Cells32.pair
      (Channel.space psegsS (buffer i) (capacity i) (old_bytes i))
      (Cells32.at32 psegsS (length_ptr i) (old_length i))
      (emp) (emp))
    (fun i r => Resource.both
      (Cells32.at32 psegsS (length_ptr i)
        (if fst r =? Z_OK then Z_to_bv 64 (zlength (snd r)) else old_length i))
      (Channel.prefix psegsS (buffer i) (capacity i) (snd r))) _ _ (fun _ _ _ h => proj1 (or_comm _ _) h)).
  - intro i. Channel.resources pre i. unfold requires. cbn beta zeta.
    Cells32.extract
      (rw_cells psegsS (mem (regs (base i))) (buffer i) [CB (Z.to_nat (capacity i)) (old_bytes i)])
      (rw_cells psegsS (mem (regs (base i))) (length_ptr i) [C4 (old_length i)])
      (True /\ True).
    Cells32.apart.
  - intros i [v bytes] ms Post. change (post i (v, bytes) ms) in Post.
    unfold post, zd_ret in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. exact Post.
Defined.

Theorem lift : deflateGetDictionary_stmtP rep -> contract image.
Proof.
  intro H. apply Write.lift. intros i V.
  unfold deflateGetDictionary_stmtP in H. apply_premises H V.
Qed.

Theorem lower : contract image -> deflateGetDictionary_stmtP rep.
Proof.
  intro H. intros until jl.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Write.lower _ _ H (invoke (pack L HA rs lo pv z ds) dp lp dcap junk jl) facts))).
Qed.
End DeflateDictionary.
