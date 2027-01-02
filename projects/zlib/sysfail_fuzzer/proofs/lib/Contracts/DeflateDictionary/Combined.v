(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Write Resource Factor Channel Cells32 Window.
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst PropExec Frame Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface DeflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require ZdRepA ZdStmtA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require Import ZdStmt2A.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial Leaf Premises.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Backend.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Import DeflateCombined.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Operation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Stream Require Intervals DictionaryOutput.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.DeflateDictionary Require Import Spec.
Import ListNotations.
Open Scope Z_scope.

Section DeflateDictionary.
Context {rc : runConstT}.

Record entry := invoke {
  base : site; buffer : Z; length_ptr : Z; capacity : Z; old_bytes : list byte; old_length : word
}.

Definition pre i :=
  let s := base i in let r := regs s in
  let dp := buffer i in let lp := length_ptr i in let n := capacity i in
  requires GETDICT_STACK_A s (
    rw_cells psegsAUS (mem r) dp [CB (Z.to_nat n) (old_bytes i)] /\ 32768 <= n < 2^32 /\ 0 < dp /\
    rw_cells psegsAUS (mem r) lp [C4 (old_length i)] /\ lp mod 4 = 0 /\
    AddrAUS.img_hi <= dp /\ AddrAUS.img_hi <= lp /\
    (dp + n <= low s \/ bv_unsigned (x2 r) <= dp) /\ (lp + 4 <= low s \/ bv_unsigned (x2 r) <= lp) /\
    (forall a, (dp <= a < dp + n \/ lp <= a < lp + 4) ->
      ~ LibRepA.fp_strmA (ptr s) a /\ ~ LibRepA.fp_blksA (owners s) (LibRepA.def_blksA (state s)) a) /\
    (lp + 4 <= dp \/ dp + n <= lp) /\
    ZdStmtA.slice_okA (range s) (mem r) dp n /\ ZdStmtA.slice_okA (range s) (mem r) lp 4 /\
    ds_strstart (state s) + ds_lookahead (state s) <= ds_high_water (state s)).

Definition outputs i :=
  [(buffer i, buffer i + capacity i); (length_ptr i, length_ptr i + 4)].
Definition writes i := let s := base i in outputs i ++ [(low s, bv_unsigned (x2 (regs s)))].

Definition post i (out : result) ms :=
  let s := base i in
  let r := regs s in let '(v, bytes) := out in
  ZdStmtA.zd_retA (fr r) (x1 r) (x2 r) (x3 r) (x4 r) (x8 r) (x9 r)
    (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r) (x25 r) (x26 r) (x27 r)
    (low s) (outputs i)
    GETDICT_STACK_A
    (mem r) v
    (fun m => ZdRepA.srep_defA m (owners s) (handles s) (ptr s) (stream s) (state s) /\
      DictionaryOutput.returned psegsAUS m (buffer i) (length_ptr i) (capacity i) (old_length i) v bytes) ms.

Definition start i :=
  Backend.start2 backend A_DEFLATEGETDICTIONARY (base i) (buffer i) (length_ptr i).

Definition abi : Operation.layout deflate_state result.
Proof.
  refine (Backend.bind backend base (fun i => state (base i)) start
    (fun i => Intervals.covered (writes i)) pre post _).
  intros i [v bytes] ms Post. unfold post, ZdStmtA.zd_retA in Post. cbn beta iota zeta in Post.
  Operation.expose_memory Post ms. apply Intervals.preserve. assumption.
Defined.

Definition image : layout.
Proof.
  refine (Write.bind deflate_state result abi
    (fun i => Cells32.pair
      (Channel.space psegsAUS (buffer i) (capacity i) (old_bytes i))
      (Cells32.at32 psegsAUS (length_ptr i) (old_length i))
      (Window.grant psegsAUS (range (base i)) (buffer i) (capacity i)) (Window.grant psegsAUS (range (base i)) (length_ptr i) 4))
    (fun i r => Resource.both
      (Cells32.at32 psegsAUS (length_ptr i)
        (if fst r =? Z_OK then Z_to_bv 64 (zlength (snd r)) else old_length i))
      (Channel.prefix psegsAUS (buffer i) (capacity i) (snd r))) _ _ (fun _ _ _ h => proj1 (or_comm _ _) h)).
  - intro i. Channel.resources pre i. unfold requires. cbn beta zeta.
    Cells32.extract
      (rw_cells psegsAUS (mem (regs (base i))) (buffer i) [CB (Z.to_nat (capacity i)) (old_bytes i)])
      (rw_cells psegsAUS (mem (regs (base i))) (length_ptr i) [C4 (old_length i)])
      (ZdStmtA.slice_okA (range (base i)) (mem (regs (base i))) (buffer i) (capacity i) /\ ZdStmtA.slice_okA (range (base i)) (mem (regs (base i))) (length_ptr i) 4).
    Cells32.apart.
  - intros i [v bytes] ms Post. change (post i (v, bytes) ms) in Post.
    unfold post, ZdStmtA.zd_retA in Post. cbn beta iota zeta in Post.
    Operation.expose_memory Post ms. exact Post.
Defined.

Theorem lift : deflateGetDictionary_stmtA -> contract image.
Proof.
  intro H. apply Write.lift. intros i V.
  unfold deflateGetDictionary_stmtA in H. apply_premises H V.
Qed.

Theorem lower : contract image -> deflateGetDictionary_stmtA.
Proof.
  intro H. intros until jl.
  pack_premises ltac:(fun facts =>
    Leaf.with_registers ltac:(fun rs tag k =>
      exact (Write.lower _ _ H (invoke (pack RNG L HA rs lo pv z ds) dp lp dcap junk jl) facts))).
Qed.
End DeflateDictionary.
