(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: ported to oss-verify-proofs. *)
(* Modified by Theorem Labs, 2026-12: module paths changed to the copies that stay in other statement libraries of this fuzz target. *)
(* Modified by Theorem Labs, 2027-01: files of asan_agrees_alloc_forced_only are loaded in place of their namesakes in
   plain_halts_any_exit; a comment that says nothing about the proof is taken out. *)

From Stdlib Require Import ZArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.Lib.Tac
  asan_agrees_alloc_forced_only.Lib.Image asan_agrees_alloc_forced_only.Lib.ZBridge
  asan_agrees_alloc_forced_only.Lib.SysStep asan_agrees_alloc_forced_only.Lib.ITree
  asan_agrees_alloc_forced_only.Lib.Nodes asan_agrees_alloc_forced_only.Lib.Decode asan_agrees_alloc_forced_only.Lib.Arr
  asan_agrees_alloc_forced_only.Lib.FP.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.MallocU Require Import RMallocRep.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Spec Require Import Prelim ZApi ZApiD.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.ubsan_halts_any_exit.U Require Import Layout Zlib_iface.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib.asan_agrees_alloc_forced_only.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.example_dict_fuzzer.lib Require Import asan_agrees_alloc_forced_only.P.Rnd.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Notation usegs := Image.usegs.
Notation mem := (word -> option byte).

Fixpoint zrange (i : Z) (k : nat) : list Z := match k with O => [] | S k' => i :: zrange (i + 1) k' end.
Lemma zrange_in : forall k i q, i <= q < i + Z.of_nat k -> In q (zrange i k).
Proof.
  induction k as [|k IH]; intros i q H; [cbn in H; lia|]. cbn [zrange].
  destruct (Z.eq_dec i q) as [->|NE]; [left; reflexivity| right]. apply IH. rewrite Nat2Z.inj_succ in H. lia.
Qed.

Lemma word_fun_eq256 : forall (L R : Z -> word),
  forallb (fun i => bv_eqb (L i) (R i)) (zrange 0 256) = true -> forall q, 0 <= q < 256 -> L q = R q.
Proof.
  intros L R H q Hq. pose proof (proj1 (forallb_forall _ _) H q (zrange_in 256%nat 0 q ltac:(cbn; lia))) as E. cbn beta in E.
  unfold bv_eqb in E. apply Z.eqb_eq in E. apply (proj2 (bv_eq _ _ _)). exact E.
Qed.

Lemma tnode_eq3 : forall {A} (l l' r r' : tree A) (o o' : option A), l = l' -> o = o' -> r = r' -> TNode l o r = TNode l' o' r'.
Proof. intros; subst; reflexivity. Qed.
Ltac trie_eq :=
  lazymatch goal with
  | |- TNode _ _ _ = TNode _ _ _ => apply tnode_eq3; trie_eq
  | |- TEmpty = TEmpty => reflexivity
  | |- @None _ = @None _ => reflexivity
  | |- Some _ = Some _ => first [reflexivity | apply f_equal]
  | |- _ => idtac
  end.

Section WithCeiling0. Context {CE__ : Ceiling} {RN__ : RunRnd}.

Lemma param_block : forall (p : Z) (x1 x2 x3 x4 x5 x6 x7 x8 x9 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word)
    (F : bvmap 5 word) (fc : bv 32) (m : mem) (Q : machine_state -> Prop),
  0 <= p < 256 ->
  (forall x10' x16' : word,
     evt usegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10' (wint (dlevel_arg p)) (Z_to_bv 64 11) (Z_to_bv 64 (dwbits_arg p)) (Z_to_bv 64 (dmem p)) (Z_to_bv 64 (dstrat p)) x16'
                          x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                     F (Z_to_bv 64 0x160e0) fc None m (seg_rom usegs))) ->
  evt usegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (bv_unsigned (Z_to_bv 8 p))) (Z_to_bv 64 117) (Z_to_bv 64 11) (Z_to_bv 64 57) (Z_to_bv 64 205) x15 x16
                       x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
                  F (Z_to_bv 64 0x1606c) fc None m (seg_rom usegs)).
Proof.
  intros until Q. intros Hp K.
  do 29 step.
  eapply evt_eq; [| apply K]. clear K.
  unfold mkR. f_equal. trie_eq.
  all: revert p Hp; apply word_fun_eq256; vm_compute; reflexivity.
Qed.
End WithCeiling0.
