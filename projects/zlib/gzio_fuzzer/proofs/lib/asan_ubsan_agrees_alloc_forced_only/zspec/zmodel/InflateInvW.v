(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith Lia.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.zspec.zmodel Require Import Prog ZIface InflateState.
Local Open Scope Z_scope.

Definition WCL (s : inflate_state) : Prop :=
  is_wbits s = 0 -> is_wrap s <> 0 /\ (is_mode s = HEAD \/ BAD <= is_mode s) /\ is_window_blk s = None.

Definition WBH (x : Z) : Prop := x = 0 \/ 8 <= x <= 23.
Definition WSH (b : option blk) (n x : Z) : Prop := b <> None -> n = 2 ^ x.
Lemma wbh_in : forall x, x = 0 \/ 8 <= x <= 23 -> WBH x /\ 0 <= x <= 23.
Proof. intros x H. split; [exact H | destruct H; lia]. Qed.
Lemma wsh_in : forall (b : option blk) (n x : Z), (b <> None -> n = 2 ^ x) -> WSH b n x.
Proof. intros b n x H. exact H. Qed.
