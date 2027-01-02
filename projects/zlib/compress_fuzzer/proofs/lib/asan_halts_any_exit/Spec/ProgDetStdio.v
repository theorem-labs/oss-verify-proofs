(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-11: module paths for zlib/compress_fuzzer. *)
(* Modified by Theorem Labs, 2027-01: 21 lemmas that no proof uses are taken out; files that nothing here uses are no
   longer loaded. *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType Fs State Specs Run.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Lib Require Import PropExec MState Mem ITree Nodes Decode.
From OSSVerify.Proofs.zlib.compress_fuzzer.lib.asan_halts_any_exit.Spec Require Import Prelim Monad Stdio Canon ProgDetIface ProgDetLogic.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Import ITree.Exc.
Open Scope Z_scope.

Lemma zlen_app : forall {A} (l1 l2 : list A), zlength (l1 ++ l2) = zlength l1 + zlength l2.
Proof. intros. unfold zlength. rewrite length_app. lia. Qed.

Section Stdio.
Context {St : Type} (get_so : St -> stdout_st) (set_so : stdout_st -> St -> St).
Variable sel : option bool.
Variable X : list event -> Prop.

Hypothesis get_set : forall v s, get_so (set_so v s) = v.

Definition SoA (Km : Model -> Prop) (so : stdout_st) (tr0 : list event) : assnE St :=
  fun s mo tr => Km mo /\ get_so s = so /\ tr = tr0.

End Stdio.
