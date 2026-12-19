(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-12. Share the build_tree workspace and pqdownheap return contract. *)
From Stdlib Require Import List ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import MemRel SymEx2Expr SymEx2Tac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import
  ZIface DeflateState Trees TreeModel BuildTreeModel.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Footprint.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Tree Require Result.
Local Open Scope Z_scope.

Section Workspace.
Variable rep : heap -> deflate_state -> Prop.
Variable tables : heap -> Prop.
Variable writes : franges.
Variables bottom size : Z.

Definition workspace (base m : heap) (s : deflate_state) :=
  rep m s /\ tables m /\ agree_out writes base m /\ mapped m bottom size.

Lemma locals {base m s} : workspace base m s -> Result.preserved writes base m.
Proof. intros (_ & _ & Same & _). exact (Footprint.lift _ _ _ Same). Qed.
End Workspace.
Arguments locals {_ _ _ _ _ _ _ _} _.

Section Sift.
Variable steps : bvmap 5 word -> heap -> Prop.
Variable install : heap -> deflate_state -> Prop.
Variables (ds : deflate_state) (t : tree_id) (FC DL : arr) (HL HM : Z) (DP BC : arr) (OL SL MC : Z).
Local Abbreviation with_heap h := (bt_upd ds t FC DL h HL HM DP BC OL SL MC).

(* The heap stores tree indices. Slot zero does not participate in the sift. *)
Definition valid (m : heap) (h : arr) :=
  install m (with_heap h) /\
  (forall i, 1 <= i <= HL -> 0 <= arr_get h i < tsize t) /\ arr_len h = 573.

Definition down h k regs sp clob :=
  Result.post steps valid (ds_heap (pqdownheap (with_heap h) t k))
    (fun R _ => getr R 2 = zw sp /\ Result.saved regs clob R).
End Sift.
