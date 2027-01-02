(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells Step Frame MState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Leaf Spatial.
Import ListNotations.
Open Scope Z_scope.

Definition returned (r : registers) (rom n : heap) v a b c d e f :=
  MS (mkR (x1 r) (x2 r) (x3 r) (x4 r) (x5 r) (x6 r) (x7 r) (x8 r) (x9 r) (Z_to_bv 64 v)
    a b c d e f (x17 r) (x18 r) (x19 r) (x20 r) (x21 r) (x22 r) (x23 r) (x24 r)
    (x25 r) (x26 r) (x27 r) (x28 r) (x29 r) (x30 r) (x31 r))
    (fr r) (ret_pc (x1 r)) (fc r) None n rom.

Definition direct (segs : list Segment) (m n : heap) q (v : option Z) :=
  match v with
  | None => n = m
  | Some z => rw_cells segs n q [C4 (Z_to_bv 64 z)] /\ munch [(q,q+4)] m n /\
      wmono segs m n /\ mem_inv segs n
  end.

Definition shadow (segs : list Segment) (m n : heap) q lo sp (v : option Z) :=
  wmono segs m n /\ mem_inv segs n /\ stk segs n lo sp /\
  match v with
  | None => munch [(sp-16,sp)] m n
  | Some z => rw_cells segs n q [C4 (Z_to_bv 64 z)] /\ munch [(q,q+4);(sp-16,sp)] m n
  end.

Definition cell q (w : word) := q <= bv_unsigned w < q+4.
Definition both q sp (w : word) := cell q w \/ sp-16 <= bv_unsigned w < sp.
Lemma direct_frame segs m n q v : direct segs m n q v -> modifies (cell q) m n.
Proof.
  intros H w Out. destruct v; [exact (proj1 (proj2 H) w (conj Out I))|exact (f_equal (fun h : heap => h w) H)].
Qed.
Lemma shadow_frame segs m n q lo sp v : shadow segs m n q lo sp v -> modifies (both q sp) m n.
Proof.
  intros (_ & _ & _ & H) w Out. destruct v.
  - exact (proj2 H w (conj (fun h => Out (or_introl h)) (conj (fun h => Out (or_intror h)) I))).
  - exact (H w (conj (fun h => Out (or_intror h)) I)).
Qed.
