(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Step Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Factor.
Import ListNotations.
Local Open Scope Z_scope.

Section Fields.
Variable segs : list Segment.

Lemma split_at m p a b :
  rw_cells segs m p (a ++ b) <->
  rw_cells segs m p a /\ rw_cells segs m (p + Z.of_nat (cells_size a)) b.
Proof.
  unfold rw_cells, cells_at. rewrite cells_wf_app, cells_bytes_app, bytes_at_app,
    cells_size_app, Nat2Z.inj_add. unfold wr_at.
  split.
  - intros [[[Wa Wb] [A B]] [Lo [Hi W]]]. rewrite cells_bytes_length in B by exact Wa.
    split.
    + split; [auto|]. split; [exact Lo|]. split; [lia|]. intros i I. apply W. lia.
    + split; [auto|]. split; [lia|]. split; [lia|]. intros i I.
      rewrite <- Z.add_assoc. apply W. lia.
  - intros [[[Wa A] [Lo [_ W]]] [[Wb B] [_ [Hi V]]]].
    rewrite cells_bytes_length by exact Wa. split; [auto|].
    split; [exact Lo|]. split; [lia|]. intros i I.
    destruct (Z_lt_ge_dec i (Z.of_nat (cells_size a))) as [L|R].
    + apply W. lia.
    + replace (p + i) with (p + Z.of_nat (cells_size a) + (i - Z.of_nat (cells_size a))) by lia.
      apply V. lia.
Qed.

Definition field m p a v b :
  Factor.factor (rw_cells segs m p (a ++ v :: b))
                (rw_cells segs m (p + Z.of_nat (cells_size a)) [v]).
Proof.
  pose (q := p + Z.of_nat (cells_size a)).
  refine {| Factor.rest := rw_cells segs m p a /\
    rw_cells segs m (q + Z.of_nat (csize v)) b |}.
  rewrite split_at. fold q. change (v :: b) with ([v] ++ b).
  rewrite (split_at m q [v] b).
  cbn [cells_size]. rewrite Nat.add_0_r. tauto.
Defined.
End Fields.
