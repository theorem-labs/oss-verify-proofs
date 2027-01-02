(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import PropExec Mem Cells Step.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common Require DrvAgree.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Contracts.Framework Require Import Spatial.
Import ListNotations.
Open Scope Z_scope.

Section Writable.
Variable segs : list Segment.

Lemma transfer W m n a cs :
  agrees W m n -> rw_cells segs m a cs ->
  (forall x, a <= bv_unsigned x < a + Z.of_nat (cells_size cs) -> W x) ->
  rw_cells segs n a cs.
Proof.
  intros E Cells Covers. eapply (DrvAgree.rw_cells_magree segs (fun i => W (wa i)) m n).
  - intros i _ X. split; [exact (E _ X)|]. unfold wview. rewrite (E _ X). auto.
  - exact Cells.
  - intros i H. destruct Cells as [_ [A [B _]]]. apply Covers.
    rewrite wa_unsigned by lia. exact H.
Qed.

Variable dst cap len used : Z.

Definition cells : region := fun x =>
  dst <= bv_unsigned x < dst + cap \/ len <= bv_unsigned x < len + 8 \/
  (used <> 0 /\ used <= bv_unsigned x < used + 8).

Definition lengths m n k :=
  rw_cells segs m len [C8 (Z_to_bv 64 n)] /\
  (used <> 0 -> rw_cells segs m used [C8 (Z_to_bv 64 k)]).

Lemma move_lengths m m' n k :
  agrees cells m m' -> lengths m n k -> lengths m' n k.
Proof.
  intros E [L U]. split.
  - refine (transfer _ _ _ _ _ E L _). intros x H. right. left. exact H.
  - intros H. refine (transfer _ _ _ _ _ E (U H) _).
    intros x X. right. right. exact (conj H X).
Qed.

Definition destination (junk : list byte) (k : Z) : assertion.
Proof.
  refine {| support := cells; holds := fun m =>
    rw_cells segs m dst [CB (Z.to_nat cap) junk] /\ lengths m cap k |}.
  intros m n E [D L]. split; [|exact (move_lengths _ _ _ _ E L)].
  refine (transfer _ _ _ _ _ E D _).
  intros x X. cbn [cells_size csize] in X. rewrite Nat.add_0_r in X.
  left. lia.
Defined.

(* On an error the reported length can differ from the initialized prefix. *)
Definition stored (out : list Z) (reported consumed : Z) : assertion.
Proof.
  refine {| support := cells; holds := fun m =>
    Z.of_nat (length out) <= cap /\ Forall (fun b => 0 <= b < 256) out /\
    (exists junk, rw_cells segs m dst
      [CB (length out) (map (Z_to_bv 8) out); CB (Z.to_nat (cap - Z.of_nat (length out))) junk]) /\
    lengths m reported consumed |}.
  intros m n E (Bound & Bytes & [junk D] & L).
  split; [exact Bound|]. split; [exact Bytes|]. split; [|exact (move_lengths _ _ _ _ E L)].
  exists junk. refine (transfer _ _ _ _ _ E D _).
  intros x X. cbn [cells_size csize] in X. rewrite Nat.add_0_r in X. left. lia.
Defined.

Lemma read_prefix out reported consumed m :
  holds (stored out reported consumed) m ->
  bytes_at segs m dst (map (Z_to_bv 8) out) /\ lengths m reported consumed.
Proof.
  intros (_ & _ & [junk [[_ H] _]] & L).
  split; [|exact L].
  exact (proj1 (proj1 (bytes_at_app segs m dst (map (Z_to_bv 8) out) (junk ++ [])) H)).
Qed.
End Writable.
